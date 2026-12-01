#!/usr/bin/env python3
"""Plants vs. Zombies: The Online Garden — Unified Backend Server.

Combines:
  1. E-mail Verification & Cloud Save API (exact app.py + mail_config.json + email_logo.png SMTP flow)
     with CORS enabled so the game hosted on GitHub Pages can talk to it directly!
  2. Live News API (/api/news -> news.txt).
  3. Full Real-Time WebSocket Multiplayer & Social Hub (/ws):
     - Public Lobby Browser & Quick Match (play VS / Co-op / Draft / Build WITHOUT codes!)
     - Private room codes still supported
     - Global Chat, Room Chat, and Friend Direct Messages
     - Friends System (Friend Codes OG-XXXXXX, requests, live online presence, 1-click room invites)
     - Star-topology low-latency game packet relay for Pvz2PvpBoard & Pvz2CoopBoard
  4. Optional static serving of ../web_export/ (--serve-web) for local testing!

Run locally:
    pip install aiohttp
    python server/online_garden_server.py --port 8080 --serve-web

Deploy free on Render / Railway / Fly.io:
    Set env vars SMTP_HOST, SMTP_PORT, SMTP_USER, SMTP_PASS, SMTP_FROM (or place mail_config.json next to this script).
    Then put your deployed URL into web_export/online_config.json ("api_url" and "ws_url").
"""
import argparse
import asyncio
import base64
import hashlib
import hmac
import html as htmllib
import ipaddress
import json
import os
import random
import re
import secrets
import smtplib
import struct
import time
import urllib.request
from datetime import datetime, timezone
from email.message import EmailMessage

from aiohttp import WSMsgType, web

BASE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(BASE)
ACCOUNTS_FILE = os.path.join(BASE, "accounts.json")
MAIL_CONFIG = os.path.join(BASE, "mail_config.json")
MAIL_LOGO = os.path.join(ROOT, "assets", "online_garden", "email_logo.png")
NEWS_FILE = os.path.join(ROOT, "assets", "online_garden", "news.txt")

GAME_NAME = "Plants vs. Zombies: The Online Garden"
LOGO_CID = "logo@online-garden"
CODE_TTL = 10 * 60
RESEND_WAIT = 30
MAX_TRIES = 5
GEM_REWARD = 20
EMAIL_RE = re.compile(r"^[^@\s]+@[^@\s]+\.[^@\s]{2,}$")
ROOM_CODE_CHARS = "ABCDEFGHJKMNPQRSTUVWXYZ23456789"
MAX_ROOM_SIZE = 12

PENDING: dict[str, dict] = {}  # email -> {salt, hash, exp, tries, sent}
_GEO_CACHE: dict[str, tuple[float, tuple[str, str]]] = {}

GEO_PROVIDERS = (
    ("https://ipwho.is/{ip}", lambda d: (d.get("country"), d.get("country_code")) if d.get("success") else None),
    ("http://ip-api.com/json/{ip}?fields=status,country,countryCode",
     lambda d: (d.get("country"), d.get("countryCode")) if d.get("status") == "success" else None),
)


# ================================================================ Accounts & Mail (exact app.py flow)
def load_accounts() -> dict:
    try:
        with open(ACCOUNTS_FILE, "r", encoding="utf-8") as f:
            d = json.load(f)
        return d if isinstance(d, dict) else {}
    except (OSError, ValueError):
        return {}


def write_accounts(data: dict) -> None:
    tmp = ACCOUNTS_FILE + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(data, f, indent=2)
    os.replace(tmp, ACCOUNTS_FILE)


def merge_saves(a: dict, b: dict) -> dict:
    if not isinstance(a, dict):
        a = {}
    if not isinstance(b, dict):
        b = {}
    out = dict(a)
    for dict_key in ("completed_levels", "collected_nodes", "upgrades", "unlocked_worlds", "quests_claimed"):
        merged = dict(a.get(dict_key, {}) if isinstance(a.get(dict_key), dict) else {})
        for k, v in (b.get(dict_key, {}) if isinstance(b.get(dict_key), dict) else {}).items():
            merged[k] = v
        out[dict_key] = merged
    plants = list(a.get("unlocked_plants", []) if isinstance(a.get("unlocked_plants"), list) else [])
    for p in (b.get("unlocked_plants", []) if isinstance(b.get("unlocked_plants"), list) else []):
        if p not in plants:
            plants.append(p)
    out["unlocked_plants"] = plants
    for num_key in ("coins", "gems", "world_keys"):
        out[num_key] = max(int(a.get(num_key, 0) or 0), int(b.get(num_key, 0) or 0))
    if not out.get("player_name") and b.get("player_name"):
        out["player_name"] = str(b["player_name"])[:20]
    if not out.get("intro") and b.get("intro") in ("proceed", "skip"):
        out["intro"] = b["intro"]
    # Merge friends
    fr = list(a.get("friends", []) if isinstance(a.get("friends"), list) else [])
    seen = {f.get("uid") for f in fr if isinstance(f, dict)}
    for f2 in (b.get("friends", []) if isinstance(b.get("friends"), list) else []):
        if isinstance(f2, dict) and f2.get("uid") and f2["uid"] not in seen:
            fr.append(f2)
            seen.add(f2["uid"])
    out["friends"] = fr
    return out


def mail_settings() -> dict:
    cfg = {}
    for candidate in (MAIL_CONFIG, os.path.join(ROOT, "mail_config.json")):
        if os.path.exists(candidate):
            try:
                with open(candidate, "r", encoding="utf-8") as f:
                    data = json.load(f)
                if isinstance(data, dict):
                    cfg = {k: str(v).strip() for k, v in data.items() if v is not None}
                break
            except (OSError, ValueError) as e:
                print(f"[mail] could not read {candidate}: {e}")
    for key in ("host", "port", "user", "pass", "from"):
        val = os.environ.get("SMTP_" + key.upper())
        if val:
            cfg["smtp_" + key] = val
    for opt in ("game_url", "geo_lookup", "behind_proxy"):
        val = os.environ.get("OG_" + opt.upper())
        if val:
            cfg[opt] = val
    return cfg


def cfg_flag(cfg: dict, key: str, default: bool = True) -> bool:
    val = cfg.get(key)
    if val is None or val == "":
        return default
    return str(val).strip().lower() not in ("false", "0", "no", "off")


def lookup_country(ip: str, cfg: dict) -> tuple[str, str]:
    if not cfg_flag(cfg, "geo_lookup", True):
        return "", ""
    try:
        addr = ipaddress.ip_address(ip)
        target = "" if (addr.is_private or addr.is_loopback or addr.is_link_local) else ip
    except ValueError:
        target = ""
    hit = _GEO_CACHE.get(target)
    if hit and time.time() - hit[0] < 3600:
        return hit[1]
    for url, parse in GEO_PROVIDERS:
        try:
            req = urllib.request.Request(url.format(ip=target), headers={"User-Agent": "online-garden-game"})
            with urllib.request.urlopen(req, timeout=2) as r:
                found = parse(json.load(r))
            if found and found[0]:
                res = (str(found[0])[:60], str(found[1] or "").strip().upper()[:2])
                _GEO_CACHE[target] = (time.time(), res)
                return res
        except Exception:
            continue
    return "", ""


def flag_emoji(code: str) -> str:
    if len(code) == 2 and code.isascii() and code.isalpha():
        return "".join(chr(0x1F1E6 + ord(c) - 65) for c in code.upper())
    return ""


def describe_device(ua: str) -> str:
    low = (ua or "").lower()
    if "iphone" in low or "ipod" in low:
        kind = "iPhone"
    elif "ipad" in low:
        kind = "iPad"
    elif "android" in low:
        kind = "Android"
    elif "windows" in low:
        kind = "Desktop (Windows)"
    elif "cros" in low:
        kind = "Desktop (ChromeOS)"
    elif "macintosh" in low or "mac os x" in low:
        kind = "Desktop (macOS)"
    elif "linux" in low or "x11" in low:
        kind = "Desktop (Linux)"
    else:
        kind = "Web"
    browser = ""
    for needle, name in (
        ("edg/", "Edge"), ("opr/", "Opera"), ("firefox", "Firefox"),
        ("chrome", "Chrome"), ("safari", "Safari"),
    ):
        if needle in low:
            browser = name
            break
    return kind + (" \u00b7 " + browser if browser else "")


def build_email(code: str, geo: tuple[str, str], device: str, when: str, game_url: str = "", has_logo: bool = True):
    country, cc = geo
    emoji = flag_emoji(cc)
    place = f"{emoji} {country}".strip() if country else "Unknown location"
    esc = htmllib.escape
    text = (
        f"Your verification code:\n\n{code}\n\n"
        f"You're almost there! Go back to {GAME_NAME} and enter the code above. "
        "It only works with the e-mail address that received this message, and it expires in 10 minutes.\n\n"
        + (f"Back to the game: {game_url}\n\n" if game_url else "")
        + f"Where the request came from\n  Location: {place}\n  Device:   {device}\n  Time:     {when}\n\n"
        "If this wasn't you, you can ignore this e-mail. Nobody can use the code without access to your inbox.\n\n"
        "Good games!\nThe Online Garden team\n\n"
        "Fan-made game. Not affiliated with or endorsed by EA or PopCap."
    )
    flag_img = ""
    if country and len(cc) == 2 and cc.isalpha():
        flag_img = (
            f'<img src="https://flagcdn.com/w40/{cc.lower()}.png" width="28" height="21" alt="{esc(emoji)}" '
            'style="vertical-align:middle;border-radius:3px;margin-right:8px;border:0">'
        )
    logo = (
        f'<img src="cid:{LOGO_CID}" width="360" alt="{esc(GAME_NAME)}" style="display:block;border:0;max-width:100%;height:auto">'
        if has_logo else f'<div style="font-size:26px;font-weight:bold;color:#ffb000">{esc(GAME_NAME)}</div>'
    )
    link = (
        f'<tr><td style="padding:0 24px 20px;font-size:16px"><a href="{esc(game_url)}" style="color:#7fa6ff">Back to the game!</a></td></tr>'
        if game_url else ""
    )
    lbl = "padding:5px 14px 5px 0;font-size:13px;color:#9aa0c8;vertical-align:middle;white-space:nowrap"
    val = "padding:5px 0;font-size:15px;color:#ffffff;vertical-align:middle"
    html = f"""<!DOCTYPE html>
<html><head><meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1"><meta name="color-scheme" content="dark"><meta name="supported-color-schemes" content="dark"></head>
<body style="margin:0;padding:0;background:#1d1f31">
<table role="presentation" width="100%" cellpadding="0" cellspacing="0" style="background:#1d1f31"><tr><td align="center" style="padding:24px 12px">
<table role="presentation" width="600" cellpadding="0" cellspacing="0" style="max-width:600px;width:100%;background:#1d1f31;font-family:Arial,Helvetica,sans-serif;color:#ffffff">
<tr><td align="center" style="padding:6px 0 30px">{logo}</td></tr>
<tr><td style="padding:0 24px;font-size:16px;color:#e6e8f5">Your verification code:</td></tr>
<tr><td style="padding:8px 24px 20px;font-size:46px;line-height:1.1;font-weight:bold;letter-spacing:8px;color:#ffffff">{esc(code)}</td></tr>
<tr><td style="padding:0 24px 20px;font-size:16px;line-height:1.6;color:#e6e8f5">You're almost there! Go back to {esc(GAME_NAME)} and enter the code above. It only works with the e-mail address that received this message, and it expires in 10 minutes.</td></tr>
{link}
<tr><td style="padding:0 24px 22px"><table role="presentation" width="100%" cellpadding="0" cellspacing="0" style="background:#272a44;border-radius:10px"><tr><td style="padding:14px 18px">
<div style="font-size:12px;letter-spacing:1px;text-transform:uppercase;color:#9aa0c8;padding-bottom:6px">Where the request came from</div>
<table role="presentation" cellpadding="0" cellspacing="0">
<tr><td style="{lbl}">Location</td><td style="{val}">{flag_img}{esc(country) if country else "Unknown location"}</td></tr>
<tr><td style="{lbl}">Device</td><td style="{val}">{esc(device)}</td></tr>
<tr><td style="{lbl}">Time</td><td style="{val}">{esc(when)}</td></tr>
</table>
<div style="font-size:13px;line-height:1.5;color:#b9bedf;padding-top:8px">If this wasn't you, you can ignore this e-mail. Nobody can use the code without access to your inbox.</div>
</td></tr></table></td></tr>
<tr><td style="padding:0 24px 22px;font-size:16px;line-height:1.6;color:#e6e8f5">Good games!<br><br>The Online Garden team</td></tr>
<tr><td style="padding:0 24px"><div style="border-top:1px solid #3a3d58;padding:16px 0 4px;font-size:12px;line-height:1.6;color:#8a8fb0">This code works for 10 minutes. Fan-made game, not affiliated with or endorsed by EA or PopCap.</div></td></tr>
</table></td></tr></table></body></html>"""
    return text, html


def send_code_sync(email: str, code: str, ip: str, ua: str) -> tuple[bool, bool]:
    """Returns (ok, is_dev_mode)."""
    cfg = mail_settings()
    geo = lookup_country(ip, cfg)
    device = describe_device(ua)
    when = datetime.now(timezone.utc).strftime("%b %d, %Y, %H:%M UTC")
    host = cfg.get("smtp_host")
    if host:
        try:
            user = cfg.get("smtp_user", "")
            has_logo = os.path.exists(MAIL_LOGO)
            text, html = build_email(code, geo, device, when, cfg.get("game_url", ""), has_logo)
            msg = EmailMessage()
            msg["Subject"] = f"Your {GAME_NAME} verification code"
            msg["From"] = cfg.get("smtp_from") or user or "noreply@localhost"
            msg["To"] = email
            msg.set_content(text)
            msg.add_alternative(html, subtype="html")
            if has_logo:
                with open(MAIL_LOGO, "rb") as f:
                    msg.get_payload()[1].add_related(f.read(), "image", "png", cid=f"<{LOGO_CID}>")
            with smtplib.SMTP(host, int(cfg.get("smtp_port") or 587), timeout=10) as s:
                s.starttls()
                if user:
                    s.login(user, cfg.get("smtp_pass", ""))
                s.send_message(msg)
            return True, False
        except Exception as e:
            print(f"[mail] could not send e-mail: {e}")
            return False, False
    print(f"[DEV] No smtp_host configured. Verification code for {email}: {code} ({geo}, {device})")
    return True, True


# ================================================================ HTTP API with CORS
@web.middleware
async def cors_middleware(request: web.Request, handler):
    if request.method == "OPTIONS":
        resp = web.Response(status=204)
    else:
        resp = await handler(request)
    resp.headers["Access-Control-Allow-Origin"] = "*"
    resp.headers["Access-Control-Allow-Methods"] = "GET, POST, OPTIONS"
    resp.headers["Access-Control-Allow-Headers"] = "Content-Type, Authorization"
    return resp


def json_err(code: str, message: str, status: int = 400, **extra):
    return web.json_response({"ok": False, "error": code, "message": message, **extra}, status=status)


async def api_health(_req):
    return web.json_response({"ok": True, "online_users": len(USERS), "public_rooms": sum(1 for r in ROOMS.values() if r["public"])})


async def api_news(_req):
    for p in (os.path.join(BASE, "news.txt"), NEWS_FILE):
        if os.path.exists(p):
            with open(p, "r", encoding="utf-8") as f:
                return web.Response(text=f.read(), content_type="text/plain")
    return web.Response(text="# News\n- Welcome to Plants vs. Zombies: The Online Garden!", content_type="text/plain")


async def api_register(req: web.Request):
    data = await req.json()
    em = str(data.get("email", "")).strip().lower()
    if len(em) > 120 or not EMAIL_RE.match(em):
        return json_err("bad_email", "Please enter a valid e-mail address.")
    code = f"{secrets.randbelow(10 ** 6):06d}"
    salt = secrets.token_hex(8)
    PENDING[em] = {
        "salt": salt,
        "hash": hashlib.sha256((salt + code).encode()).hexdigest(),
        "exp": time.time() + CODE_TTL,
        "tries": 0,
        "sent": time.time(),
    }
    ip = req.headers.get("X-Forwarded-For", req.remote or "").split(",")[0].strip()
    ua = req.headers.get("User-Agent", "")
    ok, is_dev = await asyncio.to_thread(send_code_sync, em, code, ip, ua)
    if not ok:
        PENDING.pop(em, None)
        return json_err("send_failed", "We couldn't send the e-mail. Try again later.", 502)
    out = {"ok": True, "wait": RESEND_WAIT}
    if is_dev:
        out["dev_code"] = code
    return web.json_response(out)


async def api_resend(req: web.Request):
    data = await req.json()
    em = str(data.get("email", "")).strip().lower()
    p = PENDING.get(em)
    if not p:
        return json_err("no_pending", "Enter your e-mail address first.")
    left = int(RESEND_WAIT - (time.time() - p["sent"]))
    if left > 0:
        return json_err("wait", f"Please wait {left} seconds.", 429, wait=left)
    return await api_register(req)


async def api_verify(req: web.Request):
    data = await req.json()
    em = str(data.get("email", "")).strip().lower()
    code = str(data.get("code", "")).strip()
    p = PENDING.get(em)
    if not p:
        return json_err("no_pending", "Request a code first.")
    if time.time() > p["exp"]:
        PENDING.pop(em, None)
        return json_err("expired", "That code has expired. Send a new one.")
    if p["tries"] >= MAX_TRIES:
        return json_err("too_many", "Too many wrong tries. Send a new code.", 429)
    p["tries"] += 1
    guess = hashlib.sha256((p["salt"] + code).encode()).hexdigest()
    if not hmac.compare_digest(guess, p["hash"]):
        return json_err("wrong_code", "That code isn't right.", 400, left=MAX_TRIES - p["tries"])
    PENDING.pop(em, None)

    accts = load_accounts()
    entry = accts.get(em, {})
    client_save = data.get("save", {}) if isinstance(data.get("save"), dict) else {}
    cloud_save = entry.get("save", {}) if isinstance(entry.get("save"), dict) else {}
    merged = merge_saves(client_save, cloud_save)
    restored = bool(cloud_save) and json.dumps(merged, sort_keys=True) != json.dumps(client_save, sort_keys=True)
    rewarded_now = not bool(entry.get("rewarded"))
    if rewarded_now:
        merged["gems"] = int(merged.get("gems", 0)) + GEM_REWARD
    now = int(time.time())
    accts[em] = {"save": merged, "rewarded": True, "updated": now}
    write_accounts(accts)
    return web.json_response({"ok": True, "email": em, "restored": restored, "reward": GEM_REWARD if rewarded_now else 0, "save": merged, "synced": now})


async def api_sync(req: web.Request):
    data = await req.json()
    em = str(data.get("email", "")).strip().lower()
    if not em:
        return json_err("not_linked", "Register an e-mail first to use cloud save.")
    accts = load_accounts()
    entry = accts.get(em, {})
    client_save = data.get("save", {}) if isinstance(data.get("save"), dict) else {}
    merged = merge_saves(client_save, entry.get("save", {}))
    now = int(time.time())
    accts[em] = {"save": merged, "rewarded": bool(entry.get("rewarded", True)), "updated": now}
    write_accounts(accts)
    return web.json_response({"ok": True, "synced": now, "save": merged})


async def api_logout(req: web.Request):
    return web.json_response({"ok": True})


# ================================================================ Real-Time Multiplayer, Chat & Friends Hub (/ws)
USERS: dict[str, dict] = {}         # uid -> {ws, uid, name, verified, status, room}
ROOMS: dict[str, dict] = {}         # code -> {code, name, mode, mission, public, host_uid, host_name, host_verified, members:{peer_id:uid}, next_id, in_match}
GLOBAL_CHAT: list[dict] = []        # last 60 global chat messages


def _new_room_code() -> str:
    for _ in range(100):
        c = "".join(random.choice(ROOM_CODE_CHARS) for _ in range(6))
        if c not in ROOMS:
            return c
    return secrets.token_hex(3).upper()


async def _send_ws(ws: web.WebSocketResponse, obj: dict) -> None:
    if not ws.closed:
        try:
            await ws.send_json(obj)
        except Exception:
            pass


def _room_summary(r: dict) -> dict:
    return {
        "code": r["code"],
        "name": r["name"],
        "mode": r["mode"],
        "mission": r["mission"],
        "public": r["public"],
        "host_uid": r["host_uid"],
        "host_name": r["host_name"],
        "host_verified": r["host_verified"],
        "players": len(r["members"]),
        "max": 4,
        "in_match": r["in_match"],
    }


async def _broadcast_all(obj: dict) -> None:
    for u in list(USERS.values()):
        await _send_ws(u["ws"], obj)


async def _broadcast_rooms() -> None:
    pub = [_room_summary(r) for r in ROOMS.values() if r["public"]]
    await _broadcast_all({"op": "rooms", "rooms": pub, "online": len(USERS)})


async def _broadcast_presence(uid: str, online: bool) -> None:
    u = USERS.get(uid)
    await _broadcast_all({
        "op": "presence",
        "uid": uid,
        "name": u["name"] if u else "",
        "verified": u["verified"] if u else False,
        "online": online,
        "room": u["room"] if u else "",
        "status": u["status"] if u else "offline",
    })


async def _leave_room(uid: str) -> None:
    u = USERS.get(uid)
    if not u or not u["room"]:
        return
    code = u["room"]
    u["room"] = ""
    u["status"] = "online"
    r = ROOMS.get(code)
    if not r:
        return
    peer_id = None
    for pid, m_uid in list(r["members"].items()):
        if m_uid == uid:
            peer_id = pid
            r["members"].pop(pid, None)
            break
    if peer_id == 1:
        # Host left -> close room
        for m_uid in list(r["members"].values()):
            mu = USERS.get(m_uid)
            if mu:
                mu["room"] = ""
                mu["status"] = "online"
                await _send_ws(mu["ws"], {"op": "room_closed"})
        ROOMS.pop(code, None)
    elif peer_id is not None:
        for m_uid in list(r["members"].values()):
            mu = USERS.get(m_uid)
            if mu:
                await _send_ws(mu["ws"], {"op": "peer_leave", "id": peer_id})
    await _broadcast_rooms()
    await _broadcast_presence(uid, True)


async def ws_handler(req: web.Request):
    ws = web.WebSocketResponse(max_msg_size=4 * 1024 * 1024, heartbeat=25.0)
    await ws.prepare(req)
    uid = ""
    try:
        async for msg in ws:
            if msg.type == WSMsgType.BINARY:
                if not uid or len(msg.data) < 2:
                    continue
                u = USERS.get(uid)
                if not u or not u["room"]:
                    continue
                r = ROOMS.get(u["room"])
                if not r:
                    continue
                my_pid = next((pid for pid, m in r["members"].items() if m == uid), 0)
                if not my_pid:
                    continue
                target = struct.unpack("<H", msg.data[:2])[0]
                out = struct.pack("<H", my_pid) + msg.data[2:]
                if target == 0:
                    for pid, m_uid in list(r["members"].items()):
                        if pid != my_pid and m_uid in USERS and not USERS[m_uid]["ws"].closed:
                            await USERS[m_uid]["ws"].send_bytes(out)
                elif target in r["members"]:
                    m_uid = r["members"][target]
                    if m_uid in USERS and not USERS[m_uid]["ws"].closed:
                        await USERS[m_uid]["ws"].send_bytes(out)
                continue

            if msg.type != WSMsgType.TEXT:
                continue
            try:
                m = json.loads(msg.data)
            except ValueError:
                continue
            op = str(m.get("op", ""))

            if op == "hello":
                uid = str(m.get("uid", "")).strip()[:24] or ("OG-" + secrets.token_hex(3).upper())
                name = str(m.get("name", "Player")).strip()[:20] or "Player"
                verified = bool(m.get("verified", False))
                USERS[uid] = {"ws": ws, "uid": uid, "name": name, "verified": verified, "status": "online", "room": ""}
                await _send_ws(ws, {
                    "op": "welcome",
                    "uid": uid,
                    "online": len(USERS),
                    "rooms": [_room_summary(r) for r in ROOMS.values() if r["public"]],
                    "chat_history": GLOBAL_CHAT[-30:],
                    "users": [{"uid": x["uid"], "name": x["name"], "verified": x["verified"], "room": x["room"], "status": x["status"]} for x in USERS.values()],
                })
                await _broadcast_presence(uid, True)

            elif op == "list_rooms":
                await _send_ws(ws, {"op": "rooms", "rooms": [_room_summary(r) for r in ROOMS.values() if r["public"]], "online": len(USERS)})

            elif op == "create_room" and uid in USERS:
                await _leave_room(uid)
                u = USERS[uid]
                code = _new_room_code()
                ROOMS[code] = {
                    "code": code,
                    "name": str(m.get("name", f"{u['name']}'s Garden"))[:32],
                    "mode": str(m.get("mode", "coop")),
                    "mission": str(m.get("mission", "Ancient Egypt - Day 1"))[:40],
                    "public": bool(m.get("public", True)),
                    "host_uid": uid,
                    "host_name": u["name"],
                    "host_verified": u["verified"],
                    "members": {1: uid},
                    "next_id": 2,
                    "in_match": False,
                }
                u["room"] = code
                u["status"] = "in_lobby"
                await _send_ws(ws, {"op": "hosted", "code": code, "room": _room_summary(ROOMS[code])})
                await _broadcast_rooms()
                await _broadcast_presence(uid, True)

            elif op == "update_room" and uid in USERS:
                u = USERS[uid]
                r = ROOMS.get(u["room"])
                if r and r["host_uid"] == uid:
                    if "mode" in m: r["mode"] = str(m["mode"])
                    if "mission" in m: r["mission"] = str(m["mission"])[:40]
                    if "public" in m: r["public"] = bool(m["public"])
                    if "in_match" in m: r["in_match"] = bool(m["in_match"])
                    if "name" in m: r["name"] = str(m["name"])[:32]
                    await _broadcast_rooms()

            elif op == "join_room" and uid in USERS:
                code = str(m.get("code", "")).strip().upper().replace("-", "")
                r = ROOMS.get(code)
                if not r:
                    await _send_ws(ws, {"op": "room_error", "msg": f"No active room {code}."})
                    continue
                if len(r["members"]) >= MAX_ROOM_SIZE:
                    await _send_ws(ws, {"op": "room_error", "msg": "Room is full."})
                    continue
                await _leave_room(uid)
                pid = r["next_id"]
                r["next_id"] += 1
                r["members"][pid] = uid
                USERS[uid]["room"] = code
                USERS[uid]["status"] = "in_lobby"
                await _send_ws(ws, {"op": "joined", "id": pid, "code": code, "room": _room_summary(r)})
                host_u = USERS.get(r["host_uid"])
                if host_u:
                    await _send_ws(host_u["ws"], {"op": "peer_join", "id": pid, "uid": uid, "name": USERS[uid]["name"]})
                await _broadcast_rooms()
                await _broadcast_presence(uid, True)

            elif op == "leave_room" and uid in USERS:
                await _leave_room(uid)

            elif op == "chat" and uid in USERS:
                u = USERS[uid]
                text = str(m.get("text", "")).strip()[:220]
                if not text:
                    continue
                ch = str(m.get("channel", "global"))
                pkt = {
                    "op": "chat",
                    "channel": ch,
                    "uid": uid,
                    "name": u["name"],
                    "verified": u["verified"],
                    "text": text,
                    "ts": int(time.time()),
                }
                if ch == "global":
                    GLOBAL_CHAT.append(pkt)
                    if len(GLOBAL_CHAT) > 60:
                        GLOBAL_CHAT.pop(0)
                    await _broadcast_all(pkt)
                elif ch == "room" and u["room"] in ROOMS:
                    for m_uid in list(ROOMS[u["room"]]["members"].values()):
                        if m_uid in USERS:
                            await _send_ws(USERS[m_uid]["ws"], pkt)
                elif ch == "dm":
                    to_uid = str(m.get("to", ""))
                    pkt["to"] = to_uid
                    await _send_ws(ws, pkt)
                    if to_uid in USERS and to_uid != uid:
                        await _send_ws(USERS[to_uid]["ws"], pkt)

            elif op in ("friend_req", "friend_accept", "friend_invite") and uid in USERS:
                to_uid = str(m.get("to", "")).strip().upper()
                u = USERS[uid]
                if to_uid in USERS:
                    await _send_ws(USERS[to_uid]["ws"], {
                        "op": op,
                        "from_uid": uid,
                        "from_name": u["name"],
                        "from_verified": u["verified"],
                        "room": u["room"],
                        "mode": ROOMS[u["room"]]["mode"] if u["room"] in ROOMS else "",
                    })
                    await _send_ws(ws, {"op": "social_ok", "action": op, "to": to_uid})
                else:
                    await _send_ws(ws, {"op": "social_note", "msg": f"User {to_uid} is not online right now (saved locally!)."})

    finally:
        if uid:
            await _leave_room(uid)
            USERS.pop(uid, None)
            await _broadcast_presence(uid, False)
    return ws


def create_app(serve_web_dir: str = "") -> web.Application:
    app = web.Application(middlewares=[cors_middleware])
    app.router.add_get("/api/health", api_health)
    app.router.add_get("/api/news", api_news)
    app.router.add_post("/api/account/register", api_register)
    app.router.add_post("/api/account/resend", api_resend)
    app.router.add_post("/api/account/verify", api_verify)
    app.router.add_post("/api/account/sync", api_sync)
    app.router.add_post("/api/account/logout", api_logout)
    app.router.add_get("/ws", ws_handler)
    if serve_web_dir and os.path.isdir(serve_web_dir):
        async def _idx(_r):
            return web.FileResponse(os.path.join(serve_web_dir, "index.html"))
        app.router.add_get("/", _idx)
        app.router.add_static("/", serve_web_dir, show_index=False)
    return app


def main():
    ap = argparse.ArgumentParser(description="PvZ: The Online Garden unified backend")
    ap.add_argument("--host", default="0.0.0.0")
    ap.add_argument("--port", type=int, default=int(os.environ.get("PORT", "8080")))
    ap.add_argument("--serve-web", action="store_true", help="Also serve ../web_export/ on /")
    args = ap.parse_args()
    web_dir = os.path.join(ROOT, "web_export") if args.serve_web else ""
    print(f"[Online Garden Server] http://{args.host}:{args.port}  (WS: /ws, API: /api/*)")
    if web_dir:
        print(f"[Online Garden Server] Serving static web build from {web_dir}")
    web.run_app(create_app(web_dir), host=args.host, port=args.port)


if __name__ == "__main__":
    main()
