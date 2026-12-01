FROM python:3.12-slim
WORKDIR /app
COPY server/requirements.txt ./server/requirements.txt
RUN pip install --no-cache-dir -r server/requirements.txt
COPY server ./server
COPY assets/online_garden/email_logo.png ./assets/online_garden/email_logo.png
COPY assets/online_garden/news.txt ./assets/online_garden/news.txt
EXPOSE 8080
CMD ["python", "server/online_garden_server.py"]
