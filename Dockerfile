FROM node:20-alpine

WORKDIR /app
COPY package.json ./
COPY codec.js worker.js server.js ./
COPY README.md openapi.yaml ./
COPY public ./public

ENV NODE_ENV=production
ENV PORT=3000
EXPOSE 3000

CMD ["node", "server.js"]
