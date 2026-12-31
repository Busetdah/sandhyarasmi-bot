#!/usr/bin/env bash
set -e

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
WORKER_FILE="$SCRIPT_DIR/cloudflare-worker.js"
ENV_FILE="$SCRIPT_DIR/.env"

if [ -f "$ENV_FILE" ]; then
  # Load environment variables if defined
  export $(grep -v '^#' "$ENV_FILE" | xargs -d '\n' 2>/dev/null || true)
fi

CF_ACCOUNT_ID="${CF_ACCOUNT_ID:-$1}"
CF_API_TOKEN="${CF_API_TOKEN:-$2}"
SCRIPT_NAME="${CF_SCRIPT_NAME:-tg-relay}"

if [ -z "$CF_ACCOUNT_ID" ] || [ -z "$CF_API_TOKEN" ]; then
  echo "=========================================================="
  echo " Cloudflare Worker Auto-Deploy"
  echo "=========================================================="
  echo "Penggunaan:"
  echo "  ./deploy-worker.sh <CF_ACCOUNT_ID> <CF_API_TOKEN> [SCRIPT_NAME]"
  echo ""
  echo "Atau tambahkan ke .env:"
  echo "  CF_ACCOUNT_ID=xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx"
  echo "  CF_API_TOKEN=xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx"
  echo "  CF_SCRIPT_NAME=tg-relay"
  echo ""
  echo "Cara dapatkan Account ID & API Token:"
  echo "1. Account ID: Buka dashboard Cloudflare -> Workers & Pages (ada di sidebar kanan)."
  echo "2. API Token: Buka dash.cloudflare.com/profile/api-tokens -> Create Token -> Edit Cloudflare Workers template."
  echo "=========================================================="
  exit 1
fi

echo "Deploying $WORKER_FILE to Cloudflare Worker '$SCRIPT_NAME'..."

RESPONSE=$(curl -s -X PUT "https://api.cloudflare.com/client/v4/accounts/$CF_ACCOUNT_ID/workers/scripts/$SCRIPT_NAME" \
  -H "Authorization: Bearer $CF_API_TOKEN" \
  -F 'metadata={"main_module":"worker.js","keep_bindings":["plain_text","json","secret_text","secret_key"]};type=application/json' \
  -F "worker.js=@$WORKER_FILE;filename=worker.js;type=application/javascript+module")

SUCCESS=$(echo "$RESPONSE" | grep -Eo '"success":\s*true' || true)

if [ -n "$SUCCESS" ]; then
  echo "✅ Berhasil deploy ke Cloudflare Workers!"
else
  echo "❌ Gagal deploy. Respons Cloudflare:"
  echo "$RESPONSE"
  exit 1
fi
