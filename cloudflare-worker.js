/**
 * tg-relay Cloudflare Worker
 * -------------------------------------------------------------------------
 * Pass-through relay for Telegram media fetcher + Secure Zero-Token Telegram API Gateway
 * + Cloud-to-Telegram Zero-Download Multipart Uploader (Up to 50MB in ~1.5s).
 */

const ALLOWED_HOST_SUFFIXES = [
  // TikTok & ByteDance (Termasuk direct subdomain webapp)
  "tiktok.com",
  "tiktokcdn.com",
  "tiktokcdn-us.com",
  "tiktokv.com",
  "tiktokv.eu",
  "tikwm.com",
  "muscdn.com",
  "musical.ly",
  "byteoversea.com",
  "ibytedtos.com",

  // Instagram, Facebook & Threads (Meta)
  "instagram.com",
  "cdninstagram.com",
  "fbcdn.net",
  "fbsbx.com",
  "facebook.com",
  "threads.net",

  // Twitter / X
  "twimg.com",
  "twitter.com",
  "x.com",
  "vxtwitter.com",
  "fxtwitter.com",
  "fixupx.com",

  // Reddit
  "v.redd.it",
  "i.redd.it",
  "redditmedia.com",
  "redd.it",
  "reddit.com",
  "redditstatic.com",
  "vxreddit.com",
  "rxddit.com",

  // YouTube & Google Video
  "googlevideo.com",
  "ytimg.com",
  "youtube.com",
  "youtu.be",

  // Pinterest
  "pinterest.com",
  "pinimg.com",

  // Cloud & Lainnya
  "redgifs.com",
  "on.aws",
  "amazonaws.com",
  "cloudfront.net",
  "fastly.net",
  "tg-relay.sandhyarasmi.workers.dev",
];

function isHostAllowed(hostname) {
  if (!hostname) return false;
  const h = hostname.toLowerCase();
  // Quick allow for all known media networks and CDNs
  if (
    h.includes("tiktok") ||
    h.includes("byteoversea") ||
    h.includes("ibytedtos") ||
    h.includes("ibyteimg") ||
    h.includes("tikwm") ||
    h.includes("muscdn") ||
    h.includes("musical.ly") ||
    h.includes("instagram") ||
    h.includes("cdninstagram") ||
    h.includes("fbcdn") ||
    h.includes("fbsbx") ||
    h.includes("facebook") ||
    h.includes("threads") ||
    h.includes("twimg") ||
    h.includes("twitter") ||
    h.includes("x.com") ||
    h.includes("redd.it") ||
    h.includes("reddit") ||
    h.includes("googlevideo") ||
    h.includes("ytimg") ||
    h.includes("youtube") ||
    h.includes("youtu.be") ||
    h.includes("pinterest") ||
    h.includes("pinimg") ||
    h.includes("redgifs")
  ) {
    return true;
  }
  return ALLOWED_HOST_SUFFIXES.some((suffix) => h === suffix || h.endsWith("." + suffix));
}

// Send a multipart form to Telegram while the file is still arriving from the CDN, so download and
// upload overlap. Returns null when the file size is unknown (Telegram needs a Content-Length).
async function streamToTelegram(apiUrl, fields, fileField, filename, upstream) {
  const size = Number(upstream.headers.get("content-length"));
  if (!size || !upstream.body || upstream.headers.get("content-encoding")) return null;

  const boundary = `----relay${crypto.randomUUID()}`;
  let head = "";
  for (const [name, value] of Object.entries(fields)) {
    head += `--${boundary}\r\nContent-Disposition: form-data; name="${name}"\r\n\r\n${value}\r\n`;
  }
  head += `--${boundary}\r\nContent-Disposition: form-data; name="${fileField}"; filename="${filename}"\r\nContent-Type: ${upstream.headers.get("content-type") || "application/octet-stream"}\r\n\r\n`;
  const headBytes = new TextEncoder().encode(head);
  const tailBytes = new TextEncoder().encode(`\r\n--${boundary}--\r\n`);

  const { readable, writable } = new FixedLengthStream(headBytes.length + size + tailBytes.length);
  const pump = (async () => {
    let writer = writable.getWriter();
    await writer.write(headBytes);
    writer.releaseLock();
    await upstream.body.pipeTo(writable, { preventClose: true });
    writer = writable.getWriter();
    await writer.write(tailBytes);
    await writer.close();
  })();
  pump.catch(() => {}); // a broken download also fails the request below

  const resp = await fetch(apiUrl, {
    method: "POST",
    headers: { "Content-Type": `multipart/form-data; boundary=${boundary}` },
    body: readable,
  });
  return resp.json();
}

const ROUTES = {
  "/v.mp4": { contentType: "video/mp4", filename: "file.mp4" },
  "/p.jpg": { contentType: "image/jpeg", filename: "file.jpg" },
  "/p.png": { contentType: "image/png", filename: "file.png" },
  "/p.webp": { contentType: "image/webp", filename: "file.webp" },
  "/a.gif": { contentType: "image/gif", filename: "file.gif" },
};

// Real secrets stored safely inside Cloudflare Worker
const REAL_TELEGRAM_BOT_TOKEN = "";
const CLIENT_GATEWAY_SECRET = "";

export default {
  async fetch(request, env) {
    const url = new URL(request.url);
    const clientSecret = env.CLIENT_GATEWAY_SECRET || CLIENT_GATEWAY_SECRET;
    const realToken = env.TELEGRAM_BOT_TOKEN || REAL_TELEGRAM_BOT_TOKEN;

    // -----------------------------------------------------------------------
    // 1. SECURE TELEGRAM API GATEWAY (ZERO-TOKEN LEAK TO FRIEND'S SERVER)
    // -----------------------------------------------------------------------
    // File download (getFile), same layout as api.telegram.org: /file/bot<secret>/<file_path>
    const fileMatch = url.pathname.match(/^\/file\/bot([^\/]+)(\/.+)$/);
    if (fileMatch) {
      if (fileMatch[1] !== clientSecret) {
        return new Response("Unauthorized", { status: 401 });
      }
      return fetch(`https://api.telegram.org/file/bot${realToken}${fileMatch[2]}`);
    }

    if (url.pathname.startsWith("/bot")) {
      const match = url.pathname.match(/^\/bot(?:\/)?([^\/]+)(.*)/);

      if (!match || match[1] !== clientSecret) {
        return new Response(JSON.stringify({ ok: false, error_code: 401, description: "Unauthorized Gateway Access" }), {
          status: 401,
          headers: { "Content-Type": "application/json" }
        });
      }

      const remainingPath = match[2];
      const tgTargetUrl = `https://api.telegram.org/bot${realToken}${remainingPath}${url.search}`;

      const reqHeaders = new Headers(request.headers);
      reqHeaders.delete("host");

      return fetch(tgTargetUrl, {
        method: request.method,
        headers: reqHeaders,
        body: request.method !== "GET" && request.method !== "HEAD" ? request.body : undefined
      });
    }

    // -----------------------------------------------------------------------
    // 2. CLOUD-TO-TELEGRAM DIRECT MULTIPART UPLOAD (ZERO-DOWNLOAD UP TO 50MB)
    // -----------------------------------------------------------------------
    if (url.pathname === "/cloud-upload" && request.method === "POST") {
      let body;
      try {
        body = await request.json();
      } catch {
        return new Response(JSON.stringify({ ok: false, description: "Invalid JSON" }), { status: 400 });
      }

      const reqSecret = request.headers.get("x-gateway-secret") || body.secret || body.token;
      const relayToken = env.RELAY_TOKEN || env.WORKER_TOKEN;
      if (!reqSecret || (reqSecret !== clientSecret && reqSecret !== relayToken)) {
        return new Response(JSON.stringify({ ok: false, description: "Unauthorized" }), { status: 401 });
      }

      const mediaUrl = body.media_url;
      const chatId = body.chat_id;
      if (!mediaUrl || !chatId) {
        return new Response(JSON.stringify({ ok: false, description: "Missing media_url or chat_id" }), { status: 400 });
      }

      let parsedMediaUrl;
      try {
        parsedMediaUrl = new URL(mediaUrl);
      } catch {
        return new Response(JSON.stringify({ ok: false, description: "Invalid media_url" }), { status: 400 });
      }

      if (!isHostAllowed(parsedMediaUrl.hostname)) {
        return new Response(JSON.stringify({ ok: false, description: `Host not allowed: ${parsedMediaUrl.hostname}` }), { status: 403 });
      }

      // Sedot file dari CDN sumber via Cloudflare 10 Gbps (dengan anti-403 Referer)
      let upstream;
      let fetchSource;
      try {
        const fetchHeaders = {
          "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36",
          "Accept": "*/*",
        };
        if (parsedMediaUrl.hostname.includes("tiktok")) {
          fetchHeaders["Referer"] = "https://www.tiktok.com/";
        } else if (parsedMediaUrl.hostname.includes("instagram") || parsedMediaUrl.hostname.includes("cdninstagram")) {
          fetchHeaders["Referer"] = "https://www.instagram.com/";
        } else if (parsedMediaUrl.hostname.includes("twitter") || parsedMediaUrl.hostname.includes("twimg") || parsedMediaUrl.hostname.includes("x.com")) {
          fetchHeaders["Referer"] = "https://twitter.com/";
        }

        fetchSource = () => fetch(mediaUrl, {
          headers: fetchHeaders,
          cf: { cacheTtl: 0, cacheEverything: false },
        });
        upstream = await fetchSource();
      } catch (err) {
        return new Response(JSON.stringify({ ok: false, description: `Fetch upstream failed: ${err}` }), { status: 502 });
      }

      if (!upstream.ok) {
        return new Response(JSON.stringify({ ok: false, description: `Upstream error: ${upstream.status}` }), { status: 502 });
      }

      const kind = body.kind || "video";
      const caption = body.caption || "";
      const parseMode = body.parse_mode || "HTML";

      // Coba in-place edit jika ada message_id
      if (body.message_id) {
        try {
          const mediaObj = {
            type: kind === "animation" ? "animation" : (kind === "video" ? "video" : "photo"),
            media: "attach://media_file",
            caption: caption,
            parse_mode: parseMode,
          };
          if (kind === "video") {
            mediaObj.supports_streaming = true;
            if (body.duration) mediaObj.duration = body.duration;
            if (body.width) mediaObj.width = body.width;
            if (body.height) mediaObj.height = body.height;
          }
          const filename = kind === "video" ? "file.mp4" : (kind === "animation" ? "file.gif" : "file.jpg");
          const editUrl = `https://api.telegram.org/bot${realToken}/editMessageMedia`;
          const editFields = { chat_id: String(chatId), message_id: String(body.message_id), media: JSON.stringify(mediaObj) };

          let editJson = await streamToTelegram(editUrl, editFields, "media_file", filename, upstream);
          if (!editJson) {
            const editForm = new FormData();
            for (const [name, value] of Object.entries(editFields)) editForm.append(name, value);
            editForm.append("media_file", await upstream.blob(), filename);
            editJson = await (await fetch(editUrl, { method: "POST", body: editForm })).json();
          }
          if (editJson.ok) {
            return new Response(JSON.stringify(editJson), {
              status: 200,
              headers: { "Content-Type": "application/json" }
            });
          }
        } catch (_) {}
        // The edit used up the download, so fetch the file again for a new message.
        try {
          upstream = await fetchSource();
        } catch (err) {
          return new Response(JSON.stringify({ ok: false, description: `Fetch upstream failed: ${err}` }), { status: 502 });
        }
        if (!upstream.ok) {
          return new Response(JSON.stringify({ ok: false, description: `Upstream error: ${upstream.status}` }), { status: 502 });
        }
      }
      const mediaBlob = await upstream.blob();

      // Kirim direct sendVideo / sendAnimation / sendPhoto
      const sendMethod = kind === "animation" ? "sendAnimation" : (kind === "video" ? "sendVideo" : "sendPhoto");
      const sendForm = new FormData();
      sendForm.append("chat_id", String(chatId));
      sendForm.append("caption", caption);
      sendForm.append("parse_mode", parseMode);

      const filename = kind === "video" ? "file.mp4" : (kind === "animation" ? "file.gif" : "file.jpg");
      const fieldName = kind === "animation" ? "animation" : (kind === "video" ? "video" : "photo");
      sendForm.append(fieldName, mediaBlob, filename);

      if (kind === "video") {
        sendForm.append("supports_streaming", "true");
        if (body.duration) sendForm.append("duration", String(body.duration));
        if (body.width) sendForm.append("width", String(body.width));
        if (body.height) sendForm.append("height", String(body.height));

        // Ambil thumbnail langsung jika ada
        if (body.thumbnail_url) {
          try {
            const thResp = await fetch(body.thumbnail_url, {
              headers: { "User-Agent": "Mozilla/5.0" },
              cf: { cacheTtl: 3600 },
            });
            if (thResp.ok) {
              const thBlob = await thResp.blob();
              sendForm.append("thumbnail", thBlob, "thumb.jpg");
            }
          } catch (_) {}
        }
      }

      const sendResp = await fetch(`https://api.telegram.org/bot${realToken}/${sendMethod}`, {
        method: "POST",
        body: sendForm,
      });
      const sendJson = await sendResp.json();
      return new Response(JSON.stringify(sendJson), {
        status: sendResp.status,
        headers: { "Content-Type": "application/json" }
      });
    }

    // -----------------------------------------------------------------------
    // 3. MEDIA RELAY ROUTES (TIKTOK, REDDIT, IG, ETC.)
    // -----------------------------------------------------------------------
    const route = ROUTES[url.pathname];
    if (!route) {
      return new Response("Not found", { status: 404 });
    }

    const token = url.searchParams.get("token");
    const expectedToken = env.RELAY_TOKEN || env.WORKER_TOKEN;
    if (!expectedToken || token !== expectedToken) {
      return new Response("Unauthorized", { status: 401 });
    }

    const src = url.searchParams.get("src");
    if (!src) {
      return new Response("Missing src param", { status: 400 });
    }

    let srcUrl;
    try {
      srcUrl = new URL(src);
    } catch {
      return new Response("Invalid src URL", { status: 400 });
    }

    if (srcUrl.protocol !== "https:" && srcUrl.protocol !== "http:") {
      return new Response("Invalid protocol", { status: 400 });
    }

    if (!isHostAllowed(srcUrl.hostname)) {
      return new Response(`Host not allowed: ${srcUrl.hostname}`, { status: 403 });
    }

    const reqHeaders = new Headers();
    reqHeaders.set("User-Agent", "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36");
    reqHeaders.set("Accept", "*/*");
    if (srcUrl.hostname.includes("tiktok")) {
      reqHeaders.set("Referer", "https://www.tiktok.com/");
    } else if (srcUrl.hostname.includes("instagram") || srcUrl.hostname.includes("cdninstagram")) {
      reqHeaders.set("Referer", "https://www.instagram.com/");
    } else if (srcUrl.hostname.includes("twitter") || srcUrl.hostname.includes("twimg") || srcUrl.hostname.includes("x.com")) {
      reqHeaders.set("Referer", "https://twitter.com/");
    }
    if (request.headers.has("Range")) {
      reqHeaders.set("Range", request.headers.get("Range"));
    }

    let upstream;
    try {
      upstream = await fetch(srcUrl.toString(), {
        method: request.method === "HEAD" ? "HEAD" : "GET",
        headers: reqHeaders,
        redirect: "follow",
        cf: { cacheTtl: 0, cacheEverything: false },
      });
    } catch (err) {
      return new Response(`Upstream fetch failed: ${err}`, { status: 502 });
    }

    if (!upstream.ok && upstream.status !== 206) {
      return new Response(`Upstream error: ${upstream.status}`, { status: upstream.status });
    }

    const resHeaders = new Headers();
    resHeaders.set("Content-Type", route.contentType);
    resHeaders.set("Content-Disposition", `inline; filename="${route.filename}"`);
    resHeaders.set("Accept-Ranges", "bytes");
    resHeaders.set("Access-Control-Allow-Origin", "*");
    if (upstream.headers.has("Content-Length")) {
      resHeaders.set("Content-Length", upstream.headers.get("Content-Length"));
    }
    if (upstream.headers.has("Content-Range")) {
      resHeaders.set("Content-Range", upstream.headers.get("Content-Range"));
    }

    return new Response(request.method === "HEAD" ? null : upstream.body, {
      status: upstream.status,
      headers: resHeaders,
    });
  },
};
