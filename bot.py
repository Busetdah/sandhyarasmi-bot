"""
Telegram media-relay bot — ZERO-DOWNLOAD with intelligent Buffer Fallback, automatic Thumbnail & Duration extraction, auto dimension probe, album, carousel, GIF animation, Reddit inline images, rich Expandable Blockquote captions with 'by user via platform', Cleaned metadata (no Facebook views/reactions stats or Reddit upvote/comment counts), Timeout Anti-Duplicate protection, Full Instagram Carousel & Album extraction via Embed JSON double-decode, Interactive Inline Menu, Private User Cookie Storage, Smart sessionid/raw text cookie parsing, Group-Only media processing, In-Place Message Editing (editMessageMedia / editMessageText), 10-second Anti-Spam Rate Limiter per user, and Silent Ignore for casual chats/URLs in DM.
"""

import asyncio
import hashlib
import html
import http.cookiejar
import io
import ipaddress
import json
import logging
import math
import os
import re
import secrets
import shutil
import signal
import socket
import sqlite3
import subprocess
import sys
import tempfile
import threading
import time
import uuid
from datetime import datetime
from functools import lru_cache
from typing import NamedTuple
from urllib.parse import parse_qs, quote, unquote, urljoin, urlparse, urlsplit
from urllib.request import getproxies

import requests
from requests.adapters import HTTPAdapter
from urllib3.util.retry import Retry
from bs4 import BeautifulSoup
try:
    import lxml  # noqa: F401
    BS4_PARSER = "lxml"
except ImportError:
    BS4_PARSER = "html.parser"

try:
    import yt_dlp
except ImportError:
    yt_dlp = None
from telegram import (
    BotCommand,
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    InputFile,
    InputMediaAnimation,
    InputMediaAudio,
    InputMediaPhoto,
    InputMediaVideo,
    Update,
)
try:
    from telegram import LinkPreviewOptions
    NO_LINK_PREVIEW = LinkPreviewOptions(is_disabled=True)
except ImportError:
    NO_LINK_PREVIEW = None


def get_no_preview_kwargs() -> dict:
    if NO_LINK_PREVIEW is not None:
        return {"link_preview_options": NO_LINK_PREVIEW}
    return {"disable_web_page_preview": True}

from telegram.constants import ChatAction, ChatType, ParseMode
from telegram.error import BadRequest, Forbidden, RetryAfter, TimedOut
from telegram.ext import (
    Application,
    ApplicationHandlerStop,
    CallbackQueryHandler,
    ChatMemberHandler,
    CommandHandler,
    ContextTypes,
    MessageHandler,
    TypeHandler,
    filters,
)

try:
    from dotenv import load_dotenv
    load_dotenv()
except ImportError:
    pass

# ---------------------------------------------------------------------------
# Config
# ---------------------------------------------------------------------------

BOT_TOKEN = os.environ.get("TELEGRAM_BOT_TOKEN", "")
WORKER_BASE_URL = os.environ.get("WORKER_BASE_URL", "https://tg-relay.sandhyarasmi.workers.dev").rstrip("/")
WORKER_TOKEN = os.environ.get("WORKER_TOKEN", "")
CACHE_DB_PATH = os.environ.get("CACHE_DB_PATH", "/data/cache.db")
COOKIES_FILE_PATH = os.environ.get("COOKIES_FILE_PATH", "/data/cookies.txt")
# A private channel where the worker drops big videos for a moment, so their file can be reused in a folded post.
STORAGE_CHAT_ID = int(os.environ.get("STORAGE_CHAT_ID") or 0)
MAX_RELAY_BYTES = int(os.environ.get("MAX_RELAY_BYTES", 20 * 1024 * 1024))
CACHE_RETENTION_DAYS = int(os.environ.get("CACHE_RETENTION_DAYS", "60"))
LINK_TIMEOUT = float(os.environ.get("LINK_TIMEOUT", 180))
EXTRACT_TIMEOUT = int(os.environ.get("EXTRACT_TIMEOUT", 30))
COURTESY_DELAY = float(os.environ.get("COURTESY_DELAY", 0.0))
RATE_LIMIT_SECONDS = float(os.environ.get("RATE_LIMIT_SECONDS", 2.0))
AI_CHECK_INTERVAL_SECONDS = int(os.environ.get("AI_CHECK_INTERVAL_SECONDS", 1800))
AI_NEW_MODEL_MAX_AGE_DAYS = int(os.environ.get("AI_NEW_MODEL_MAX_AGE_DAYS", 7))
LOG_FORMAT = "%(asctime)s %(levelname)s %(name)s: %(message)s"
logging.basicConfig(level=os.environ.get("LOG_LEVEL", "INFO"), format=LOG_FORMAT)
log = logging.getLogger("tg-relay-bot")


class RedactingFormatter(logging.Formatter):
    """Replace every known token with *** in the final log text, tracebacks included."""

    _raw = (BOT_TOKEN, WORKER_TOKEN, os.environ.get("TELEGRAM_API_BASE_URL", "").split("/bot")[-1].strip("/"))
    _secrets = sorted({v for r in _raw if len(r) >= 6 and "://" not in r for v in (r, quote(r), quote(r, safe=""))}, key=len, reverse=True)

    def format(self, record: logging.LogRecord) -> str:
        text = super().format(record)
        for secret in self._secrets:
            text = text.replace(secret, "***")
        return text


for _handler in logging.getLogger().handlers:
    _handler.setFormatter(RedactingFormatter(LOG_FORMAT))
# httpx logs the full request URL (token included) on every poll.
logging.getLogger("httpx").setLevel(logging.WARNING)

# Elevate polling timeout and retry logs from Updater to WARNING so network stalls are visible
class UpdaterRetryLogFilter(logging.Filter):
    def filter(self, record: logging.LogRecord) -> bool:
        msg = record.getMessage()
        if "Failed run number" in msg or "Timed out" in msg:
            record.levelno = logging.WARNING
            record.levelname = "WARNING"
            return True
        return record.levelno >= logging.INFO

_updater_logger = logging.getLogger("telegram.ext.Updater")
_updater_logger.setLevel(logging.DEBUG)
_updater_logger.addFilter(UpdaterRetryLogFilter())

URL_REGEX = re.compile(r"https?://[^\s<>\"]+")

# Exact hosts (and their subdomains) per platform. Never test these with "in url":
# "https://evil.example/?facebook.com" contains facebook.com but is not Facebook.
SITE_HOSTS = {
    "tiktok": ("tiktok.com", "vxtiktok.com"),
    "reddit": ("reddit.com", "redd.it", "vxreddit.com"),
    "threads": ("threads.net", "threads.com"),
    "instagram": ("instagram.com", "ddinstagram.com", "kkinstagram.com"),
    "twitter": ("twitter.com", "x.com", "fxtwitter.com", "vxtwitter.com", "fixupx.com", "fixvx.com"),
    "pinterest": ("pinterest.com", "pin.it"),
    "facebook": ("facebook.com", "fb.watch"),
    "youtube": ("youtube.com", "youtu.be"),
}


@lru_cache(maxsize=2048)
def site_of(url: str) -> str | None:
    """Return the platform a URL really belongs to, judged by its hostname only."""
    try:
        parsed = urlparse(url)
        host = (parsed.hostname or "").lower().rstrip(".")
    except ValueError:
        return None
    if parsed.scheme not in ("http", "https") or "\\" in url or "@" in parsed.netloc:
        return None
    for site, hosts in SITE_HOSTS.items():
        if any(host == h or host.endswith("." + h) for h in hosts):
            return site
    return None


# ---------------------------------------------------------------------------
# Network guard: links from chat must never reach the LAN, Docker or localhost.
# It filters the DNS answer Python already needs to connect, so it adds no request
# and also covers redirects and media URLs (requests + in-process yt-dlp).
# ---------------------------------------------------------------------------
NET_ALLOW_CIDRS = [ipaddress.ip_network(c) for c in os.environ.get("NET_ALLOW_CIDRS", "").replace(",", " ").split()]
_TRUSTED_HOSTS = {
    urlparse(u).hostname
    for u in (WORKER_BASE_URL, os.environ.get("TELEGRAM_API_BASE_URL", ""), *(v for k, v in getproxies().items() if k in ("http", "https", "all")))
    if u and "://" in u
}
_real_getaddrinfo = socket.getaddrinfo


@lru_cache(maxsize=4096)
def _is_public_ip(addr: str) -> bool:
    ip = ipaddress.ip_address(addr.split("%")[0])
    ip = getattr(ip, "ipv4_mapped", None) or ip
    return ip.is_global or any(ip in net for net in NET_ALLOW_CIDRS)


def _guarded_getaddrinfo(host, *args, **kwargs):
    infos = _real_getaddrinfo(host, *args, **kwargs)
    name = host.decode() if isinstance(host, bytes) else host
    if name is None or name in _TRUSTED_HOSTS:
        return infos
    public = [i for i in infos if i[0] not in (socket.AF_INET, socket.AF_INET6) or _is_public_ip(i[4][0])]
    if infos and not public:
        raise socket.gaierror(socket.EAI_FAIL, f"alamat internal diblokir: {name}")
    return public


socket.getaddrinfo = _guarded_getaddrinfo

MAX_CONCURRENT_EXTRACTS = int(os.environ.get("MAX_CONCURRENT_EXTRACTS", 5))
PROCESS_LOCK = asyncio.Semaphore(MAX_CONCURRENT_EXTRACTS)
BACKGROUND_TASKS: set[asyncio.Task] = set()
TIKWM_DOWN_UNTIL: float = 0.0
TIKWM_CONSECUTIVE_FAILS: int = 0
USER_LAST_SEEN: dict[int, float] = {}

# High-performance HTTP Session with Keep-Alive connection pooling
HTTP_SESSION = requests.Session()
_http_adapter = HTTPAdapter(
    pool_connections=25,
    pool_maxsize=25,
    max_retries=Retry(total=2, backoff_factor=0.2, status_forcelist=[500, 502, 503, 504]),
)
HTTP_SESSION.mount("http://", _http_adapter)
HTTP_SESSION.mount("https://", _http_adapter)

_CURL_LOCAL = threading.local()


def get_curl_session():
    """Return a thread-local curl_cffi Chrome session to reuse TLS connections across requests."""
    sess = getattr(_CURL_LOCAL, "session", None)
    if sess is None:
        from curl_cffi import requests as creq
        sess = creq.Session(impersonate="chrome")
        _CURL_LOCAL.session = sess
    return sess


def get_fast_temp_dir() -> str:
    """Detect and return ultra-fast RAM disk (/dev/shm) if available to eliminate laptop HDD bottlenecks."""
    env_dir = os.environ.get("TEMP_DIR")
    if env_dir:
        os.makedirs(env_dir, exist_ok=True)
        return env_dir
    if os.path.exists("/dev/shm") and os.access("/dev/shm", os.W_OK):
        shm_dir = "/dev/shm/sandhyarasmi_temp"
        os.makedirs(shm_dir, exist_ok=True)
        return shm_dir
    default_dir = os.path.join(tempfile.gettempdir(), "sandhyarasmi_temp")
    os.makedirs(default_dir, exist_ok=True)
    return default_dir


def get_aria2c_cmd_args() -> list[str]:
    """Return aria2c multi-connection download flags if aria2c is installed on system."""
    if shutil.which("aria2c"):
        return [
            "--downloader", "aria2c",
            "--downloader-args", "aria2c:-s 16 -x 16 -k 1M -j 16 --min-split-size=1M",
        ]
    return []


# ---------------------------------------------------------------------------
# Helpers: Media Probing (Width, Height, Duration, Thumbnail)
# ---------------------------------------------------------------------------

def extract_video_meta_and_thumb_file(file_path: str) -> tuple[int | None, int | None, int | None, bytes | None]:
    """Inspect video file on disk with ffprobe/ffmpeg to extract accurate width, height, duration, and thumbnail poster."""
    w, h, dur, thumb_bytes = None, None, None, None
    thumb_name = file_path + "_thumb.jpg"
    try:
        # 1. ffprobe width, height, duration
        cmd = [
            "ffprobe", "-v", "error",
            "-select_streams", "v:0",
            "-show_entries", "stream=width,height,duration",
            "-of", "json",
            file_path,
        ]
        res = subprocess.run(cmd, capture_output=True, text=True, timeout=10)
        if res.returncode == 0:
            data = json.loads(res.stdout)
            streams = data.get("streams", [])
            if streams:
                w = streams[0].get("width")
                h = streams[0].get("height")
                d_val = float(streams[0].get("duration") or 0)
                dur = int(d_val) if d_val else None

        # 2. ffmpeg thumbnail generator at 1.0s
        cmd_thumb = [
            "ffmpeg", "-y", "-ss", "00:00:01",
            "-i", file_path,
            "-vframes", "1",
            "-q:v", "2",
            thumb_name,
        ]
        subprocess.run(cmd_thumb, capture_output=True, timeout=10)
        if os.path.exists(thumb_name) and os.path.getsize(thumb_name) > 0:
            with open(thumb_name, "rb") as tf:
                thumb_bytes = tf.read()
    except Exception as e:
        log.warning("extract_video_meta_and_thumb_file error: %s", e)
    finally:
        if os.path.exists(thumb_name):
            try:
                os.remove(thumb_name)
            except OSError:
                pass

    return w, h, dur, thumb_bytes


def extract_video_meta_and_thumb(video_bytes: bytes) -> tuple[int | None, int | None, int | None, bytes | None]:
    """Inspect video bytes with ffprobe/ffmpeg to extract accurate width, height, duration, and thumbnail poster."""
    temp_name = None
    try:
        with tempfile.NamedTemporaryFile(dir=get_fast_temp_dir(), suffix=".mp4", delete=False) as tf:
            tf.write(video_bytes)
            temp_name = tf.name
        return extract_video_meta_and_thumb_file(temp_name)
    finally:
        if temp_name and os.path.exists(temp_name):
            try:
                os.remove(temp_name)
            except OSError:
                pass


# ---------------------------------------------------------------------------
# Smart Cookie Parser (Supports Full Netscape, cookie strings, or raw sessionid)
# ---------------------------------------------------------------------------

def parse_cookie_input(raw: str) -> str | None:
    """Parse raw text, header strings, or sessionid into a standard Netscape cookie format."""
    text = raw.strip()
    if not text:
        return None

    # Case 1: Full Netscape HTTP Cookie File format
    if "# Netscape HTTP Cookie File" in text or (text.startswith(".") and "\t" in text):
        return text

    cookies_dict = {}

    # Case 2: Key=Value pairs (e.g. sessionid=...; ds_user_id=... or multiline)
    for part in re.split(r"[;\n]", text):
        part = part.strip()
        if "=" in part:
            k, v = part.split("=", 1)
            k = k.strip()
            v = v.strip().strip('"').strip("'")
            if k and v:
                cookies_dict[k] = v

    # Case 3: Raw sessionid format (e.g. 37543624797%3AmTraJsc... or 37543624797:mTraJsc...)
    if "sessionid" not in cookies_dict and "c_user" not in cookies_dict:
        m = re.search(r"(\d+(?:%3A|:)[a-zA-Z0-9_%:-]{20,})", text)
        if m:
            cookies_dict["sessionid"] = m.group(1)
        elif len(text) > 30 and not " " in text and not text.startswith("http"):
            cookies_dict["sessionid"] = text

    has_ig = bool(cookies_dict.get("sessionid"))
    has_fb = bool(cookies_dict.get("c_user") or cookies_dict.get("xs"))
    if not has_ig and not has_fb:
        return None

    now = int(time.time())
    expires = str(now + 86400 * 365)
    lines = [
        "# Netscape HTTP Cookie File",
        "# https://curl.se/docs/http-cookies.html",
        "",
    ]

    # Auto-extract ds_user_id from sessionid if not provided
    if has_ig and "ds_user_id" not in cookies_dict:
        m_uid = re.match(r"^(\d+)", cookies_dict["sessionid"])
        if m_uid:
            cookies_dict["ds_user_id"] = m_uid.group(1)

    for k, v in cookies_dict.items():
        if k in ("c_user", "xs", "datr", "sb", "fr"):
            lines.append(f".facebook.com\tTRUE\t/\tTRUE\t{expires}\t{k}\t{v}")
        else:
            lines.append(f".instagram.com\tTRUE\t/\tTRUE\t{expires}\t{k}\t{v}")

    return "\n".join(lines)


# ---------------------------------------------------------------------------
# Database & Multi-User Cookie Storage
# ---------------------------------------------------------------------------

def init_db():
    os.makedirs(os.path.dirname(CACHE_DB_PATH) or ".", exist_ok=True)
    conn = sqlite3.connect(CACHE_DB_PATH, check_same_thread=False)
    conn.execute(
        """CREATE TABLE IF NOT EXISTS cache (
            url TEXT PRIMARY KEY,
            kind TEXT NOT NULL,
            file_id TEXT NOT NULL,
            caption TEXT,
            created_at REAL NOT NULL
        )"""
    )
    conn.execute(
        """CREATE TABLE IF NOT EXISTS user_cookies (
            user_id INTEGER PRIMARY KEY,
            username TEXT,
            cookie_text TEXT NOT NULL,
            is_valid INTEGER DEFAULT 1,
            updated_at REAL NOT NULL
        )"""
    )
    conn.execute(
        """CREATE TABLE IF NOT EXISTS allowed_chats (
            chat_id INTEGER PRIMARY KEY,
            chat_title TEXT,
            added_by TEXT,
            added_at REAL NOT NULL
        )"""
    )
    conn.execute(
        """CREATE TABLE IF NOT EXISTS group_messages (
            id INTEGER PRIMARY KEY AUTOINCREMENT,
            chat_id INTEGER NOT NULL,
            chat_title TEXT,
            user_id INTEGER NOT NULL,
            user_name TEXT,
            text TEXT NOT NULL,
            created_at REAL NOT NULL
        )"""
    )
    conn.execute("CREATE INDEX IF NOT EXISTS idx_group_messages_chat ON group_messages(chat_id, created_at)")
    conn.execute(
        """CREATE TABLE IF NOT EXISTS known_ai_models (
            id TEXT PRIMARY KEY,
            provider TEXT NOT NULL,
            name TEXT NOT NULL,
            context_length INTEGER,
            description TEXT,
            created_timestamp INTEGER,
            discovered_at REAL NOT NULL
        )"""
    )
    conn.execute("CREATE INDEX IF NOT EXISTS idx_known_ai_models_provider ON known_ai_models(provider, created_timestamp)")
    conn.execute(
        """CREATE TABLE IF NOT EXISTS quake_areas (
            chat_id INTEGER NOT NULL,
            place TEXT NOT NULL COLLATE NOCASE,
            lat REAL,
            lon REAL,
            PRIMARY KEY (chat_id, place)
        )"""
    )
    if conn.execute("SELECT 1 FROM sqlite_master WHERE type = 'table' AND name = 'quake_places'").fetchone():
        # The first version kept a single town per chat
        conn.execute("INSERT OR IGNORE INTO quake_areas SELECT chat_id, place, lat, lon FROM quake_places")
        conn.execute("DROP TABLE quake_places")
    conn.execute("CREATE TABLE IF NOT EXISTS chat_adders (chat_id INTEGER PRIMARY KEY, user_id INTEGER NOT NULL)")
    conn.execute(
        """CREATE TABLE IF NOT EXISTS quake_alerts (
            chat_id INTEGER NOT NULL,
            quake_time REAL NOT NULL,
            lat REAL NOT NULL,
            lon REAL NOT NULL,
            message_id INTEGER,
            text TEXT NOT NULL,
            PRIMARY KEY (chat_id, quake_time, lat, lon)
        )"""
    )
    conn.execute(
        """CREATE TABLE IF NOT EXISTS short_links (
            url TEXT PRIMARY KEY,
            target TEXT NOT NULL,
            created_at REAL NOT NULL
        )"""
    )
    conn.execute(
        """CREATE TABLE IF NOT EXISTS album_items (
            token TEXT PRIMARY KEY,
            url TEXT NOT NULL,
            items TEXT NOT NULL,
            created_at REAL NOT NULL
        )"""
    )
    try:
        conn.execute("ALTER TABLE cache ADD COLUMN caption TEXT")
    except sqlite3.OperationalError:
        pass
    try:
        conn.execute("ALTER TABLE cache ADD COLUMN hd_side INTEGER")
    except sqlite3.OperationalError:
        pass
    try:
        conn.execute("ALTER TABLE cache ADD COLUMN full_html TEXT")
        # Runs once, with the new column: older rows only kept the cut-off text, so fetch those posts again.
        conn.execute("DELETE FROM cache WHERE kind != 'text' AND caption LIKE '%...</blockquote>%'")
    except sqlite3.OperationalError:
        pass
    try:
        conn.execute("ALTER TABLE user_cookies ADD COLUMN is_enabled INTEGER DEFAULT 1")
    except sqlite3.OperationalError:
        pass
    try:
        # Only for databases from before version 7: at every start it would also throw away good rows.
        if conn.execute("PRAGMA user_version").fetchone()[0] < 7:
            conn.execute("DELETE FROM cache WHERE (kind IN ('photo', 'text') AND (url LIKE 'tiktok:%' OR url LIKE 'facebook:%')) OR url LIKE 'http%' AND (url LIKE '%aoBSCdEOKx4%' OR caption NOT LIKE '%<blockquote>%' OR caption LIKE '%expandable%' OR url LIKE '%DeIwpiiRz9D%' OR caption LIKE '%...' OR url LIKE '%threads.%' OR url LIKE '%/share/%' OR (url LIKE '%tiktok.%' AND kind IN ('photo', 'text')) OR (kind = 'text' AND (url LIKE '%/vt.%' OR url LIKE '%/vm.%' OR url LIKE '%tiktok.com%')) OR (kind IN ('text', 'photo') AND (url LIKE '%facebook.com%' OR url LIKE '%fb.watch%')) OR (kind = 'video' AND (url LIKE '%youtu%')) OR (kind = 'photo' AND url LIKE '%instagram.com%' AND url LIKE '%img_index%'))")
    except Exception as e:
        log.warning("Failed to purge stale threads/tiktok/caption cache: %s", e)
    try:
        if conn.execute("PRAGMA user_version").fetchone()[0] < 1:
            # Runs once: albums used to be cut to 10 items and Threads albums lost their photos, so fetch those again.
            conn.execute("DELETE FROM cache WHERE (kind = 'album' AND json_array_length(file_id) = 10) OR url LIKE 'threads:%' OR url LIKE '%threads.%'")
            conn.execute("PRAGMA user_version = 1")
        if conn.execute("PRAGMA user_version").fetchone()[0] < 2:
            # Runs once: Instagram videos cached before the HD button existed do not know whether a sharper version exists.
            conn.execute("DELETE FROM cache WHERE kind = 'video' AND (url LIKE 'instagram:%' OR url LIKE '%instagram.com/%')")
            conn.execute("PRAGMA user_version = 2")
        if conn.execute("PRAGMA user_version").fetchone()[0] < 7:
            # Runs once: albums cached before the carousel have no carousel text, or hold photos with an added frame.
            conn.execute("DELETE FROM cache WHERE kind = 'album'")
            conn.execute("PRAGMA user_version = 7")
    except sqlite3.Error as e:
        log.warning("Could not drop outdated cache rows: %s", e)
    try:
        cutoff = time.time() - (CACHE_RETENTION_DAYS * 86400)
        c = conn.execute("DELETE FROM cache WHERE created_at < ?", (cutoff,))
        if c.rowcount > 0:
            log.info("Purged %d cache entries older than %d days (2 months) on startup", c.rowcount, CACHE_RETENTION_DAYS)
    except Exception as e:
        log.warning("Failed to purge old cache on startup: %s", e)
    conn.execute("DELETE FROM cache WHERE file_id = 'pending'")
    conn.commit()
    try:
        conn.execute("VACUUM")
    except Exception as e:
        log.debug("DB VACUUM note on startup: %s", e)
    return conn


DB = init_db()
DB_LOCK = threading.Lock()

def _ids_from_env(name: str) -> set[int]:
    return {int(x) for x in re.findall(r"\d+", os.environ.get(name, ""))}


OWNER_USERNAMES = {"thisistag"}
OWNER_USER_IDS: set[int] = set()
# Numeric IDs cannot change hands the way usernames can. Once set, OWNER_USERNAMES is ignored.
OWNER_IDS_ENV = _ids_from_env("OWNER_USER_IDS")


def is_owner(user) -> bool:
    if not user:
        return False
    if OWNER_IDS_ENV:
        return user.id in OWNER_IDS_ENV
    if user.username and user.username.lstrip("@").lower() in OWNER_USERNAMES:
        OWNER_USER_IDS.add(user.id)
        return True
    if user.id in OWNER_USER_IDS:
        return True
    return False


def is_chat_allowed(chat_id: int, chat_type: str) -> bool:
    if chat_type == ChatType.PRIVATE:
        return True
    row = DB.execute("SELECT chat_id FROM allowed_chats WHERE chat_id = ?", (chat_id,)).fetchone()
    return row is not None


def add_allowed_chat(chat_id: int, chat_title: str, added_by: str):
    DB.execute(
        "INSERT OR REPLACE INTO allowed_chats (chat_id, chat_title, added_by, added_at) VALUES (?, ?, ?, ?)",
        (chat_id, chat_title, added_by, time.time()),
    )
    DB.commit()


def remove_allowed_chat(chat_id: int):
    DB.execute("DELETE FROM allowed_chats WHERE chat_id = ?", (chat_id,))
    DB.commit()


def get_all_allowed_chats():
    return DB.execute("SELECT chat_id, chat_title, added_by, added_at FROM allowed_chats ORDER BY added_at DESC").fetchall()


def rebuild_active_cookies_pool():
    """Rebuild the active /data/cookies.txt file from valid and enabled user cookies."""
    rows = DB.execute("SELECT cookie_text, user_id, username FROM user_cookies WHERE is_valid = 1 AND (is_enabled IS NULL OR is_enabled = 1) ORDER BY updated_at DESC").fetchall()
    # Only the owner feeds the shared cookie; rows from anyone else are kept but never used.
    # Do not call is_owner() here: it remembers IDs as owner, and a stored name may just be a first name.
    rows = [r for r in rows if (r[1] in OWNER_IDS_ENV if OWNER_IDS_ENV else (r[2] or "").lower() in OWNER_USERNAMES)]
    if not rows:
        if os.path.exists(COOKIES_FILE_PATH):
            try:
                os.remove(COOKIES_FILE_PATH)
            except OSError:
                pass
        log.info("Cookie pool is paused or empty. Running in Zero-Cookies mode.")
        return

    latest_cookie_text = rows[0][0]
    with open(COOKIES_FILE_PATH, "w", encoding="utf-8") as f:
        f.write(latest_cookie_text.strip() + "\n")
    log.info("Active cookie file refreshed successfully (Hybrid Mode Active).")


rebuild_active_cookies_pool()


# Pages that redirect to a login form unless the session is really signed in.
LOGIN_PROBES = {
    "instagram.com": ("sessionid", "https://www.instagram.com/accounts/edit/"),
    "facebook.com": ("xs", "https://www.facebook.com/settings"),
}


def cookies_are_logged_in(netscape_text: str) -> bool:
    """True when at least one of the Instagram/Facebook sessions in the file is accepted by the site."""
    from curl_cffi import requests as creq
    found: dict[str, dict[str, str]] = {d: {} for d in LOGIN_PROBES}
    for line in netscape_text.splitlines():
        cols = line.removeprefix("#HttpOnly_").rstrip("\r").split("\t")
        if len(cols) == 7 and not cols[0].startswith("#"):
            domain = ".".join(cols[0].lstrip(".").split(".")[-2:])
            if domain in found:
                found[domain][cols[5]] = cols[6]
    for domain, (key, probe_url) in LOGIN_PROBES.items():
        if not found[domain].get(key):
            continue
        try:
            with creq.Session(impersonate="chrome") as sess:
                for name, value in found[domain].items():
                    sess.cookies.set(name, value, domain=f".{domain}", path="/", secure=True)
                resp = sess.get(probe_url, allow_redirects=False, timeout=15)
            target = (resp.headers.get("Location") or "").lower()
            if resp.status_code in (200, 301, 302) and not any(k in target for k in ("login", "challenge", "checkpoint", "suspended")):
                return True
            log.warning("Cookie login check for %s rejected (HTTP %s)", domain, resp.status_code)
        except Exception as e:
            log.warning("Cookie login check for %s failed: %s", domain, e)
    return False


def test_and_save_user_cookies(user_id: int, username: str, raw_text: str) -> bool:
    """Save cookies only when the site confirms they are logged in, so a bad paste never replaces a working session."""
    parsed_netscape = parse_cookie_input(raw_text)
    if not parsed_netscape or not cookies_are_logged_in(parsed_netscape):
        return False
    DB.execute(
        "INSERT OR REPLACE INTO user_cookies (user_id, username, cookie_text, is_valid, is_enabled, updated_at) VALUES (?, ?, ?, 1, 1, ?)",
        (user_id, username, parsed_netscape.strip(), time.time()),
    )
    DB.commit()
    rebuild_active_cookies_pool()
    return True


def toggle_user_cookies(user_id: int) -> bool | None:
    """Toggle cookies between Active (1) and Paused (0). Returns new state (True=Active, False=Paused, None=Not Found)."""
    row = DB.execute("SELECT is_enabled FROM user_cookies WHERE user_id = ?", (user_id,)).fetchone()
    if not row:
        return None
    curr = row[0]
    new_val = 0 if (curr == 1 or curr is None) else 1
    DB.execute("UPDATE user_cookies SET is_enabled = ? WHERE user_id = ?", (new_val, user_id))
    DB.commit()
    rebuild_active_cookies_pool()
    return new_val == 1


def delete_user_cookies(user_id: int) -> bool:
    """Delete a user's own cookies from the storage."""
    cur = DB.execute("DELETE FROM user_cookies WHERE user_id = ?", (user_id,))
    DB.commit()
    rebuild_active_cookies_pool()
    return cur.rowcount > 0


def get_user_cookie_status(user_id: int) -> dict:
    """Get the cookie status for the caller."""
    row = DB.execute("SELECT updated_at, is_enabled FROM user_cookies WHERE user_id = ?", (user_id,)).fetchone()
    has_own = row is not None
    updated_str = time.strftime("%d %B %Y, %H:%M WIB", time.localtime(row[0])) if row else None
    is_enabled = bool(row[1] == 1 or row[1] is None) if row else False
    return {
        "has_own": has_own,
        "updated_at": updated_str,
        "is_enabled": is_enabled,
    }


def has_active_cookies() -> bool:
    return os.path.exists(COOKIES_FILE_PATH) and os.path.getsize(COOKIES_FILE_PATH) > 20


def get_loaded_cookiejar() -> http.cookiejar.MozillaCookieJar | None:
    """Load MozillaCookieJar from active cookies file if present."""
    if has_active_cookies():
        try:
            cj = http.cookiejar.MozillaCookieJar(COOKIES_FILE_PATH)
            cj.load(ignore_discard=True, ignore_expires=True)
            return cj
        except Exception as e:
            log.warning("Could not load MozillaCookieJar: %s", e)
    return None


# ---------------------------------------------------------------------------
# Cache (sqlite) — url -> telegram file_id / album json + caption
# ---------------------------------------------------------------------------

POST_ID_PATTERNS = {
    "tiktok": r"/(?:video|photo)/(\d+)",
    "instagram": r"(?<!/share)/(?:p|reels?|tv)/(?!audio/)([A-Za-z0-9_-]+)",
    "twitter": r"/status/(\d+)",
    "threads": r"/(?:post|t)/([A-Za-z0-9_-]+)",
    "reddit": r"/comments/([a-z0-9]+)(?:/[^/?#]*)?/?(?:[?#]|$)",
    "pinterest": r"/pin/(\d+)",
    "facebook": r"/reel/(\d+)|/videos/(?:[^/?#]+/)?(\d+)|/watch/?\?(?:[^#]*&)?v=(\d+)",
    "youtube": r"youtu\.be/([\w-]{11})|/(?:shorts|live)/([\w-]{11})|/watch\?(?:[^#]*&)?v=([\w-]{11})",
}
# Links that say nothing about the post behind them. Every share of the same post creates a new one.
SHORT_LINK_RE = re.compile(
    r"//(?:v[tm]\.tiktok\.com/|(?:www\.|m\.)?tiktok\.com/t/|(?:www\.)?threads\.(?:com|net)/share/|(?:www\.)?instagram\.com/share/"
    r"|(?:\w+\.)?reddit\.com/(?:r|u|user)/[^/]+/s/|redd\.it/|pin\.it/|(?:\w+\.)?facebook\.com/share/|fb\.watch/)", re.I)
# short link -> full link, also kept in the database
SHORT_LINKS: dict[str, str] = {
    url: target for url, target in DB.execute("SELECT url, target FROM short_links ORDER BY created_at DESC LIMIT 5000")
}


def _short_link_id(url: str) -> str:
    return url.split("?")[0].split("#")[0].rstrip("/")


def _post_id(url: str) -> str | None:
    site = site_of(url)
    m = re.search(POST_ID_PATTERNS[site], url) if site else None
    return f"{site}:{next(g for g in m.groups() if g)}" if m else None


def resolve_short_link(url: str) -> str | None:
    """The full link behind a short or share link, or None. Remembered once it leads to a known kind of post."""
    if not SHORT_LINK_RE.search(url):
        return None
    known = SHORT_LINKS.get(_short_link_id(url))
    if known:
        return known
    target = url
    try:
        for _ in range(4):
            with HTTP_SESSION.get(
                target, allow_redirects=False, stream=True, timeout=5,
                headers={"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64)"},
            ) as r:
                location = r.headers.get("Location")
            if not location:
                break
            target = urljoin(target, location)
            if _post_id(target):
                if site_of(target) != "facebook":  # the rest is tracking; Facebook can keep the video id there
                    target = target.split("?")[0]
                SHORT_LINKS[_short_link_id(url)] = target
                log.info("Resolved short link %s -> %s", url, target)
                return target
    except requests.RequestException as e:
        log.debug("Short link redirect error for %s: %s", url, e)
    return target if target != url else None


def save_short_link(url: str):
    target = SHORT_LINKS.get(_short_link_id(url))
    if target:
        DB.execute(
            "INSERT OR REPLACE INTO short_links (url, target, created_at) VALUES (?, ?, ?)", (_short_link_id(url), target, time.time()))
        DB.commit()


def resolve_tiktok_short(url: str) -> str | None:
    """Return the full URL behind a vt/vm/t TikTok link."""
    return resolve_short_link(url) if "tiktok.com" in url.lower() else None


def cache_key(url: str) -> str:
    """Same post, same key: ignores ?igsh=, ?si=, m./www. and short links. Unknown URL shapes stay as they are."""
    if SHORT_LINK_RE.search(url):
        short = _short_link_id(url)
        return _post_id(SHORT_LINKS.get(short, "")) or short
    return _post_id(url) or url


def rekey_cache() -> int:
    """File rows saved under a raw link under their post instead, so every link to that post finds them."""
    changed = 0
    for url, kind, created_at in DB.execute("SELECT url, kind, created_at FROM cache WHERE url LIKE 'http%'").fetchall():
        key = cache_key(url)
        if key == url:
            continue
        newer = DB.execute("SELECT 1 FROM cache WHERE url = ? AND created_at >= ?", (key, created_at)).fetchone()
        if newer:
            DB.execute("DELETE FROM cache WHERE url = ?", (url,))
        else:
            DB.execute("UPDATE OR REPLACE cache SET url = ? WHERE url = ?", (key, url))
            if kind == "album":
                old, new = (hashlib.sha256(k.encode()).hexdigest()[:16] for k in (url, key))
                DB.execute("INSERT OR IGNORE INTO album_items SELECT ?, url, items, created_at FROM album_items WHERE token = ?", (new, old))
        changed += 1
    DB.commit()
    return changed


async def upgrade_cache_keys():
    """Runs once: look up where the short links saved so far lead, then file everything by post."""
    if DB.execute("PRAGMA user_version").fetchone()[0] >= 8:
        return
    links = [u for u, in DB.execute("SELECT url FROM cache WHERE url LIKE 'http%'") if SHORT_LINK_RE.search(u)]
    for i in range(0, len(links), 3):
        await asyncio.gather(*(asyncio.to_thread(resolve_short_link, u) for u in links[i:i + 3]))
        for u in links[i:i + 3]:
            save_short_link(u)
        await asyncio.sleep(0.3)
    changed = rekey_cache()
    DB.execute("PRAGMA user_version = 8")
    DB.commit()
    log.info("Cache is now filed by post: %d short links looked up, %d rows moved", len(links), changed)


def cache_get(url: str):
    # The second value finds rows written before cache_key() existed.
    row = DB.execute(
        "SELECT kind, file_id, caption, full_html, hd_side FROM cache WHERE url IN (?, ?) ORDER BY created_at DESC LIMIT 1", (cache_key(url), url)
    ).fetchone()
    if not row:
        return None
    kind, file_id, caption, full_html, hd_side = row
    if kind == "album":
        try:
            items = json.loads(file_id)
            return {"kind": "album", "items": items, "caption": caption, "full_html": full_html}
        except Exception:
            return None
    return {"kind": kind, "file_id": file_id, "caption": caption, "full_html": full_html, "hd_side": hd_side}


def cache_set(url: str, kind: str, file_id: str, caption: str | None = None, full_html: str | None = None, hd_side: int | None = None):
    DB.execute(
        "INSERT OR REPLACE INTO cache (url, kind, file_id, caption, full_html, hd_side, created_at) VALUES (?, ?, ?, ?, ?, ?, ?)",
        (cache_key(url), kind, file_id, caption, full_html, hd_side, time.time()),
    )
    DB.commit()


def cache_delete(url: str):
    DB.execute("DELETE FROM cache WHERE url IN (?, ?)", (cache_key(url), url))
    DB.commit()


def cache_set_album(url: str, items: list, caption: str | None = None, full_html: str | None = None):
    file_id_json = json.dumps(items)
    DB.execute(
        "INSERT OR REPLACE INTO cache (url, kind, file_id, caption, full_html, created_at) VALUES (?, ?, ?, ?, ?, ?)",
        (cache_key(url), "album", file_id_json, caption, full_html, time.time()),
    )
    DB.commit()


def album_token(url: str) -> str:
    return hashlib.sha256(cache_key(url).encode()).hexdigest()[:16]


def remember_album(url: str, items: list[dict]) -> str:
    """Keep the source links of an album, so its picker buttons keep working after a restart."""
    token = album_token(url)
    DB.execute(
        "INSERT OR REPLACE INTO album_items (token, url, items, created_at) VALUES (?, ?, ?, ?)",
        (token, url, json.dumps([{k: it.get(k) for k in ("url", "kind", "file_id")} for it in items]), time.time()),
    )
    DB.commit()
    return token


def recall_album(token: str) -> tuple[str, list[dict]] | None:
    row = DB.execute("SELECT url, items FROM album_items WHERE token = ?", (token,)).fetchone()
    if not row:
        return None
    url, items = row[0], json.loads(row[1])
    if not all(it.get("file_id") for it in items):  # saved before previews needed the file_ids
        sent = (cache_get(url) or {}).get("items") or []
        if len(sent) == len(items):
            items = [{**it, "file_id": x["file_id"]} for it, x in zip(items, sent)]
    return url, items


def purge_old_cache(days: int = CACHE_RETENTION_DAYS) -> int:
    """Purge cache entries older than specified days (default: 60 days / 2 months) and vacuum SQLite."""
    cutoff = time.time() - (days * 86400)
    try:
        conn = sqlite3.connect(CACHE_DB_PATH, check_same_thread=False)
        with conn:
            if days == 0:
                cursor = conn.execute("DELETE FROM cache")
            else:
                cursor = conn.execute("DELETE FROM cache WHERE created_at < ?", (cutoff,))
            deleted_count = cursor.rowcount
            conn.execute("DELETE FROM quake_alerts WHERE quake_time < ?", (time.time() - 7 * 86400,))
            for table in ("album_items", "short_links"):
                conn.execute(f"DELETE FROM {table} WHERE created_at < ?", (time.time() - CACHE_RETENTION_DAYS * 86400,))
        conn.close()
        if deleted_count > 0:
            log.info("Purged %d cache entries older than %d days (%d months)", deleted_count, days, max(1, days // 30))
            try:
                conn_vac = sqlite3.connect(CACHE_DB_PATH, check_same_thread=False)
                conn_vac.execute("VACUUM")
                conn_vac.close()
            except Exception as ve:
                log.debug("DB VACUUM note: %s", ve)
        return deleted_count
    except Exception as e:
        log.warning("Failed to purge old cache entries: %s", e)
        return 0


def clean_orphan_temp_files() -> int:
    """Clean up orphan temp media files older than 1 hour in fast temp directories."""
    dirs_to_check = []
    if os.path.exists("/dev/shm/sandhyarasmi_temp"):
        dirs_to_check.append("/dev/shm/sandhyarasmi_temp")
    default_dir = os.path.join(tempfile.gettempdir(), "sandhyarasmi_temp")
    if os.path.exists(default_dir):
        dirs_to_check.append(default_dir)

    now = time.time()
    cleaned = 0
    for d in dirs_to_check:
        try:
            for entry in os.scandir(d):
                if entry.is_file() and (now - entry.stat().st_mtime) > 3600:
                    try:
                        os.remove(entry.path)
                        cleaned += 1
                    except Exception:
                        pass
        except Exception as e:
            log.debug("Orphan temp cleanup note: %s", e)
    if cleaned > 0:
        log.info("Cleaned %d orphan temporary files from temp directories", cleaned)
    return cleaned


# ---------------------------------------------------------------------------
# Helpers: Caption formatting & Platform Detection
# ---------------------------------------------------------------------------

ALBUM_LIMIT = 30  # Instagram and Threads allow 20 items; Facebook posts can hold more
RICH_TEXT_LIMIT = 30000  # Telegram allows 32768 characters in a rich message


def looks_supported(url: str) -> bool:
    return site_of(url) is not None


def detect_platform_name(url: str) -> str:
    return site_of(url) or "source"


def clean_uploader_text(uploader: str) -> str:
    if not uploader:
        return ""
    uploader = html.unescape(uploader)
    # Strip Reddit upvotes / comments e.g. " - ⬆️ 264 | 💬 117"
    uploader = re.sub(r"\s*[-•|]\s*[^a-zA-Z0-9_/@\s\u4e00-\u9fff].*$", "", uploader)
    uploader = re.sub(r"[\u2b06\U0001f53c\u2b07\U0001f53d\U0001f4ac\U0001f5e8\U0001f44d\U0001f44e]\s*[\d,.]+", "", uploader)
    uploader = re.sub(r"^(?:by|from)\s+", "", uploader, flags=re.IGNORECASE)
    if uploader.startswith("@"):
        uploader = uploader[1:]
    return uploader.strip().strip("-").strip("•").strip()


def clean_metadata_fields(info: dict, url: str) -> tuple[str, str]:
    title = (info.get("title") or "").strip()
    desc = (info.get("description") or "").strip()
    uploader = (info.get("uploader") or info.get("channel") or info.get("creator") or "").strip()

    title = html.unescape(title)
    desc = html.unescape(desc)
    uploader = html.unescape(uploader)

    # 1. Handle Facebook pipe format: "19M views · 318K reactions | Title | Author"
    for text in [title, desc, uploader]:
        if text and " | " in text and any(k in text.lower() for k in ["views", "reactions"]):
            parts = [p.strip() for p in text.split(" | ") if p.strip()]
            if len(parts) >= 3:
                title = parts[1]
                desc = parts[1]
                uploader = parts[-1]
            elif len(parts) == 2:
                if any(k in parts[0].lower() for k in ["views", "reactions"]):
                    title = parts[1]
                    desc = parts[1]
                else:
                    uploader = parts[-1]
            break

    # 1b. Handle Facebook author - title pattern: "Author - Description" or "Author | Description"
    if site_of(url) == "facebook":
        if is_fb_generic_or_error(title):
            title = ""
        if is_fb_generic_or_error(desc):
            desc = ""
        if title:
            if uploader and title.startswith(f"{uploader} - "):
                title = title[len(uploader) + 3:].strip()
            elif uploader and title.startswith(f"{uploader} | "):
                title = title[len(uploader) + 3:].strip()
            elif not uploader:
                if desc and desc in title:
                    prefix = title.replace(desc, "").strip().strip("-|•").strip()
                    if prefix and len(prefix) < 80 and "\n" not in prefix:
                        uploader = prefix
                        title = desc
                elif " - " in title:
                    parts = title.split(" - ", 1)
                    if len(parts[0]) < 80 and "\n" not in parts[0]:
                        uploader = parts[0].strip()
                        title = parts[1].strip()
                elif " | " in title:
                    parts = title.split(" | ", 1)
                    if len(parts[0]) < 80 and "\n" not in parts[0]:
                        uploader = parts[0].strip()
                        title = parts[1].strip()
        if is_fb_generic_or_error(title):
            title = ""

    # 2. Strip generic stats / views from uploader
    if uploader and any(k in uploader.lower() for k in ["views", "reactions", "likes", "subscribers", "followers"]):
        if " | " in uploader:
            uploader = uploader.split(" | ")[-1]
        else:
            uploader = ""

    # 3. Clean Reddit and general symbols from uploader
    uploader = clean_uploader_text(uploader)

    # 3b. Strip synthetic yt-dlp placeholder titles (when source post has empty caption)
    if title and re.fullmatch(r"(?:TikTok|Instagram|Facebook|Threads|Twitter|X)\s+(?:video|photo|post)\s*#\d+", title, flags=re.IGNORECASE):
        title = ""
    if title and not desc and re.fullmatch(r"Video by [A-Za-z0-9_.]+", title, flags=re.IGNORECASE):
        title = ""

    # 4. Clean caption description
    main_text = desc if desc and len(desc) > len(title) else (title or desc)
    main_text = re.sub(r"^\d+[\w.,]*\s+views?\s*[·•|\-]\s*\d+[\w.,]*\s+reactions?\s*[·•|\-]\s*", "", main_text, flags=re.IGNORECASE)
    main_text = re.sub(r"^\d[\d,.]*\s+likes?,\s+\d[\d,.]*\s+comments?\s+-\s+[^:]+:\s*", "", main_text, flags=re.IGNORECASE)
    main_text = re.sub(r"https?://(?:preview|i)\.redd\.it/[^\s\"'<>]+", "", main_text)
    main_text = main_text.strip().strip('"').strip("'").strip()

    return main_text, uploader


def utf16_len(text: str) -> int:
    return len(text.encode("utf-16-le")) // 2


def media_caption_budget(clean_uploader: str, platform: str) -> int:
    """How much post text fits in a media caption (1024 UTF-16 units) next to the 'by X via Y' footer."""
    footer_plain = f"by {clean_uploader} via {platform}" if clean_uploader else f"via {platform}"
    return max(100, 1020 - utf16_len(footer_plain) - 2)  # -2 for \n\n


# What stays open above "Baca selengkapnya": the first paragraph, two sentences, or this much text, whichever ends first.
OPEN_SENTENCES = 2
OPEN_WORDS = 30
OPEN_CHARS = 200  # also covers languages written without spaces
PARAGRAPH_BREAK_RE = re.compile(r"\n[\s.\-–—_•·\u2800\u200b]*\n\s*")  # an empty line, or one with only dots or dashes
SENTENCE_END_RE = re.compile(r"[.!?…]+[\"'”’)\]]*(?=\s)|[。！？]+[」』）”]*")
TRAILING_EMOJI_RE = re.compile(r"(?:[^\S\n]*[^\w\s#@]+(?=\s|$))*")
ABBREVIATIONS = {"no", "dr", "drs", "ir", "jl", "rp", "st", "mr", "mrs", "ms", "vs", "vol", "ft", "feat", "dll", "dsb", "hlm", "tgl"}


def split_caption(text: str) -> tuple[str, str]:
    """(open part, part behind the dropdown). The second is empty when the text is short enough to show whole."""
    text = text.strip()
    end, dots = len(text), ""
    head = text[:1000]  # the open part ends well before this; searching more would let odd texts stall the bot
    for m in PARAGRAPH_BREAK_RE.finditer(head):
        if re.search(r"\w", text[:m.start()]):  # a first line with only emoji is not worth showing alone
            end = m.start()
            break

    sentences = last = 0
    for m in SENTENCE_END_RE.finditer(head, 0, end):
        if not re.search(r"\w", head[last:m.start()]):  # loose dots used as spacing
            continue
        before = re.search(r"(?:^|(?<=\W))\w+$", text[max(0, m.start() - 20):m.start()])
        word = before.group().lower() if before else ""
        numbering = word.isdigit() and text[:m.start() - len(word)].rstrip(" ")[-1:] in ("", "\n")
        if m.group() == "." and (word in ABBREVIATIONS or numbering):
            continue
        last = m.end()
        sentences += 1
        if sentences == OPEN_SENTENCES:
            end = TRAILING_EMOJI_RE.match(head, m.end(), end).end()
            break

    words = [m.end() for m in re.finditer(r"\S+", text[:end])]
    limit = max((e for e in words[:OPEN_WORDS] if e <= OPEN_CHARS), default=None)
    if limit is None and words:
        limit = words[0] if text.startswith("http") else min(words[0], OPEN_CHARS)
    if limit and end - limit >= 40:  # do not hide just a few words
        end, dots = limit, "…"

    first, rest = text[:end].rstrip(), re.sub(r"^[\s.\-–—_•·\u2800\u200b]*\n\s*", "", text[end:]).strip()
    if not re.search(r"\w", rest):
        return text, ""
    return re.sub(r"(?:\s+[.•·_\-]+){2,}$", "", first) + dots, rest


def caption_body(first: str, rest: str, footer: str) -> str:
    def to_html(part: str) -> str:
        return html.escape(part.strip()).replace("\n", "<br>")

    out = f"<blockquote>{to_html(first)}</blockquote>" if first.strip() else ""
    if rest.strip():
        out += f"<details><summary>Baca selengkapnya</summary><p>{to_html(rest)}</p></details>"
    return f"{out}<footer>{footer}</footer>"


def format_full_caption(info: dict, url: str, always: bool = False) -> str | None:
    """Rich-message body for media posts: a short opening, the rest in a dropdown.
    None when the normal caption already shows everything and there is nothing to fold, unless always is set
    (carousels need a rich body too): short text is then shown open, without a dropdown."""
    text, clean_uploader = clean_metadata_fields(info, url)
    platform = detect_platform_name(url)
    fits = utf16_len(text) <= media_caption_budget(clean_uploader, platform)
    if len(text) > RICH_TEXT_LIMIT:
        text = text[:RICH_TEXT_LIMIT].rstrip() + "..."
    first, rest = split_caption(text)
    if fits and not rest and not always:
        return None
    by = f"by {html.escape(clean_uploader)} " if clean_uploader else ""
    return caption_body(first, rest, f'{by}via <a href="{html.escape(url)}">{platform}</a>')


def fold_saved_caption(cached: dict) -> str | None:
    """Rich body for a cached post, folding the ones saved before long texts got a dropdown."""
    full_html = cached.get("full_html")
    if cached["kind"] in ("text", "audio") or "<details>" in (full_html or ""):
        return full_html
    m = re.fullmatch(r"<blockquote>(.*?)</blockquote>\s*(?:<footer>)?(.*?)(?:</footer>)?", full_html or cached.get("caption") or "", re.S)
    if not m:
        return full_html
    first, rest = split_caption(html.unescape(m.group(1).replace("<br>", "\n")))
    return caption_body(first, rest, m.group(2)) if rest else full_html


def format_caption(info: dict, url: str) -> str:
    main_text, clean_uploader = clean_metadata_fields(info, url)

    is_text_only = (info.get("_kind") == "text")

    # Determine raw caption text before HTML escaping
    has_custom_title = (
        is_text_only
        and info.get("title")
        and info.get("description")
        and info["title"].lower() not in info["description"].lower()
    )

    if has_custom_title:
        title_str = (info.get("title") or "").strip()
        desc_str = (info.get("description") or "").strip()
        raw_text = f"{title_str}\n\n{desc_str}" if title_str and desc_str else (desc_str or title_str)
    else:
        raw_text = main_text

    platform = detect_platform_name(url)
    escaped_url = html.escape(url)

    # Calculate exact Telegram character budget based on UTF-16 code units:
    # Telegram Hard Limits:
    # - Media captions (photo, video, animation, media group): 1024 UTF-16 code units (parsed plain text).
    # - Text messages (sendMessage, editMessageText): 4096 UTF-16 code units.
    if is_text_only:
        footer_plain = f"— @{clean_uploader}" if clean_uploader else ""
        footer_len = len(footer_plain.encode("utf-16-le")) // 2 + (2 if footer_plain else 0)
        max_budget = max(100, 4000 - footer_len)
    else:
        max_budget = media_caption_budget(clean_uploader, platform)

    # Safely truncate raw text at word boundary BEFORE HTML escaping ONLY if it truly exceeds Telegram's limit
    text_utf16_len = len(raw_text.encode("utf-16-le")) // 2
    if text_utf16_len > max_budget:
        target_len = max(0, max_budget - 3)
        truncated = raw_text
        while len(truncated.encode("utf-16-le")) // 2 > target_len and truncated:
            truncated = truncated[:-1]
        if " " in truncated:
            truncated = truncated.rsplit(" ", 1)[0]
        raw_text = truncated.rstrip() + "..."

    # Escape HTML entities after truncation
    if has_custom_title:
        if raw_text.endswith("..."):
            escaped_text = html.escape(raw_text)
        else:
            escaped_text = f"<b>{html.escape(info['title'])}</b>\n\n{html.escape(info['description'])}"
    else:
        escaped_text = html.escape(raw_text)

    # For text-only posts (no media attached), output clean text with aesthetic blockquote and author attribution.
    # Strictly DO NOT include any hyperlinks or URLs to prevent Telegram from generating a rich link preview header with avatar.
    if is_text_only:
        out = f"<blockquote>{escaped_text}</blockquote>" if escaped_text else ""
        if clean_uploader:
            author_line = f"— @{html.escape(clean_uploader)}"
            out = f"{out}\n\n{author_line}" if out else author_line
        return out

    footer_parts = []
    if clean_uploader:
        footer_parts.append(f"by {html.escape(clean_uploader)}")
    footer_parts.append(f'via <a href="{escaped_url}">{platform}</a>')
    footer = " ".join(footer_parts)

    if escaped_text:
        return f"<blockquote>{escaped_text}</blockquote>\n\n{footer}"
    else:
        return footer


# ---------------------------------------------------------------------------
# Step 1: Platform Extractors (TikTok, Reddit, Instagram, Threads, yt-dlp)
# ---------------------------------------------------------------------------

def extract_tiktok(url: str) -> dict | None:
    """Extract TikTok video or photo slides using TikWM API + yt-dlp fallback."""
    # Resolve short links (vt.tiktok.com, vm.tiktok.com, tiktok.com/t/) to avoid redirect timeouts on TikWM
    resolved_url = resolve_tiktok_short(url)
    urls_to_try = [re.sub(r"\?.*$", "", resolved_url)] if resolved_url else []

    if url not in urls_to_try:
        urls_to_try.append(url)

    endpoints = ["https://tikwm.com/api/"]

    def _parse_tikwm_data(data: dict, ep: str) -> dict | None:
        title = data.get("title") or ""
        author = data.get("author", {}).get("unique_id") or data.get("author", {}).get("nickname") or ""
        uploader = f"@{author}" if author else ""
        duration = data.get("duration")

        images = data.get("images")
        if images and isinstance(images, list) and len(images) > 0:
            log.info("TikTok photo slide detected with %d images", len(images))
            m_info = data.get("music_info") if isinstance(data.get("music_info"), dict) else {}
            tt_audio_url = data.get("music") or m_info.get("play") or ""
            return {
                "_kind": "album",
                "items": [{"url": img, "kind": "photo"} for img in images],
                "title": title,
                "description": title,
                "uploader": uploader,
                "canonical_url": resolved_url or url,
                "audio_url": tt_audio_url,
                "audio_title": m_info.get("title") or "",
                "audio_artist": m_info.get("author") or "",
                "audio_start_ms": 0,
                "audio_duration_ms": (m_info.get("duration") or 0) * 1000 if m_info.get("duration") else 0,
            }

        hd_play = data.get("hdplay")
        hd_size = data.get("hd_size")
        sd_play = data.get("play")
        sd_size = data.get("size")
        wm_play = data.get("wmplay")
        wm_size = data.get("wm_size")

        formats = []
        if sd_play:
            formats.append({
                "url": sd_play,
                "format_id": "sd",
                "filesize": sd_size,
                "ext": "mp4",
                "width": data.get("width"),
                "height": data.get("height"),
                "has_both": True,
                "vcodec": "h264",
                "acodec": "aac",
            })
        if hd_play:
            formats.append({
                "url": hd_play,
                "format_id": "hd",
                "filesize": hd_size,
                "ext": "mp4",
                "width": 1080 if (data.get("width") and data["width"] <= (data.get("height") or 0)) else 1920,
                "height": 1920 if (data.get("width") and data["width"] <= (data.get("height") or 0)) else 1080,
                "has_both": True,
                "vcodec": "h264",
                "acodec": "aac",
            })

        best_url = None
        best_size = None
        if hd_play and hd_size and hd_size <= 50 * 1024 * 1024:
            best_url = hd_play
            best_size = hd_size
            log.info("TikTok HD video selected via TikWM (%s, size: %s bytes)", ep, hd_size)
        elif hd_play and not hd_size:
            best_url = hd_play
            best_size = None
            log.info("TikTok HD video selected without explicit size via TikWM (%s)", ep)
        elif sd_play:
            best_url = sd_play
            best_size = sd_size
        else:
            best_url = wm_play
            best_size = wm_size

        if best_url:
            log.info("TikTok video extracted via TikWM (%s, size: %s bytes)", ep, best_size)
            w = data.get("width")
            h = data.get("height")
            if best_url == hd_play:
                if w and h:
                    if w <= h:
                        w, h = 1080, 1920
                    else:
                        w, h = 1920, 1080
                else:
                    w, h = 1080, 1920
            return {
                "formats": formats,
                "url": best_url,
                "thumbnail": data.get("cover"),
                "ext": "mp4",
                "filesize": best_size,
                "width": w,
                "height": h,
                "duration": duration,
                "title": title,
                "description": title,
                "uploader": uploader,
                "canonical_url": resolved_url or url,
                "_kind": "video",
            }
        return None

    global TIKWM_DOWN_UNTIL, TIKWM_CONSECUTIVE_FAILS
    now = time.time()
    tikwm_down = now < TIKWM_DOWN_UNTIL
    break_tikwm = False
    if tikwm_down:
        log.info("TikWM in cooldown (%.1fs remaining), bypassing directly to yt-dlp.", TIKWM_DOWN_UNTIL - now)
    else:
        for cand_u in urls_to_try:
            if tikwm_down or break_tikwm:
                break
            for ep in endpoints:
                got_explicit_tikwm_err = False
                # 1. Try POST with hd=1 first (TikWM responds in ~3.0-3.7s from Radxa)
                try:
                    log.info("Querying TikTok via TikWM (%s) for %s", ep, cand_u)
                    resp = HTTP_SESSION.post(ep, data={"url": cand_u, "hd": "1"}, timeout=6.0)
                    if resp.status_code == 200:
                        res_json = resp.json()
                        if res_json.get("code") == 0:
                            res = _parse_tikwm_data(res_json.get("data", {}), ep)
                            if res:
                                TIKWM_DOWN_UNTIL = 0.0
                                TIKWM_CONSECUTIVE_FAILS = 0
                                return res
                        else:
                            got_explicit_tikwm_err = True
                            log.warning("TikWM (%s) returned code %s (msg: %s) for %s", ep, res_json.get("code"), res_json.get("msg"), cand_u)
                    elif resp.status_code == 429:
                        log.warning("TikWM (%s) HTTP 429 Too Many Requests, entering 90s cooldown...", ep)
                        tikwm_down = True
                        TIKWM_DOWN_UNTIL = time.time() + 90
                        break
                    elif resp.status_code in (403, 503):
                        log.warning("TikWM (%s) HTTP %s (Cloudflare/blocked), entering 90s cooldown...", ep, resp.status_code)
                        tikwm_down = True
                        TIKWM_DOWN_UNTIL = time.time() + 90
                        break
                except (requests.exceptions.Timeout, requests.exceptions.ConnectionError) as e_net:
                    TIKWM_CONSECUTIVE_FAILS += 1
                    break_tikwm = True
                    if TIKWM_CONSECUTIVE_FAILS >= 2:
                        tikwm_down = True
                        TIKWM_DOWN_UNTIL = time.time() + 60
                        log.warning("TikWM (%s) network timeout/error x%d (%s), entering 60s cooldown...", ep, TIKWM_CONSECUTIVE_FAILS, e_net)
                    else:
                        log.warning("TikWM (%s) network timeout/error (%s), falling back to yt-dlp for this link...", ep, e_net)
                    break
                except Exception as e:
                    log.debug("TikWM POST (%s) error for %s: %s", ep, cand_u, e)

                # 2. Try GET fallback only if POST did not return an explicit TikWM JSON error code
                if not tikwm_down and not break_tikwm and not got_explicit_tikwm_err:
                    try:
                        resp = HTTP_SESSION.get(f"{ep}?url={quote(cand_u)}&hd=1", timeout=5.0)
                        if resp.status_code == 200:
                            res_json = resp.json()
                            if res_json.get("code") == 0:
                                res = _parse_tikwm_data(res_json.get("data", {}), ep)
                                if res:
                                    TIKWM_DOWN_UNTIL = 0.0
                                    TIKWM_CONSECUTIVE_FAILS = 0
                                    return res
                        elif resp.status_code in (403, 429, 503):
                            tikwm_down = True
                            TIKWM_DOWN_UNTIL = time.time() + 90
                            break
                    except (requests.exceptions.Timeout, requests.exceptions.ConnectionError) as e_net:
                        TIKWM_CONSECUTIVE_FAILS += 1
                        break_tikwm = True
                        if TIKWM_CONSECUTIVE_FAILS >= 2:
                            tikwm_down = True
                            TIKWM_DOWN_UNTIL = time.time() + 60
                            log.warning("TikWM GET (%s) network timeout/error x%d (%s), entering 60s cooldown...", ep, TIKWM_CONSECUTIVE_FAILS, e_net)
                        break
                    except Exception as e_get:
                        log.debug("TikWM GET (%s) fallback error for %s: %s", ep, cand_u, e_get)

    # Fallback: yt-dlp
    target_dl_url = resolved_url or url
    try:
        log.info("Trying yt-dlp extraction fallback for TikTok: %s", target_dl_url)
        info = ytdlp_extract_cookies_last(target_dl_url)
        if info:
            return info
    except Exception as e:
        log.warning("TikTok yt-dlp fallback failed for %s: %s", target_dl_url, e)

    return None


def extract_reddit(url: str) -> dict | None:
    """Extract Reddit video, GIF, image, gallery, or text-only discussion."""
    try:
        vx_url = re.sub(r"https?://(?:www\.|old\.|m\.)?reddit\.com", "https://vxreddit.com", url)
        log.info("Querying Reddit via vxreddit: %s", vx_url)
        resp = HTTP_SESSION.get(vx_url, headers={"User-Agent": "TelegramBot (like TwitterBot)"}, timeout=EXTRACT_TIMEOUT)
        if resp.status_code == 200:
            soup = BeautifulSoup(resp.text, BS4_PARSER)

            def meta(prop):
                tag = soup.find("meta", property=prop) or soup.find("meta", attrs={"name": prop})
                return tag["content"] if tag and tag.get("content") else None

            video_url = meta("og:video:secure_url") or meta("og:video") or meta("twitter:player:stream")
            image_url = meta("og:image:secure_url") or meta("og:image") or meta("twitter:image")
            title = meta("og:title") or meta("twitter:title") or ""
            desc = meta("og:description") or meta("twitter:description") or ""
            uploader = meta("og:site_name") or ""

            if image_url:
                if any(k in image_url for k in ["redditstatic.com", "share.redd.it/preview"]):
                    image_url = None
                elif "preview.redd.it" in image_url:
                    m_id = re.search(r'preview\.redd\.it/([a-zA-Z0-9_-]+\.(?:png|jpg|jpeg|webp|gif))', image_url)
                    if m_id:
                        image_url = f"https://i.redd.it/{m_id.group(1)}"

            embedded_imgs = []
            for img_match in re.findall(r'https://(?:preview\.redd\.it|i\.redd\.it)/[^\s"\'<>]+', desc):
                m_id = re.search(r'(?:preview|i)\.redd\.it/([a-zA-Z0-9_-]+\.(?:png|jpg|jpeg|webp|gif))', img_match)
                if m_id:
                    direct_u = f"https://i.redd.it/{m_id.group(1)}"
                else:
                    direct_u = img_match
                if direct_u not in embedded_imgs:
                    embedded_imgs.append(direct_u)

            if video_url:
                log.info("Reddit video found: %s", video_url[:80])
                return {
                    "formats": [],
                    "url": video_url,
                    "thumbnail": image_url,
                    "ext": "mp4",
                    "filesize": None,
                    "title": title,
                    "description": desc,
                    "uploader": uploader,
                    "_kind": "video",
                }

            if embedded_imgs:
                log.info("Found %d embedded image(s) in Reddit post text", len(embedded_imgs))
                if len(embedded_imgs) > 1:
                    return {
                        "_kind": "album",
                        "items": [{"url": u, "kind": "photo"} for u in embedded_imgs],
                        "title": title,
                        "description": desc,
                        "uploader": uploader,
                    }
                else:
                    image_url = embedded_imgs[0]

            if image_url:
                log.info("Reddit media image/gif found: %s", image_url[:80])
                is_gif = image_url.lower().endswith(".gif")
                ext = "gif" if is_gif else ("png" if image_url.lower().endswith(".png") else "jpg")
                return {
                    "formats": [],
                    "url": image_url,
                    "ext": ext,
                    "filesize": None,
                    "title": title,
                    "description": desc,
                    "uploader": uploader,
                    "_kind": "animation" if is_gif else "photo",
                }
            if title or desc:
                log.info("Reddit text-only post found: %s", title[:60])
                return {
                    "_kind": "text",
                    "title": title,
                    "description": desc,
                    "uploader": uploader,
                }
    except Exception as e:
        log.info("extract_reddit failed for %s: %s", url, e)

    return ytdlp_extract(url)


class _YtdlpSilentLogger:
    def __init__(self):
        self.errors: list[str] = []

    def debug(self, msg):
        pass

    def info(self, msg):
        pass

    def warning(self, msg):
        pass

    def error(self, msg):
        self.errors.append(str(msg))


def ytdlp_extract_cookies_last(url: str) -> dict | None:
    """yt-dlp without cookies, and once more with them only when that failed and a login could help."""
    info = ytdlp_extract(url)
    if (info is None or info.get("_kind") == "error") and has_active_cookies() and site_of(url) in ("instagram", "facebook", "tiktok"):
        log.info("yt-dlp needs a login, trying the stored cookies for %s", url)
        with_cookies = ytdlp_extract(url, use_cookies=True)
        if with_cookies:
            with_cookies["_used_cookies"] = True
            return with_cookies
    return info


def ytdlp_extract(url: str, use_cookies: bool = False) -> dict | None:
    site = site_of(url)
    is_ig = site == "instagram"
    is_fb = site == "facebook"
    is_tt = site == "tiktok"
    is_yt = site == "youtube"
    clean_target = url

    if is_yt:
        m_short = re.search(r"youtube\.com/shorts/([A-Za-z0-9_-]+)", clean_target)
        if m_short:
            clean_target = f"https://www.youtube.com/watch?v={m_short.group(1)}"
        else:
            clean_target = re.sub(r"[?&](?:si|list|start_radio|index)=[^&]*", "", clean_target)
            if "?" not in clean_target and "&" in clean_target:
                clean_target = clean_target.replace("&", "?", 1)
            clean_target = clean_target.rstrip("?&")

    use_ck = bool(use_cookies and has_active_cookies() and (is_ig or is_fb or is_tt))
    log.info("Running yt-dlp in-process (cookies=%s, is_yt=%s) for %s", use_ck, is_yt, clean_target)

    def _error_payload_from_msg(err_out: str) -> dict | None:
        if "This post may not be comfortable for some audiences" in err_out or "Log in for access" in err_out:
            return {
                "_kind": "error",
                "error_message": (
                    "⚠️ <b>Konten Dibatasi Usia (18+ / Sensitive Content)</b>\n\n"
                    "Video TikTok ini dikunci oleh TikTok karena mengandung konten sensitif/dibatasi usia dan memerlukan login akun untuk melihatnya.\n\n"
                    f"🔗 Link: {url}"
                ),
            }
        if "Sign in to confirm your age" in err_out:
            return {
                "_kind": "error",
                "error_message": (
                    "⚠️ <b>Konten Dibatasi Usia (Age-restricted)</b>\n\n"
                    "Video YouTube ini dibatasi usia dan memerlukan login akun untuk melihatnya.\n\n"
                    f"🔗 Link: {url}"
                ),
            }
        return None

    data = None
    if yt_dlp is not None:
        ydl_logger = _YtdlpSilentLogger()
        ydl_opts = {
            "quiet": True,
            "no_warnings": True,
            "noplaylist": True,
            "skip_download": True,
            "socket_timeout": min(15, EXTRACT_TIMEOUT),
            "retries": 1,
            "extractor_retries": 1,
            "logger": ydl_logger,
        }
        if is_yt:
            ydl_opts["extractor_args"] = {"youtube": {"player_client": ["default", "ios"]}}
        if use_ck:
            ydl_opts["cookiefile"] = COOKIES_FILE_PATH

        try:
            with yt_dlp.YoutubeDL(ydl_opts) as ydl:
                raw_info = ydl.extract_info(clean_target, download=False)
                data = ydl.sanitize_info(raw_info) if raw_info else None
        except Exception as exc:
            err_parts = ydl_logger.errors + [str(exc)]
            err_out = "\n".join(p for p in err_parts if p).strip()
            log.info("yt-dlp could not extract %s: %s", url, err_out[-300:])
            return _error_payload_from_msg(err_out)

        if not data:
            if ydl_logger.errors:
                err_out = "\n".join(ydl_logger.errors).strip()
                log.info("yt-dlp returned empty metadata for %s: %s", url, err_out[-300:])
                return _error_payload_from_msg(err_out)
            return None
        if data.get("extractor_key") == "Generic" and site_of(data.get("webpage_url") or "") is None:
            log.info("Ignoring media from unsupported site behind %s", url)
            return None
    else:
        cmd = ["yt-dlp", "-j", "--no-playlist", "--no-warnings", "--ies", "default,-generic"]
        if is_yt:
            cmd.extend(["--extractor-args", "youtube:player_client=default,ios"])
        if use_ck:
            cmd.extend(["--cookies", COOKIES_FILE_PATH])
        cmd.append(clean_target)
        try:
            result = subprocess.run(cmd, capture_output=True, text=True, timeout=EXTRACT_TIMEOUT)
        except subprocess.TimeoutExpired:
            log.warning("yt-dlp timed out for %s", url)
            return None
        if result.returncode != 0:
            err_out = result.stderr.strip() if result.stderr else ""
            log.info("yt-dlp could not extract %s: %s", url, err_out[-300:])
            return _error_payload_from_msg(err_out)
        try:
            data = json.loads(result.stdout.strip().splitlines()[-1])
        except (json.JSONDecodeError, IndexError) as e:
            log.warning("Failed to decode yt-dlp json for %s: %s", url, e)
            return None

    if data.get("entries"):
        album_items = []
        for entry in list(data["entries"]):
            if not entry:
                continue
            k = "photo" if entry.get("ext") in ("jpg", "jpeg", "png", "webp") else "video"
            u = entry.get("url")
            if not u and entry.get("formats"):
                u = entry["formats"][-1].get("url")
            if u:
                album_items.append({"url": u, "kind": k})

        if album_items:
            log.info("yt-dlp returned album with %d entries", len(album_items))
            return {
                "_kind": "album",
                "items": album_items,
                "title": data.get("title") or "",
                "description": data.get("description") or "",
                "uploader": data.get("uploader") or data.get("channel") or "",
            }

    return data


def get_best_ig_media_url(node_or_media: dict, is_vid: bool) -> str:
    if is_vid:
        versions = node_or_media.get("video_versions")
        if versions and isinstance(versions, list):
            best = max(versions, key=lambda v: (v.get("width") or 0) * (v.get("height") or 0))
            if best.get("url"):
                return best["url"]
        return node_or_media.get("video_url") or ""
    else:
        resources = node_or_media.get("display_resources")
        if resources and isinstance(resources, list):
            best = max(resources, key=lambda r: (r.get("config_width") or 0) * (r.get("config_height") or 0))
            if best.get("src"):
                return best["src"]
        return node_or_media.get("display_url") or ""


IG_SHORTCODE_RE = re.compile(r"(?<!/share)/(?:p|reels?|tv)/(?!audio/)([A-Za-z0-9_-]+)")


def ig_shortcode_to_media_id(shortcode: str) -> str | None:
    """Convert an Instagram shortcode (e.g. DgRIFRkP37F) to its numeric media_id."""
    if not shortcode:
        return None
    alphabet = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_"
    media_id = 0
    for ch in shortcode:
        idx = alphabet.find(ch)
        if idx == -1:
            return None
        media_id = media_id * 64 + idx
    return str(media_id)


def extract_ig_music_info(media_obj: dict) -> dict:
    """Extract attached background music/audio URL and metadata from an Instagram media dict."""
    if not isinstance(media_obj, dict):
        return {}

    audio_url = ""
    audio_title = ""
    audio_artist = ""
    audio_start_ms = 0
    audio_duration_ms = 30000

    # Check music_metadata / clips_metadata / music_info
    music_meta = media_obj.get("music_metadata") if isinstance(media_obj.get("music_metadata"), dict) else {}
    clips_meta = media_obj.get("clips_metadata") if isinstance(media_obj.get("clips_metadata"), dict) else {}
    music_info = (
        music_meta.get("music_info")
        or clips_meta.get("music_info")
        or media_obj.get("music_info")
    )
    if isinstance(music_info, dict):
        asset = music_info.get("music_asset_info") if isinstance(music_info.get("music_asset_info"), dict) else {}
        cons = music_info.get("music_consumption_info") if isinstance(music_info.get("music_consumption_info"), dict) else {}
        audio_url = (
            asset.get("progressive_download_url")
            or asset.get("fast_start_progressive_download_url")
            or ""
        )
        audio_title = asset.get("title") or ""
        audio_artist = asset.get("display_artist") or ""
        if not audio_artist and isinstance(asset.get("ig_artist"), dict):
            audio_artist = asset["ig_artist"].get("username") or asset["ig_artist"].get("full_name") or ""
        if cons.get("audio_asset_start_time_in_ms") is not None:
            audio_start_ms = int(cons.get("audio_asset_start_time_in_ms") or 0)
        elif isinstance(asset.get("highlight_start_times_in_ms"), list) and asset["highlight_start_times_in_ms"]:
            audio_start_ms = int(asset["highlight_start_times_in_ms"][0] or 0)
        if cons.get("overlap_duration_in_ms"):
            audio_duration_ms = int(cons["overlap_duration_in_ms"])
        elif asset.get("duration_in_ms"):
            audio_duration_ms = min(int(asset["duration_in_ms"]), 60000)

    # Check original_sound_info / seo_original_audio
    orig_sound = (
        clips_meta.get("original_sound_info")
        or music_meta.get("original_sound_info")
        or media_obj.get("original_sound_info")
        or media_obj.get("seo_original_audio")
    )
    if not audio_url and isinstance(orig_sound, dict):
        audio_url = orig_sound.get("progressive_download_url") or orig_sound.get("audio_asset_url") or ""
        if not audio_title:
            audio_title = orig_sound.get("original_audio_title") or "Original Audio"
        if not audio_artist and isinstance(orig_sound.get("ig_artist"), dict):
            audio_artist = orig_sound["ig_artist"].get("username") or ""
        if orig_sound.get("duration_in_ms"):
            audio_duration_ms = min(int(orig_sound["duration_in_ms"]), 60000)

    if not audio_url:
        return {}

    return {
        "audio_url": audio_url,
        "audio_title": audio_title,
        "audio_artist": audio_artist,
        "audio_start_ms": audio_start_ms,
        "audio_duration_ms": audio_duration_ms,
    }


def _pick_best_ig_candidate_url(candidates: list) -> tuple[str, int | None, int | None]:
    """Pick highest-resolution uncropped URL from Instagram image_versions2.candidates."""
    if not candidates or not isinstance(candidates, list):
        return "", None, None
    uncropped = [
        c for c in candidates
        if isinstance(c, dict) and c.get("url") and "stp=c" not in c["url"] and "_p150x150" not in c["url"]
    ]
    pool = uncropped or [c for c in candidates if isinstance(c, dict) and c.get("url")]
    if not pool:
        return "", None, None
    best = max(pool, key=lambda c: ((c.get("width") or 0) * (c.get("height") or 0), 1 if "stp=" not in c["url"] else 0))
    return best["url"], best.get("width"), best.get("height")


def extract_ig_media_info_auth(media_id: str) -> dict | None:
    """Query Instagram /api/v1/media/{media_id}/info/ with authenticated cookies (full-res media + music metadata)."""
    if not media_id or not has_active_cookies():
        return None
    cookies_jar = get_loaded_cookiejar()
    if not cookies_jar:
        return None
    try:
        headers = {
            "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
            "X-IG-App-ID": "936619743392459",
            "X-Requested-With": "XMLHttpRequest",
            "Accept": "*/*",
        }
        for host in ("https://www.instagram.com", "https://i.instagram.com"):
            api_url = f"{host}/api/v1/media/{media_id}/info/"
            resp = HTTP_SESSION.get(api_url, headers=headers, cookies=cookies_jar, timeout=12)
            if resp.status_code != 200:
                continue
            data = resp.json()
            items_raw = data.get("items") or []
            if not items_raw:
                continue
            item = items_raw[0]
            user = item.get("user") or {}
            username = user.get("username") or user.get("full_name") or ""
            uploader = f"@{username}" if username else ""
            cap_obj = item.get("caption")
            caption = cap_obj.get("text", "") if isinstance(cap_obj, dict) else (cap_obj or "")
            music_dict = extract_ig_music_info(item)

            carousel = item.get("carousel_media") or []
            if carousel:
                media_items = []
                for cm in carousel:
                    vvers = cm.get("video_versions")
                    if vvers and isinstance(vvers, list):
                        best_v = max(vvers, key=lambda v: (v.get("width") or 0) * (v.get("height") or 0))
                        if best_v.get("url"):
                            media_items.append({"url": best_v["url"], "kind": "video"})
                            continue
                    img_cands = ((cm.get("image_versions2") or {}).get("candidates")) or []
                    best_u, _, _ = _pick_best_ig_candidate_url(img_cands)
                    if best_u:
                        media_items.append({"url": best_u, "kind": "photo"})
                if media_items:
                    log.info("Instagram authenticated media info parsed %d carousel items (music=%s)", len(media_items), bool(music_dict))
                    res = {
                        "_kind": "album",
                        "items": media_items,
                        "title": caption,
                        "description": caption,
                        "uploader": uploader,
                    }
                    res.update(music_dict)
                    return res

            vvers = item.get("video_versions")
            if vvers and isinstance(vvers, list):
                best_v = max(vvers, key=lambda v: (v.get("width") or 0) * (v.get("height") or 0))
                if best_v.get("url"):
                    img_cands = ((item.get("image_versions2") or {}).get("candidates")) or []
                    thumb_u, _, _ = _pick_best_ig_candidate_url(img_cands)
                    res = {
                        "formats": [],
                        "url": best_v["url"],
                        "thumbnail": thumb_u or None,
                        "ext": "mp4",
                        "filesize": None,
                        "width": best_v.get("width") or item.get("original_width"),
                        "height": best_v.get("height") or item.get("original_height"),
                        "duration": item.get("video_duration"),
                        "title": caption,
                        "description": caption,
                        "uploader": uploader,
                        "_kind": "video",
                    }
                    res.update(music_dict)
                    return res

            img_cands = ((item.get("image_versions2") or {}).get("candidates")) or []
            best_u, bw, bh = _pick_best_ig_candidate_url(img_cands)
            if best_u:
                log.info("Instagram authenticated media info parsed full-res photo (music=%s)", bool(music_dict))
                res = {
                    "formats": [],
                    "url": best_u,
                    "ext": "webp" if ".webp" in best_u.lower() else "jpg",
                    "filesize": None,
                    "width": bw or item.get("original_width"),
                    "height": bh or item.get("original_height"),
                    "title": caption,
                    "description": caption,
                    "uploader": uploader,
                    "_kind": "photo",
                }
                res.update(music_dict)
                return res
    except Exception as e:
        log.debug("extract_ig_media_info_auth failed for %s: %s", media_id, e)
    return None


def extract_ig_polaris_web(clean_url: str, shortcode: str) -> dict | None:
    """Extract full-res Instagram photo/carousel post without cookies via Polaris SSR JSON (curl_cffi)."""
    if not shortcode:
        return None
    try:
        resp = get_curl_session().get(
            f"https://www.instagram.com/p/{shortcode}/",
            timeout=15,
        )
        if resp.status_code != 200 or "xig_polaris_media" not in resp.text:
            return None

        def _find_key(obj, key):
            if isinstance(obj, dict):
                if key in obj:
                    return obj[key]
                for v in obj.values():
                    r = _find_key(v, key)
                    if r is not None:
                        return r
            elif isinstance(obj, list):
                for v in obj:
                    r = _find_key(v, key)
                    if r is not None:
                        return r
            return None

        inner = None
        for sc_text in re.findall(r'<script[^>]*type="application/json"[^>]*>(.*?)</script>', resp.text, re.DOTALL):
            if "xig_polaris_media" not in sc_text:
                continue
            try:
                parsed = json.loads(sc_text)
                xm = _find_key(parsed, "xig_polaris_media")
                if isinstance(xm, dict):
                    cand_inner = xm.get("if_not_gated_logged_out") or xm
                    if isinstance(cand_inner, dict) and (cand_inner.get("image_versions2") or cand_inner.get("carousel_media") or cand_inner.get("video_versions")):
                        inner = cand_inner
                        break
            except Exception:
                continue

        if not inner:
            return None

        user = inner.get("user") or {}
        username = user.get("username") or user.get("full_name") or ""
        uploader = f"@{username}" if username else ""
        cap_obj = inner.get("caption")
        caption = cap_obj.get("text", "") if isinstance(cap_obj, dict) else (cap_obj or "")
        music_dict = extract_ig_music_info(inner)

        carousel = inner.get("carousel_media") or []
        if carousel:
            items = []
            for cm in carousel:
                vvers = cm.get("video_versions")
                if vvers and isinstance(vvers, list):
                    best_v = max(vvers, key=lambda v: (v.get("width") or 0) * (v.get("height") or 0))
                    if best_v.get("url"):
                        items.append({"url": best_v["url"], "kind": "video"})
                        continue
                img_cands = ((cm.get("image_versions2") or {}).get("candidates")) or []
                best_u, _, _ = _pick_best_ig_candidate_url(img_cands)
                if best_u:
                    items.append({"url": best_u, "kind": "photo"})
            if items:
                log.info("Instagram Polaris web parsed %d carousel items for %s", len(items), shortcode)
                res = {
                    "_kind": "album",
                    "items": items,
                    "title": caption,
                    "description": caption,
                    "uploader": uploader,
                }
                res.update(music_dict)
                return res

        vvers = inner.get("video_versions")
        if vvers and isinstance(vvers, list):
            best_v = max(vvers, key=lambda v: (v.get("width") or 0) * (v.get("height") or 0))
            if best_v.get("url"):
                img_cands = ((inner.get("image_versions2") or {}).get("candidates")) or []
                thumb_u, _, _ = _pick_best_ig_candidate_url(img_cands)
                res = {
                    "formats": [],
                    "url": best_v["url"],
                    "thumbnail": thumb_u or None,
                    "ext": "mp4",
                    "filesize": None,
                    "width": best_v.get("width") or inner.get("original_width"),
                    "height": best_v.get("height") or inner.get("original_height"),
                    "title": caption,
                    "description": caption,
                    "uploader": uploader,
                    "_kind": "video",
                    "_shortcode": shortcode,
                    # Often missing; width/height above are then the original's size, not this file's
                    "_sent_side": min(best_v.get("width") or 0, best_v.get("height") or 0),
                    "_dash_side": max(
                        (min(int(w), int(h)) for w, h in re.findall(r'width="(\d+)" height="(\d+)"', inner.get("video_dash_manifest") or "")),
                        default=0,
                    ),
                }
                res.update(music_dict)
                return res

        img_cands = ((inner.get("image_versions2") or {}).get("candidates")) or []
        best_u, bw, bh = _pick_best_ig_candidate_url(img_cands)
        if best_u:
            w = bw or inner.get("original_width")
            h = bh or inner.get("original_height")
            log.info("Instagram Polaris web extracted full-res photo (%sx%s) for %s", w, h, shortcode)
            res = {
                "formats": [],
                "url": best_u,
                "ext": "webp" if ".webp" in best_u.lower() else "jpg",
                "filesize": None,
                "width": w,
                "height": h,
                "title": caption,
                "description": caption,
                "uploader": uploader,
                "_kind": "photo",
            }
            res.update(music_dict)
            return res
    except Exception as e:
        log.debug("extract_ig_polaris_web failed for %s: %s", shortcode, e)
    return None


def extract_ig_embed(clean_url: str) -> dict | None:
    """Extract complete Instagram carousel/post data from Instagram embed HTML."""
    try:
        m_sc = IG_SHORTCODE_RE.search(clean_url)
        if not m_sc:
            return None
        shortcode = m_sc.group(1)
        embed_url = f"https://www.instagram.com/p/{shortcode}/embed/captioned/"
        log.info("Querying Instagram embed page: %s", embed_url)

        headers = {
            "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36",
        }
        resp = HTTP_SESSION.get(embed_url, headers=headers, timeout=12)
        if resp.status_code != 200:
            return None

        html_text = resp.text

        # 1. Look for contextJSON in embed HTML
        m_json = re.search(r'"contextJSON"\s*:\s*"((?:\\.|[^"\\])*)"', html_text)
        if m_json:
            try:
                raw_str = m_json.group(1)
                json_inner = json.loads(f'"{raw_str}"')
                data = json.loads(json_inner)
                gql_data = data.get("gql_data", {}) or data
                media = gql_data.get("shortcode_media", {}) or data.get("shortcode_media", {})
                if media:
                    owner = media.get("owner", {})
                    uploader = owner.get("username") or owner.get("full_name") or ""
                    
                    caption_edges = media.get("edge_media_to_caption", {}).get("edges", [])
                    caption = caption_edges[0].get("node", {}).get("text", "") if caption_edges else ""
                    
                    children = media.get("edge_sidecar_to_children", {}).get("edges", [])
                    if children:
                        items = []
                        for child in children:
                            node = child.get("node", {})
                            is_vid = node.get("is_video", False)
                            u = get_best_ig_media_url(node, is_vid)
                            if u:
                                items.append({"url": u, "kind": "video" if is_vid else "photo"})
                        
                        if items:
                            log.info("Instagram embed double-decode parsed %d carousel items (max quality)", len(items))
                            return {
                                "_kind": "album",
                                "items": items,
                                "title": caption,
                                "description": caption,
                                "uploader": f"@{uploader}" if uploader else "",
                            }
                    else:
                        is_vid = media.get("is_video", False)
                        u = get_best_ig_media_url(media, is_vid)
                        if u:
                            return {
                                "_kind": "video" if is_vid else "photo",
                                "url": u,
                                "ext": "mp4" if is_vid else "jpg",
                                "title": caption,
                                "description": caption,
                                "uploader": f"@{uploader}" if uploader else "",
                            }
            except Exception as e:
                log.info("Failed to parse contextJSON in ig embed: %s", e)

        # 2. Extract multiple display_urls if sidecar JSON wasn't parsed
        display_urls = []
        for u in re.findall(r'"display_url"\s*:\s*"([^"]+)"', html_text):
            clean = u.replace(r'\/', '/').replace(r'\u0026', '&')
            if clean not in display_urls:
                display_urls.append(clean)

        if len(display_urls) > 1:
            log.info("Instagram embed display_url regex found %d carousel items", len(display_urls))
            return {
                "_kind": "album",
                "items": [{"url": u, "kind": "photo"} for u in display_urls],
                "title": "",
                "description": "",
                "uploader": "",
            }

        # 3. DOM fallback (when Instagram sets contextJSON:null on embed page)
        soup_emb = BeautifulSoup(html_text, BS4_PARSER)
        emb_img = soup_emb.find("img", class_="EmbeddedMediaImage")
        if emb_img and emb_img.get("src"):
            img_u = html.unescape(emb_img["src"]).replace("&amp;", "&")
            emb_cap = ""
            cap_div = soup_emb.find("div", class_="Caption")
            if cap_div:
                emb_cap = cap_div.get_text(" ", strip=True)
            emb_user = ""
            user_a = soup_emb.find("a", class_="UsernameText") or soup_emb.find("span", class_="UsernameText")
            if user_a:
                emb_user = f"@{user_a.get_text(strip=True).lstrip('@')}"
            elif emb_img.get("alt"):
                m_alt_u = re.search(r"@([\w.]+)", emb_img["alt"])
                if m_alt_u:
                    emb_user = f"@{m_alt_u.group(1)}"
            log.info("Instagram embed DOM fallback parsed EmbeddedMediaImage for %s", shortcode)
            return {
                "_kind": "photo",
                "url": img_u,
                "ext": "webp" if ".webp" in img_u.lower() else "jpg",
                "filesize": None,
                "title": emb_cap,
                "description": emb_cap,
                "uploader": emb_user,
            }
    except Exception as e:
        log.warning("extract_ig_embed failed for %s: %s", clean_url, e)

    return None


def extract_ig_graphql(shortcode: str, use_cookies: bool = False) -> dict | None:
    """Query Instagram GraphQL endpoint for full shortcode media details (especially carousels)."""
    if not shortcode:
        return None
    try:
        url = "https://www.instagram.com/graphql/query"
        headers = {
            "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36",
            "Content-Type": "application/x-www-form-urlencoded",
            "X-IG-App-ID": "936619743392459",
            "X-Requested-With": "XMLHttpRequest",
            "Accept": "*/*",
        }
        data = {
            "doc_id": "8845758582119845",
            "variables": json.dumps({
                "shortcode": shortcode,
                "fetch_tagged_user_count": None,
                "hoisted_comment_id": None,
                "hoisted_reply_id": None,
            }),
        }
        cookies_jar = get_loaded_cookiejar() if use_cookies else None
        resp = HTTP_SESSION.post(url, headers=headers, data=data, cookies=cookies_jar, timeout=EXTRACT_TIMEOUT if cookies_jar else 8)
        if resp.status_code != 200:
            log.debug("Instagram GraphQL returned %d for shortcode %s", resp.status_code, shortcode)
            return None

        res_json = resp.json()
        data_obj = res_json.get("data", {})
        media = data_obj.get("xdt_shortcode_media") or data_obj.get("shortcode_media")
        if not media:
            return None

        owner = media.get("owner", {})
        uploader = owner.get("username") or owner.get("full_name") or ""
        caption_edges = media.get("edge_media_to_caption", {}).get("edges", [])
        caption = caption_edges[0].get("node", {}).get("text", "") if caption_edges else ""

        music_dict = extract_ig_music_info(media)
        children = media.get("edge_sidecar_to_children", {}).get("edges", [])
        if children:
            items = []
            for child in children:
                node = child.get("node", {})
                is_vid = node.get("is_video", False)
                u = node.get("video_url") if is_vid else node.get("display_url")
                if u:
                    items.append({"url": u, "kind": "video" if is_vid else "photo"})
            if items:
                log.info("Instagram GraphQL parsed %d carousel items for %s", len(items), shortcode)
                res = {
                    "_kind": "album",
                    "items": items,
                    "title": caption,
                    "description": caption,
                    "uploader": f"@{uploader}" if uploader else "",
                }
                res.update(music_dict)
                return res
        else:
            is_vid = media.get("is_video", False)
            u = media.get("video_url") if is_vid else media.get("display_url")
            if u:
                log.info("Instagram GraphQL parsed single %s for %s", "video" if is_vid else "photo", shortcode)
                res = {
                    "_kind": "video" if is_vid else "photo",
                    "url": u,
                    "ext": "mp4" if is_vid else "jpg",
                    "filesize": None,
                    "title": caption,
                    "description": caption,
                    "uploader": f"@{uploader}" if uploader else "",
                }
                res.update(music_dict)
                return res
    except Exception as e:
        log.debug("Instagram GraphQL query exception for %s: %s", shortcode, e)
    return None


def gallerydl_extract(url: str, use_cookies: bool = True) -> dict | None:
    """Extract media items using gallery-dl (superb for Instagram photo/carousel albums)."""
    if not shutil.which("gallery-dl"):
        return None

    is_ig = site_of(url) == "instagram"
    clean_target = re.sub(r"\?.*$", "", url).rstrip("/") + "/" if is_ig else url

    cmd = ["gallery-dl", "-j", "--no-part"]
    if use_cookies and has_active_cookies() and is_ig:
        cmd.extend(["--cookies", COOKIES_FILE_PATH])
    cmd.append(clean_target)

    log.info("Running gallery-dl (cookies=%s) for %s", bool(use_cookies and has_active_cookies() and is_ig), clean_target)
    try:
        result = subprocess.run(cmd, capture_output=True, text=True, timeout=EXTRACT_TIMEOUT)
    except subprocess.TimeoutExpired:
        log.warning("gallery-dl timed out for %s", url)
        return None
    except Exception as e:
        log.warning("gallery-dl run exception for %s: %s", url, e)
        return None

    if result.returncode != 0:
        log.info("gallery-dl could not extract %s: %s", url, (result.stderr or "").strip()[-300:])
        return None

    items = []
    caption = ""
    uploader = ""

    for line in result.stdout.strip().splitlines():
        line = line.strip()
        if not line:
            continue
        try:
            entry = json.loads(line)
            # gallery-dl JSON format: [msg_type, metadata_dict, target_url]
            if isinstance(entry, list) and len(entry) >= 2:
                meta = entry[1] if isinstance(entry[1], dict) else {}
                media_url = entry[2] if len(entry) >= 3 and isinstance(entry[2], str) else meta.get("url")
                if not media_url and meta.get("display_url"):
                    media_url = meta.get("display_url")
                if not media_url and meta.get("video_url"):
                    media_url = meta.get("video_url")

                if media_url:
                    ext = meta.get("extension", "").lower()
                    is_vid = ext in ("mp4", "mkv", "webm", "mov") or bool(meta.get("video_url"))
                    kind = "video" if is_vid else "photo"
                    if not any(it["url"] == media_url for it in items):
                        items.append({"url": media_url, "kind": kind})

                if not caption:
                    caption = meta.get("description") or meta.get("caption") or ""
                if not uploader:
                    uploader = meta.get("username") or (meta.get("user", {}).get("username") if isinstance(meta.get("user"), dict) else meta.get("uploader") or "")
        except Exception:
            continue

    if not items:
        return None

    uploader_str = f"@{uploader.lstrip('@')}" if uploader else ""
    if len(items) > 1:
        log.info("gallery-dl returned album with %d entries for %s", len(items), clean_target)
        return {
            "_kind": "album",
            "items": items,
            "title": caption,
            "description": caption,
            "uploader": uploader_str,
        }
    else:
        first = items[0]
        log.info("gallery-dl returned single %s for %s", first["kind"], clean_target)
        return {
            "formats": [],
            "url": first["url"],
            "ext": "mp4" if first["kind"] == "video" else "jpg",
            "filesize": None,
            "title": caption,
            "description": caption,
            "uploader": uploader_str,
            "_kind": first["kind"],
        }


def _extract_instagram_routes(clean_url: str, use_auth: bool) -> dict | None:
    """One pass over the Instagram routes: the public ones, or (use_auth) the ones that need the stored cookies."""
    is_reel = any(k in clean_url.lower() for k in ("/reel/", "/reels/"))
    m_sc = IG_SHORTCODE_RE.search(clean_url)
    shortcode = m_sc.group(1) if m_sc else None

    def via_ytdlp() -> dict | None:
        log.info("Attempting yt-dlp extraction for Instagram (auth=%s, is_reel=%s) for %s", use_auth, is_reel, clean_url)
        res = ytdlp_extract(clean_url, use_cookies=use_auth)
        if res and (res.get("formats") or res.get("url") or res.get("entries") or res.get("items")):
            log.info("Instagram extracted via yt-dlp")
            return res
        return None

    # Reels: yt-dlp first, it has the full 1080p source
    if is_reel:
        info = via_ytdlp()
        if info:
            return info

    if use_auth:
        media_id = ig_shortcode_to_media_id(shortcode) if shortcode else None
        info = extract_ig_media_info_auth(media_id) if media_id else None
    else:
        # Polaris SSR JSON has the original resolution, the embed page is the lighter second choice
        info = (extract_ig_polaris_web(clean_url, shortcode) if shortcode else None) or extract_ig_embed(clean_url)
    if info:
        return info

    if shortcode:
        info = extract_ig_graphql(shortcode, use_cookies=use_auth)
        if info:
            log.info("Instagram extracted via GraphQL API for %s", shortcode)
            return info

    if use_auth:
        info = gallerydl_extract(clean_url, use_cookies=True)
        if info:
            log.info("Instagram extracted via gallery-dl (authenticated=True)")
            return info

    return None if is_reel else via_ytdlp()


def extract_instagram(url: str) -> dict | None:
    """Extract an Instagram post. Public routes first; the stored cookies are only used when all of those fail,
    so the session is rarely touched and lives longer. oEmbed (thumbnail only, never for reels) comes last."""
    clean_url = re.sub(r"\?.*$", "", url).rstrip("/") + "/"
    log.info("Extracting Instagram (Hybrid Pipeline) for clean URL: %s", clean_url)
    is_reel = any(k in clean_url.lower() for k in ("/reel/", "/reels/"))

    info = _extract_instagram_routes(clean_url, use_auth=False)
    if info:
        return info
    if has_active_cookies():
        log.info("Public Instagram routes failed, trying the stored cookies for %s", clean_url)
        info = _extract_instagram_routes(clean_url, use_auth=True)
        if info:
            info["_used_cookies"] = True
            return info

    # Last resort: try official oEmbed API (Public metadata & photo fallback for posts only, NEVER for reels)
    if not is_reel:
        try:
            api_url = f"https://www.instagram.com/api/v1/oembed/?url={quote(clean_url)}"
            resp = HTTP_SESSION.get(api_url, headers={"User-Agent": "Mozilla/5.0"}, timeout=EXTRACT_TIMEOUT)
            if resp.status_code == 200:
                data = resp.json()
                thumb = data.get("thumbnail_url")
                caption = data.get("title") or ""
                author = data.get("author_name") or ""
                uploader = f"@{author}" if author else ""
                if thumb:
                    log.info("Instagram extracted via Public oEmbed fallback")
                    return {
                        "formats": [],
                        "url": thumb,
                        "thumbnail": thumb,
                        "ext": "jpg",
                        "filesize": None,
                        "width": data.get("thumbnail_width"),
                        "height": data.get("thumbnail_height"),
                        "title": caption,
                        "description": caption,
                        "uploader": uploader,
                        "_kind": "photo",
                    }
        except Exception as e:
            log.info("extract_instagram oembed failed for %s: %s", clean_url, e)

    return None



def is_avatar_url(u: str) -> bool:
    """Detect if a media URL points to an avatar / profile picture or UI template."""
    if not u:
        return True
    u_lower = u.lower()
    if any(k in u_lower for k in [
        "/rsrc.php", "static.", "profile_pic", "avatar",
        "-19/", "t51.82787-19", "t51.2885-19", "t39.92108-6",
        "profile_picture", "profilepic", "/identity/",
        "profile_images", "abs.twimg.com", "default_profile", "twimg.com/sticky"
    ]):
        return True
    m = re.search(r"[sp](\d+)x(\d+)", u_lower)
    if m:
        w, h = int(m.group(1)), int(m.group(2))
        if w <= 160 and h <= 160:
            return True
    return False


def is_threads_generic_card(url: str, width: str = "", height: str = "") -> bool:
    """Identify Threads auto-generated share preview card (1200x628 / t39.* fbcdn) to avoid treating it as attached photo."""
    if not url:
        return False
    u_lower = url.lower()
    if any(k in u_lower for k in ["t39.92108-6", "t39.30808-6", "barcelona_share", "share_sheet", "og_image_template"]):
        return True
    if "fbcdn.net" in u_lower and "/t39." in u_lower:
        return True
    if str(width) == "1200" and str(height) == "628":
        return True
    return False


def unwrap_meta_redirect_url(href: str) -> str:
    """Extract the real destination URL from Meta/Facebook/Threads link-shim redirects (e.g. l.facebook.com/l.php?u=...)."""
    if not href:
        return href
    try:
        parsed = urlparse(href)
        host = (parsed.netloc or "").lower()
        if host in ("l.facebook.com", "lm.facebook.com", "l.threads.net", "l.threads.com", "l.instagram.com"):
            qs = parse_qs(parsed.query)
            if "u" in qs and qs["u"]:
                return unquote(qs["u"][0])
    except Exception:
        pass
    return href


def extract_text_preserving_links(container) -> str:
    """Extract container text while replacing Meta-truncated anchor text (e.g. 'drive.google.com/drive…') with the full unwrapped URL."""
    if not container:
        return ""
    for a in container.find_all("a"):
        href = (a.get("href") or "").strip()
        vis = a.get_text().strip()
        if not href:
            continue
        real_url = unwrap_meta_redirect_url(href)
        is_internal = any(p in real_url.lower() for p in [
            "threads.net/@", "threads.com/@", "threads.net/search", "threads.com/search",
            "instagram.com/@", "/tag/",
        ])
        if (real_url != href) or (
            vis.endswith(("…", "..."))
            and real_url.startswith(("http://", "https://"))
            and not is_internal
        ):
            a.string = real_url
    return container.get_text("\n").strip()


def extract_threads_embed(shortcode: str) -> dict | None:
    """Extract complete Threads carousel/video/post data from Threads public embed HTML."""
    try:
        embed_url = f"https://www.threads.net/t/{shortcode}/embed/"
        log.info("Querying Threads embed page: %s", embed_url)

        headers = {
            "User-Agent": "facebookexternalhit/1.1 (+http://www.facebook.com/externalhit_uatext.php)",
            "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
            "Accept-Language": "id-ID,id;q=0.9,en-US;q=0.8,en;q=0.7",
        }
        resp = HTTP_SESSION.get(embed_url, headers=headers, timeout=15)
        if resp.status_code != 200:
            log.warning("Threads embed returned status %d for %s", resp.status_code, shortcode)
            return None

        embed_html = resp.text
        soup_embed = BeautifulSoup(embed_html, BS4_PARSER)

        # 1. Author
        uploader = ""
        m_user = re.search(r'href="https?://(?:www\.)?threads\.(?:net|com)/(?:&#064;|@)([\w.]+)', embed_html)
        if m_user:
            uploader = f"@{m_user.group(1)}"
        else:
            m_user2 = re.search(r'<div class="AuthorIdentity">.*?<a[^>]*class="HeaderLink"[^>]*><span>([^<]+)</span>', embed_html, re.DOTALL)
            if m_user2:
                uploader = f"@{m_user2.group(1).strip()}"

        # 2. Caption (preserve full untruncated external URLs behind Meta link-shim redirects)
        caption = ""
        body_span = soup_embed.find("span", class_="BodyTextContainer")
        if body_span:
            caption = extract_text_preserving_links(body_span)
        if not caption:
            text_container = soup_embed.find("span", class_="TextContentContainer")
            if text_container:
                caption = extract_text_preserving_links(text_container)
        if not caption:
            m_cap = re.search(r'<span class="BodyTextContainer"><span>(.*?)</span></span>', embed_html, re.DOTALL)
            if m_cap:
                raw_cap = re.sub(r'<[^>]+>', ' ', m_cap.group(1))
                caption = html.unescape(raw_cap).strip()

        # 3. Media Items
        media_items = []
        seen_urls = set()

        # Videos and images together, in the order they appear in the post
        for tag in soup_embed.find_all(["video", "img"]):
            src = tag.get("src")
            if not src and tag.name == "video":
                src_tag = tag.find("source")
                src = src_tag.get("src") if src_tag else None
            if not src:
                continue
            clean_src = html.unescape(src).replace("&amp;", "&")
            low_src = clean_src.lower()
            if clean_src in seen_urls:
                continue

            if tag.name == "video":
                if any(k in low_src for k in ["/rsrc.php", "static.", "dash_audio", "audio_aac", "_audio"]):
                    continue
                seen_urls.add(clean_src)
                media_items.append({"url": clean_src, "kind": "video"})
                continue

            parent_classes = " ".join(" ".join(p.get("class") or []) for p in tag.parents if p.name not in ("body", "html", "[document]"))
            own_text = " ".join(tag.get("class") or []) + " " + (tag.get("alt") or "")
            if any(k in own_text.lower() for k in ["avatar", "profile"]) or "author" in " ".join(tag.get("class") or []).lower():
                continue
            if any(k in parent_classes.lower() for k in ["avatar", "profile", "author", "linkattachment", "communitytag", "topictag"]):
                continue
            # Skip Facebook/Instagram static bundles, favicons, webp UI icons
            if is_avatar_url(clean_src) or any(k in low_src for k in ["/rsrc.php", "static.", "favicon", ".webp"]):
                continue
            # Real attachments can share the t39.* path of the generated preview cards; the media container tells them apart
            if "MediaContainer" not in parent_classes and is_threads_generic_card(clean_src):
                continue
            seen_urls.add(clean_src)
            media_items.append({"url": clean_src, "kind": "photo"})

        # Video in scripts if directly provided for this post
        if not media_items:
            for m in re.finditer(r'"video_versions":\s*(\[[^\]]+\])', embed_html):
                try:
                    v_list = json.loads(m.group(1))
                    if v_list and isinstance(v_list, list) and v_list[0].get("url"):
                        u_cand = v_list[0]["url"]
                        if not any(k in u_cand.lower() for k in ["/rsrc.php", "static.", "dash_audio", "audio_aac", "_audio"]):
                            if u_cand not in seen_urls:
                                seen_urls.add(u_cand)
                                media_items.append({"url": u_cand, "kind": "video"})
                                break
                except Exception:
                    pass

        if len(media_items) > 1:
            log.info("Threads embed parsed %d carousel items for %s", len(media_items), shortcode)
            return {
                "_kind": "album",
                "items": media_items,
                "title": caption,
                "description": caption,
                "uploader": uploader,
            }
        elif len(media_items) == 1:
            first = media_items[0]
            log.info("Threads embed parsed single %s for %s", first["kind"], shortcode)
            return {
                "formats": [],
                "url": first["url"],
                "ext": "mp4" if first["kind"] == "video" else "jpg",
                "filesize": None,
                "title": caption,
                "description": caption,
                "uploader": uploader,
                "_kind": first["kind"],
            }
        elif caption:
            log.info("Threads embed parsed text-only post for %s", shortcode)
            return {
                "_kind": "text",
                "title": caption,
                "description": caption,
                "uploader": uploader,
            }
    except Exception as e:
        log.warning("extract_threads_embed failed for shortcode %s: %s", shortcode, e)

    return None


def extract_threads(url: str) -> dict | None:
    """Extract real attached media (MP4 video, photo, album) or clean text from Threads posts."""
    try:
        # 1. Resolve share / short links to canonical post URL
        target_url = url
        shortcode = None

        m_sc = re.search(r"/(?:post|t)/([A-Za-z0-9_-]+)", url)
        if m_sc:
            shortcode = m_sc.group(1)

        if not shortcode or "/share/" in url:
            try:
                r_loc = HTTP_SESSION.get(
                    url,
                    headers={"User-Agent": "Mozilla/5.0"},
                    allow_redirects=False,
                    timeout=8,
                )
                loc = r_loc.headers.get("Location") or r_loc.headers.get("location")
                if loc:
                    target_url = urljoin(url, loc)
                    m_sc_loc = re.search(r"/(?:post|t)/([A-Za-z0-9_-]+)", target_url)
                    if m_sc_loc:
                        shortcode = m_sc_loc.group(1)
            except Exception as e:
                log.debug("Threads fast Location redirect error: %s", e)

        if not shortcode:
            try:
                r_head = HTTP_SESSION.get(
                    url,
                    headers={"User-Agent": "facebookexternalhit/1.1 (+http://www.facebook.com/externalhit_uatext.php)"},
                    allow_redirects=True,
                    timeout=15,
                )
                if r_head.status_code == 200:
                    target_url = r_head.url
                    m_sc2 = re.search(r"/(?:post|t)/([A-Za-z0-9_-]+)", target_url)
                    if m_sc2:
                        shortcode = m_sc2.group(1)
                    if not shortcode:
                        m_sc_json = re.search(r'"shortcode":\s*"([A-Za-z0-9_-]+)"', r_head.text)
                        if m_sc_json:
                            shortcode = m_sc_json.group(1)
                        else:
                            m_sc_path = re.search(r'/(?:post|t)/([A-Za-z0-9_-]+)', r_head.text)
                            if m_sc_path:
                                shortcode = m_sc_path.group(1)
            except Exception as e:
                log.debug("Threads resolve redirect error: %s", e)

        # 2. Try Public Embed (Fast, zero cookies, full carousel album & text support)
        if shortcode:
            embed_data = extract_threads_embed(shortcode)
            if embed_data:
                return embed_data

        # 3. Fallback: Fetch canonical post with crawler headers
        headers = {
            "User-Agent": "facebookexternalhit/1.1 (+http://www.facebook.com/externalhit_uatext.php)",
            "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
            "Accept-Language": "id-ID,id;q=0.9,en-US;q=0.8,en;q=0.7",
        }
        resp = HTTP_SESSION.get(target_url, headers=headers, allow_redirects=True, timeout=EXTRACT_TIMEOUT)
        if resp.status_code != 200:
            return None
        html_text = resp.text
        soup = BeautifulSoup(html_text, BS4_PARSER)

        og_title = ""
        og_desc = ""
        og_image = ""
        og_video = ""
        og_image_w = ""
        og_image_h = ""

        for m in soup.find_all("meta"):
            prop = m.get("property") or m.get("name")
            content = m.get("content") or ""
            if not content:
                continue
            if prop in ["og:title", "twitter:title"] and not og_title:
                og_title = content
            elif prop in ["og:description", "twitter:description", "description"] and not og_desc:
                og_desc = content
            elif prop in ["og:image", "twitter:image"] and not og_image:
                og_image = content
            elif prop in ["og:image:width", "twitter:image:width"] and not og_image_w:
                og_image_w = content
            elif prop in ["og:image:height", "twitter:image:height"] and not og_image_h:
                og_image_h = content
            elif prop in ["og:video", "og:video:secure_url", "twitter:player"] and not og_video:
                if not any(k in content for k in ["/rsrc.php", "static.", "dash_audio"]):
                    og_video = content

        uploader = ""
        m_user = re.search(r"(@[\w.]+)", og_title)
        if m_user:
            uploader = m_user.group(1)
        caption = og_desc or og_title

        def _expand_truncated_meta_urls(text_val: str) -> str:
            if not text_val or ("…" not in text_val and "..." not in text_val):
                return text_val
            shim_urls = []
            for raw_shim in re.findall(r'https?://(?:l|lm)\.(?:facebook\.com|threads\.net|threads\.com|instagram\.com)/l\.php\?[^"\'\s<>\\]+', html_text):
                clean_shim = html.unescape(raw_shim).replace(r'\/', '/').replace(r'\u0026', '&').replace('&amp;', '&')
                unwrapped = unwrap_meta_redirect_url(clean_shim)
                if unwrapped and unwrapped != clean_shim:
                    shim_urls.append(unwrapped)
            if not shim_urls:
                return text_val
            def _rep(match):
                token = match.group(0)
                prefix = token.rstrip("….")
                prefix_no_scheme = re.sub(r'^https?://(?:www\.)?', '', prefix, flags=re.IGNORECASE)
                for full_u in shim_urls:
                    full_no_scheme = re.sub(r'^https?://(?:www\.)?', '', full_u, flags=re.IGNORECASE)
                    if full_u.startswith(prefix) or full_no_scheme.startswith(prefix_no_scheme):
                        return full_u
                return token
            return re.sub(r'(?:https?://)?[a-zA-Z0-9.-]+\.[a-zA-Z]{2,}(?:/[^\s<>"\']*)?(?:…|\.\.\.)', _rep, text_val)

        og_title = _expand_truncated_meta_urls(og_title)
        og_desc = _expand_truncated_meta_urls(og_desc)
        caption = _expand_truncated_meta_urls(caption)

        # Discard generic cards and avatars
        if og_image and (is_avatar_url(og_image) or is_threads_generic_card(og_image, og_image_w, og_image_h)):
            og_image = ""

        # Strictly check for direct post video (avoid greedy regex that matches recommended reels)
        video_url = og_video

        # Video Result
        if video_url:
            clean_video_url = video_url.replace(r'\/', '/').replace(r'\u0026', '&').replace('&amp;', '&')
            log.info("Threads video successfully extracted via canonical page: %s", clean_video_url[:80])
            return {
                "formats": [],
                "url": clean_video_url,
                "ext": "mp4",
                "filesize": None,
                "title": caption,
                "description": caption,
                "uploader": uploader,
                "_kind": "video",
            }

        # Raw Attached Image(s) - avatars and generic cards strictly excluded
        if og_image:
            clean_image_url = og_image.replace(r'\/', '/').replace(r'\u0026', '&').replace('&amp;', '&')
            log.info("Threads photo found via canonical page: %s", clean_image_url[:80])
            return {
                "formats": [],
                "url": clean_image_url,
                "ext": "jpg",
                "filesize": None,
                "title": caption,
                "description": caption,
                "uploader": uploader,
                "_kind": "photo",
            }

        # Text-only fallback
        if og_title or og_desc:
            return {
                "_kind": "text",
                "title": og_title,
                "description": og_desc,
                "uploader": uploader,
            }

    except Exception as e:
        log.warning("extract_threads failed for %s: %s", url, e)

    return None


def og_scrape_fallback(url: str) -> dict | None:
    log.info("Running OG-scrape fallback for %s", url)
    is_fb = site_of(url) == "facebook"
    headers = {
        "User-Agent": "Twitterbot/1.0" if is_fb else "facebookexternalhit/1.1 (+http://www.facebook.com/externalhit_uatext.php)",
        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
        "Accept-Language": "id-ID,id;q=0.9,en-US;q=0.8,en;q=0.7",
    }
    try:
        resp = HTTP_SESSION.get(url, headers=headers, timeout=EXTRACT_TIMEOUT)
        if resp.status_code == 404:
            log.info("OG-scrape returned 404 for %s", url)
            return {
                "_kind": "text",
                "title": "⚠️ Halaman Tidak Ditemukan (404)",
                "description": "Halaman atau postingan dari tautan ini sudah dihapus atau tidak tersedia.",
                "uploader": "",
            }
        resp.raise_for_status()
    except requests.RequestException as e:
        log.info("OG-scrape fetch failed for %s: %s", url, e)
        if hasattr(e, "response") and e.response is not None and e.response.status_code == 404:
            return {
                "_kind": "text",
                "title": "⚠️ Halaman Tidak Ditemukan (404)",
                "description": "Halaman atau postingan dari tautan ini sudah dihapus atau tidak tersedia.",
                "uploader": "",
            }
        return None

    soup = BeautifulSoup(resp.text, BS4_PARSER)

    def meta(prop):
        tag = soup.find("meta", property=prop) or soup.find("meta", attrs={"name": prop})
        return tag["content"] if tag and tag.get("content") else None

    video_url = meta("og:video:secure_url") or meta("og:video") or meta("twitter:player:stream")
    image_url = meta("og:image:secure_url") or meta("og:image") or meta("twitter:image")
    og_title = meta("og:title") or meta("twitter:title") or (soup.title.string.strip() if soup.title and soup.title.string else "")
    og_desc = meta("og:description") or meta("twitter:description") or meta("description") or ""

    # Detect deleted / not found pages across platforms
    low_title = (og_title or "").lower()
    low_desc = (og_desc or "").lower()
    if any(k in low_title or k in low_desc for k in ["post not found", "404 error", "page not found", "halaman tidak ditemukan", "konten ini tidak tersedia", "tidak dapat menemukan halaman"]):
        log.info("OG-scrape detected 404/deleted content for %s", url)
        return {
            "_kind": "text",
            "title": "⚠️ Postingan Tidak Ditemukan",
            "description": "Konten atau postingan dari tautan ini sudah dihapus atau tidak tersedia.",
            "uploader": "",
        }

    caption = og_desc or og_title
    uploader = ""
    if "@" in og_title:
        m = re.search(r"@([\w.]+)", og_title)
        if m:
            uploader = f"@{m.group(1)}"

    if image_url and (
        any(k in image_url for k in ["redditstatic.com", "share.redd.it/preview", "play-icon", "photomode-share-video"])
        or is_avatar_url(image_url)
        or is_threads_generic_card(image_url)
        or site_of(url) == "tiktok"
    ):
        image_url = None

    if video_url:
        return {
            "formats": [],
            "url": video_url,
            "thumbnail": image_url,
            "ext": "mp4",
            "filesize": None,
            "title": caption,
            "description": caption,
            "uploader": uploader,
            "_kind": "video",
        }
    if image_url:
        # Convert Pinterest preview image URLs (736x, 564x, 474x, etc.) to full-res originals
        if "pinimg.com" in image_url:
            image_url = re.sub(r"/(?:[0-9]+x|originals)/", "/originals/", image_url)
        return {
            "formats": [],
            "url": image_url,
            "ext": "jpg",
            "filesize": None,
            "title": caption,
            "description": caption,
            "uploader": uploader,
            "_kind": "photo",
        }
    if og_title or og_desc:
        # TikTok should never fallback to plain text if media extraction failed!
        if site_of(url) == "tiktok":
            log.warning("OG-scrape fallback rejected text-only result for TikTok: %s", url)
            return None
        return {
            "_kind": "text",
            "title": og_title,
            "description": og_desc,
            "uploader": uploader,
        }
    return None


def is_fb_generic_or_error(text: str) -> bool:
    """Detect if title, description, or caption is Facebook's generic placeholder, login prompt, or unavailable error."""
    if not text:
        return True
    t_low = text.lower().strip()
    if t_low in (
        "facebook",
        "log in to facebook",
        "login ke facebook",
        "masuk ke facebook",
        "facebook - masuk atau daftar",
        "facebook - log in or sign up",
        "log in or sign up to view",
        "login ke facebook | facebook",
        "log in to facebook | facebook",
        "facebook – log in or sign up",
        "facebook - masuk",
    ):
        return True
    if any(k in t_low for k in [
        "postingan facebook ini tidak tersedia lagi",
        "this content isn't available",
        "this page isn't available",
        "halaman ini tidak tersedia",
        "login ke facebook untuk mulai membagikan",
        "log in to facebook to start sharing",
        "log in or sign up to view",
        "konten tidak ditemukan",
        "login to facebook",
        "masuk ke facebook untuk mulai",
    ]):
        return True
    return False


def get_fb_curl_session(cookies_jar):
    """Chrome-like session whose Facebook cookies are bound to .facebook.com, so curl never sends them elsewhere."""
    fb_cookies = [c for c in (cookies_jar or []) if ("." + (c.domain or "").lstrip(".")).endswith(".facebook.com")]
    if not fb_cookies:
        return get_curl_session()
    from curl_cffi import requests as creq
    sess = creq.Session(impersonate="chrome")
    for c in fb_cookies:
        sess.cookies.set(c.name, c.value or "", domain=".facebook.com", path="/", secure=True)
    return sess


def fb_get(sess, url: str, timeout: float) -> tuple:
    """GET that follows redirects only while they stay on Facebook. Returns (response | None, redirect_urls)."""
    hops: list[str] = []
    for _ in range(8):
        if site_of(url) != "facebook":
            break
        resp = sess.get(url, allow_redirects=False, timeout=timeout)
        loc = resp.headers.get("Location")
        if resp.status_code not in (301, 302, 303, 307, 308) or not loc:
            return resp, hops
        url = urljoin(url, loc)
        hops.append(url)
    return None, hops


def _extract_facebook(url: str, use_cookies: bool) -> dict | None:
    """Extract Facebook media (video, reels, photo, album, or text) via yt-dlp, Comet SSR JSON & OpenGraph scraper."""
    clean_url = url.strip()
    is_video_hint = any(k in clean_url.lower() for k in ["/reel/", "/watch", "fb.watch", "/videos/", "/share/v/", "/share/r/", "video.php"])
    tried_ytdlp_urls = set()

    # 1. If it's explicitly a video/reel URL, try yt-dlp first
    if is_video_hint:
        try:
            tried_ytdlp_urls.add(clean_url)
            info = ytdlp_extract(clean_url, use_cookies=use_cookies)
            if info is not None:
                if info.get("_kind") != "album":
                    info["_kind"] = "photo" if info.get("ext") in ("jpg", "jpeg", "png", "webp") else "video"
                log.info("Facebook video extracted via direct yt-dlp for %s", clean_url)
                return info
        except Exception as e:
            log.debug("Facebook initial yt-dlp attempt error: %s", e)

    # 2. Fetch page primarily with curl_cffi Chrome impersonation (single fetch with full Comet SSR JSON + clean scontent URLs).
    # Fall back to facebookexternalhit/1.1 or Twitterbot/1.0 if curl_cffi fails or returns unusable HTML.
    cookies_jar = get_loaded_cookiejar() if use_cookies else None
    html_text = ""
    resp = None
    used_curl_cffi = False
    redirect_hops: list[str] = []
    try:
        r_cc, redirect_hops = fb_get(get_fb_curl_session(cookies_jar), clean_url, min(15, EXTRACT_TIMEOUT))
        if r_cc is not None and r_cc.status_code == 200 and r_cc.text and ("<meta" in r_cc.text or "fbcdn.net" in r_cc.text):
            resp = r_cc
            html_text = r_cc.text
            used_curl_cffi = True
    except Exception as e_cc:
        log.debug("Facebook primary curl_cffi request failed for %s: %s", clean_url, e_cc)

    if not html_text:
        for ua in [
            "facebookexternalhit/1.1 (+http://www.facebook.com/externalhit_uatext.php)",
            "Twitterbot/1.0",
        ]:
            try:
                r_try = HTTP_SESSION.get(
                    clean_url,
                    headers={
                        "User-Agent": ua,
                        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
                        "Accept-Language": "id-ID,id;q=0.9,en-US;q=0.8,en;q=0.7",
                    },
                    cookies=cookies_jar,
                    allow_redirects=True,
                    timeout=EXTRACT_TIMEOUT,
                )
                if r_try.status_code == 200 and r_try.text and ("<meta" in r_try.text or "fbcdn.net" in r_try.text):
                    resp = r_try
                    html_text = r_try.text
                    break
            except Exception as e:
                log.debug("Facebook request (%s) failed for %s: %s", ua, clean_url, e)

    if not resp or not html_text:
        log.warning("Facebook request failed for %s", clean_url)
        return None

    soup = BeautifulSoup(html_text, BS4_PARSER)

    def meta(prop):
        tag = soup.find("meta", property=prop) or soup.find("meta", attrs={"name": prop})
        return tag["content"] if tag and tag.get("content") else None

    # Resolve canonical and redirected URLs (especially for /share/ shortlinks)
    canonical_candidates = []
    og_url = meta("og:url")
    if og_url:
        canonical_candidates.append(og_url)
    resp_history = getattr(resp, "history", None)
    if resp_history:
        for hist in resp_history:
            loc = hist.headers.get("Location")
            if loc and loc not in canonical_candidates:
                canonical_candidates.append(loc)
    canonical_candidates.extend(redirect_hops)
    if getattr(resp, "url", None):
        canonical_candidates.append(resp.url)
    canonical_candidates = [c for c in dict.fromkeys(canonical_candidates) if site_of(c) == "facebook"]

    # Check canonical candidates for video / reel hints (e.g. facebook.com/share link resolving to /reel/)
    for cand in canonical_candidates:
        if cand in tried_ytdlp_urls:
            continue
        if any(k in cand.lower() for k in ["/reel/", "/watch", "fb.watch", "/videos/"]):
            try:
                tried_ytdlp_urls.add(cand)
                info = ytdlp_extract(cand, use_cookies=use_cookies)
                if info is not None:
                    if info.get("_kind") != "album":
                        info["_kind"] = "photo" if info.get("ext") in ("jpg", "jpeg", "png", "webp") else "video"
                    log.info("Facebook video extracted via canonical URL (%s) for %s", cand, clean_url)
                    return info
            except Exception as e:
                log.debug("Facebook canonical yt-dlp attempt error for %s: %s", cand, e)

    og_title = meta("og:title") or meta("twitter:title") or ""
    og_desc = meta("og:description") or meta("twitter:description") or meta("description") or ""

    if is_fb_generic_or_error(og_title):
        og_title = ""
    if is_fb_generic_or_error(og_desc):
        og_desc = ""

    if og_title:
        og_title = html.unescape(og_title).strip()
        # Strip trailing " | Facebook" or " - Facebook" returned by facebookexternalhit
        og_title = re.sub(r"\s*[|\-]\s*Facebook\s*$", "", og_title, flags=re.IGNORECASE).strip()
    if og_desc:
        og_desc = html.unescape(og_desc).strip()

    uploader = ""
    if og_title:
        if og_desc and og_desc in og_title:
            prefix = og_title.replace(og_desc, "").strip().strip("-|•").strip()
            if prefix and len(prefix) < 80 and "\n" not in prefix:
                uploader = prefix
                og_title = og_desc
        elif " | " in og_title:
            parts = og_title.split(" | ", 1)
            if len(parts[0]) < 80 and "\n" not in parts[0]:
                uploader = parts[0].strip()
                og_title = parts[1].strip()
        elif " - " in og_title:
            parts = og_title.split(" - ", 1)
            if len(parts[0]) < 80 and "\n" not in parts[0]:
                uploader = parts[0].strip()
                og_title = parts[1].strip()

    caption = og_desc or og_title
    if is_fb_generic_or_error(caption):
        caption = ""

    # 4. Check for direct video tags
    video_url = meta("og:video:secure_url") or meta("og:video") or meta("twitter:player:stream")
    if video_url:
        if not any(k in video_url.lower() for k in ["/rsrc.php", "static."]):
            clean_video_url = html.unescape(video_url).replace("&amp;", "&")
            thumb_url = meta("og:image:secure_url") or meta("og:image") or meta("twitter:image")
            if thumb_url:
                thumb_url = html.unescape(thumb_url).replace("&amp;", "&")

            # Try extracting HD stream via yt-dlp first (Facebook's og:video is usually low-res SD 360p)
            for cand in canonical_candidates + [clean_url]:
                if cand and cand not in tried_ytdlp_urls:
                    try:
                        tried_ytdlp_urls.add(cand)
                        info_hd = ytdlp_extract(cand, use_cookies=use_cookies)
                        if info_hd and (info_hd.get("formats") or info_hd.get("url")):
                            log.info("Facebook HD video extracted via yt-dlp for %s", cand)
                            if info_hd.get("_kind") != "album":
                                info_hd["_kind"] = "video"
                            return info_hd
                    except Exception as e_ytdl:
                        log.debug("Facebook yt-dlp attempt on %s failed: %s", cand, e_ytdl)

            log.info("Facebook video extracted via OpenGraph meta (fallback SD) for %s", clean_url)
            return {
                "formats": [],
                "url": clean_video_url,
                "thumbnail": thumb_url,
                "ext": "mp4",
                "filesize": None,
                "title": caption,
                "description": caption,
                "uploader": uploader,
                "_kind": "video",
            }

    # 5. Collect real post photos:
    # First inspect structured Comet SSR JSON (<script type="application/json">), then fall back if empty.
    images_by_key = {}  # base_key -> (clean_url, score)
    card_fallback = None

    def get_image_score(u: str, bonus: int = 0) -> int:
        u_low = u.lower()
        ctp = re.search(r'[?&]ctp=[sp](\d+)x(\d+)', u_low)
        if ctp:
            return bonus + int(ctp.group(1)) * int(ctp.group(2))
        mx = re.search(r'mx(\d+)x(\d+)', u_low)
        if mx:
            return bonus + int(mx.group(1)) * int(mx.group(2))
        sp = re.search(r'[sp](\d+)x(\d+)', u_low)
        if sp:
            return bonus + int(sp.group(1)) * int(sp.group(2))
        if "stp=" not in u_low and "ctp=" not in u_low:
            return bonus + 5000000
        return bonus + 100000

    def is_fb_social_card(u_low: str) -> bool:
        return "_nc_sid=603a64" in u_low or "lookaside.fbsbx.com" in u_low

    def add_image_candidate(u: str, is_primary_og: bool = False, bonus: int = 0):
        nonlocal card_fallback
        if not u:
            return
        clean = html.unescape(u).replace(r'\/', '/').replace('&amp;', '&').replace(r'\u0026', '&').strip()
        if not clean.startswith("http"):
            return
        u_low = clean.lower()
        if any(k in u_low for k in [
            "/rsrc.php", "static.", "favicon", ".webp", "emoji",
            "t39.1997-6", "t39.30808-1", "t39.92108-6",
            "profile_pic", "avatar", "profile_picture", "/identity/",
        ]):
            return
        if not is_primary_og and is_avatar_url(clean):
            return
        if is_fb_social_card(u_low):
            # Never mix auto-generated preview cards into real post photos!
            if not card_fallback:
                card_fallback = clean
            return

        # Normalize base filename to avoid duplicate URLs of different CDN query strings
        base_match = re.search(r'(/[^/?#]+\.(?:jpg|jpeg|png))', clean, re.IGNORECASE)
        base_key = base_match.group(1) if base_match else clean.split('?')[0]
        score = get_image_score(clean, bonus=bonus)
        if base_key not in images_by_key or score > images_by_key[base_key][1]:
            images_by_key[base_key] = (clean, score)

    # 5a. Structured Comet SSR JSON extraction from <script type="application/json">
    single_media_urls = []

    def _walk_fb_json(obj):
        if isinstance(obj, dict):
            subatt = obj.get("all_subattachments")
            if isinstance(subatt, dict) and isinstance(subatt.get("nodes"), list):
                for node in subatt["nodes"]:
                    if not isinstance(node, dict):
                        continue
                    med = node.get("media") or {}
                    if not isinstance(med, dict):
                        continue
                    if med.get("__typename") == "Photo" or med.get("is_playable") is False:
                        vi = (med.get("viewer_image") or {}).get("uri")
                        pi = (med.get("photo_image") or {}).get("uri")
                        im = (med.get("image") or {}).get("uri")
                        chosen = vi or pi or im
                        if chosen:
                            add_image_candidate(chosen, bonus=10000000 if vi else 5000000)
            att = obj.get("attachments")
            if isinstance(att, list):
                for a_item in att:
                    if not isinstance(a_item, dict):
                        continue
                    styles = a_item.get("styles") or {}
                    att_inner = styles.get("attachment") or a_item
                    med = (att_inner.get("media") if isinstance(att_inner, dict) else None) or {}
                    if isinstance(med, dict) and med.get("__typename") == "Photo":
                        vi = (med.get("viewer_image") or {}).get("uri")
                        pi = (med.get("photo_image") or {}).get("uri")
                        im = (med.get("image") or {}).get("uri")
                        chosen = vi or pi or im
                        if chosen:
                            single_media_urls.append((chosen, 10000000 if vi else 5000000))
            for v in obj.values():
                _walk_fb_json(v)
        elif isinstance(obj, list):
            for v in obj:
                _walk_fb_json(v)

    for sc_text in re.findall(r'<script[^>]*type="application/json"[^>]*>(.*?)</script>', html_text, re.DOTALL):
        if "fbcdn.net" not in sc_text and "all_subattachments" not in sc_text:
            continue
        try:
            parsed_sc = json.loads(sc_text)
            _walk_fb_json(parsed_sc)
        except Exception:
            continue

    if not images_by_key and single_media_urls:
        for chosen_u, bonus_val in single_media_urls:
            add_image_candidate(chosen_u, bonus=bonus_val)

    # 5b. If crawler HTML substituted lookaside.fbsbx.com or omitted scontent URLs, fetch resolved permalink via curl_cffi Chrome impersonation
    if not images_by_key and not used_curl_cffi:
        try:
            cc_targets = []
            for cand_u in [getattr(resp, "url", None), og_url]:
                if cand_u and cand_u not in cc_targets:
                    cc_targets.append(cand_u)
            cc_sess = get_fb_curl_session(cookies_jar)
            for target_u in cc_targets:
                r_cc, _ = fb_get(cc_sess, target_u, 15)
                if r_cc is not None and r_cc.status_code == 200 and "fbcdn.net" in r_cc.text:
                    single_media_urls = []
                    for sc_text in re.findall(r'<script[^>]*type="application/json"[^>]*>(.*?)</script>', r_cc.text, re.DOTALL):
                        if "fbcdn.net" not in sc_text and "all_subattachments" not in sc_text:
                            continue
                        try:
                            _walk_fb_json(json.loads(sc_text))
                        except Exception:
                            continue
                    if not images_by_key and single_media_urls:
                        for chosen_u, bonus_val in single_media_urls:
                            add_image_candidate(chosen_u, bonus=bonus_val)
                    if images_by_key:
                        log.info("Facebook Chrome SSR extracted %d unique photo(s) for %s", len(images_by_key), target_u[:80])
                        break
        except Exception as e_cc:
            log.debug("Facebook curl_cffi Chrome SSR fallback error for %s: %s", clean_url, e_cc)

    # Only fall back to generic OpenGraph / <img> / embed plugin if structured Comet JSON returned 0 real photos
    if not images_by_key:
        image_tags = soup.find_all("meta", property="og:image") or soup.find_all("meta", attrs={"name": "og:image"})
        if not image_tags:
            image_tags = soup.find_all("meta", property="og:image:secure_url") or soup.find_all("meta", attrs={"name": "twitter:image"})
        for tag in image_tags:
            add_image_candidate(tag.get("content"), is_primary_og=True)

        # Also check <img> tags for post photos
        for img in soup.find_all("img"):
            src = img.get("src")
            if src and "fbcdn.net" in src.lower() and any(k in src for k in ["/t39.", "/t1.", "/t31.", "/v/t"]):
                add_image_candidate(src)

        # Scan HTML and script payload for additional full-res photo URLs
        script_matches = re.findall(
            r'https:(?:\\/\\/|//)[a-zA-Z0-9.-]+\.fbcdn\.net(?:\\/|/)v(?:\\/|/)t[0-9.]+-6(?:\\/|/)[^"\'\s<>]+\.(?:jpg|jpeg|png)[^"\'\s<>]*',
            html_text
        )
        for sm in script_matches:
            add_image_candidate(sm)

        # For carousel / album / multi-photo posts when SSR HTML didn't expose JSON:
        embed_target_urls = []
        m_perma = re.search(r'permalink\.php\?story_fbid=([^"\'&]+)&(?:amp;)?id=(\d+)', html_text)
        if m_perma:
            embed_target_urls.append(f"https://www.facebook.com/permalink.php?story_fbid={m_perma.group(1)}&id={m_perma.group(2)}")

        for cand in ([og_url] if og_url else []) + canonical_candidates + [clean_url]:
            if not cand:
                continue
            cand_clean = cand.split('?')[0].rstrip('/')
            m_num = re.search(r'facebook\.com/(?:people/[^/]+/)?(\d+)/posts/(?:[^/]+/)?(\d+)', cand_clean)
            if m_num:
                embed_target_urls.append(f"https://www.facebook.com/{m_num.group(1)}/posts/{m_num.group(2)}/")
            m_named = re.search(r'facebook\.com/([^/?#]+)/posts/(?:[^/]+/)?(\d+)', cand_clean)
            if m_named and m_named.group(1) not in ("share", "people", "watch", "reel"):
                embed_target_urls.append(f"https://www.facebook.com/{m_named.group(1)}/posts/{m_named.group(2)}/")
            if "permalink.php" in cand:
                embed_target_urls.append(cand)

        seen_embeds = set()
        for et_url in embed_target_urls:
            if et_url in seen_embeds:
                continue
            seen_embeds.add(et_url)
            try:
                embed_api = f"https://www.facebook.com/plugins/post.php?href={quote(et_url, safe='')}"
                log.info("Trying Facebook embed plugin for %s", et_url)
                p_resp = HTTP_SESSION.get(
                    embed_api,
                    headers={
                        "User-Agent": "Twitterbot/1.0",
                        "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
                        "Accept-Language": "id-ID,id;q=0.9,en-US;q=0.8,en;q=0.7",
                    },
                    cookies=cookies_jar,
                    timeout=EXTRACT_TIMEOUT,
                )
                if p_resp.status_code != 200 or "fbcdn.net" not in p_resp.text:
                    log.info("Twitterbot UA on embed plugin got status %d, trying desktop UA...", p_resp.status_code)
                    p_resp = HTTP_SESSION.get(
                        embed_api,
                        headers={
                            "User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/120.0.0.0 Safari/537.36",
                            "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
                            "Accept-Language": "id-ID,id;q=0.9,en-US;q=0.8,en;q=0.7",
                        },
                        cookies=cookies_jar,
                        timeout=EXTRACT_TIMEOUT,
                    )
                log.info("Facebook embed plugin response status: %d (length: %d)", p_resp.status_code, len(p_resp.text))
                if p_resp.status_code == 200 and "fbcdn.net" in p_resp.text:
                    p_text = p_resp.text
                    for ld_m in re.finditer(r'"contentUrl"\s*:\s*"([^"]+)"', p_text):
                        add_image_candidate(ld_m.group(1))
                    p_soup = BeautifulSoup(p_text, BS4_PARSER)
                    for p_img in p_soup.find_all("img"):
                        for attr in ["data-src", "src"]:
                            v = p_img.get(attr)
                            if v and "fbcdn.net" in v.lower():
                                add_image_candidate(v)
                    for sm in re.finditer(r'https:(?:\\/\\/|//)[a-zA-Z0-9.-]+\.fbcdn\.net(?:\\/|/)v(?:\\/|/)t[0-9.]+-6(?:\\/|/)[^"\'\s<>]+\.(?:jpg|jpeg|png)[^"\'\s<>]*', p_text):
                        add_image_candidate(sm.group(0))
                    if not caption:
                        p_caption = p_soup.find("div", class_="_5pbx") or p_soup.find("div", class_="userContent")
                        if p_caption:
                            caption = p_caption.get_text(separator="\n").strip()
                    if not uploader:
                        p_author = re.search(r'"author"\s*:\s*\{[^}]*"name"\s*:\s*"([^"]+)"', p_text)
                        if p_author:
                            uploader = p_author.group(1).strip()
                    log.info("Total unique post photos found so far: %d", len(images_by_key))
                    if len(images_by_key) > 1:
                        break
            except Exception as e:
                log.warning("Facebook post embed extraction attempt failed for %s: %s", et_url, e)

    image_urls = [val[0] for val in images_by_key.values()]
    if not image_urls and card_fallback:
        image_urls = [card_fallback]

    if len(image_urls) > 1:
        log.info("Facebook album extracted with %d images for %s", len(image_urls), clean_url)
        return {
            "_kind": "album",
            "items": [{"url": u, "kind": "photo"} for u in image_urls[:ALBUM_LIMIT]],
            "title": caption,
            "description": caption,
            "uploader": uploader,
        }
    elif len(image_urls) == 1:
        log.info("Facebook photo extracted for %s: %s", clean_url, image_urls[0][:80])
        return {
            "formats": [],
            "url": image_urls[0],
            "ext": "jpg",
            "filesize": None,
            "title": caption,
            "description": caption,
            "uploader": uploader,
            "_kind": "photo",
        }

    # 6. Fallback to general yt-dlp if not tried yet
    if not is_video_hint:
        try:
            info = ytdlp_extract(clean_url, use_cookies=use_cookies)
            if info is not None:
                if info.get("_kind") != "album":
                    info["_kind"] = "photo" if info.get("ext") in ("jpg", "jpeg", "png", "webp") else "video"
                log.info("Facebook extracted via fallback yt-dlp for %s", clean_url)
                return info
        except Exception:
            pass

    # 7. Text-only fallback ONLY if legitimate non-generic caption exists
    if caption and not is_fb_generic_or_error(caption):
        log.info("Facebook text-only post extracted for %s", clean_url)
        return {
            "_kind": "text",
            "title": og_title or caption,
            "description": og_desc or caption,
            "uploader": uploader,
        }

    return None


def extract_facebook(url: str) -> dict | None:
    """Facebook without cookies first; the stored cookies are only tried when that finds no media."""
    info = _extract_facebook(url, use_cookies=False)
    if (info is None or info.get("_kind") in ("text", "error")) and has_active_cookies():
        log.info("No public Facebook media, trying the stored cookies for %s", url)
        with_cookies = _extract_facebook(url, use_cookies=True)
        if with_cookies:
            with_cookies["_used_cookies"] = True
            return with_cookies
    return info


def get_best_twitter_image_url(u: str) -> str:
    """Ensure Twitter image URL fetches the 100% original uncompressed resolution (?name=orig)."""
    if not u or "twimg.com" not in u:
        return u
    if "name=orig" in u or u.endswith(":orig"):
        return u
    if "format=" in u:
        if "name=" in u:
            return re.sub(r"name=[^&]+", "name=orig", u)
        return f"{u}&name=orig"
    if "?" in u:
        if "name=" in u:
            return re.sub(r"name=[^&]+", "name=orig", u)
        return f"{u}&name=orig"
    return f"{u}?name=orig"


def extract_twitter(url: str) -> dict | None:
    """Extract Twitter / X posts (videos, animations, photos, multi-photo albums, and text-only posts)
    using FxTwitter / VxTwitter public APIs with yt-dlp fallback.
    """
    clean_url = url.strip()
    m_id = re.search(r"(?:twitter\.com|x\.com|fxtwitter\.com|vxtwitter\.com|fixupx\.com)/(?:[^/]+/status/|status/|i/status/)(\d+)", clean_url)
    if not m_id:
        return None
    status_id = m_id.group(1)

    m_user = re.search(r"(?:twitter\.com|x\.com|fxtwitter\.com|vxtwitter\.com|fixupx\.com)/([A-Za-z0-9_]+)/status/", clean_url)
    user = m_user.group(1) if m_user and m_user.group(1).lower() not in ("i", "status") else "Twitter"

    # 1. Primary: Query FxTwitter API (fast, robust, structured JSON)
    try:
        fx_url = f"https://api.fxtwitter.com/{user}/status/{status_id}"
        log.info("Querying Twitter via FxTwitter API: %s", fx_url)
        resp = HTTP_SESSION.get(fx_url, headers={"User-Agent": "TelegramBot (like TwitterBot)"}, timeout=EXTRACT_TIMEOUT)
        if resp.status_code == 404:
            log.info("Twitter post 404 Not Found on FxTwitter: %s", clean_url)
            return {
                "_kind": "text",
                "title": "⚠️ Postingan Tidak Ditemukan",
                "description": "Postingan X (Twitter) ini sudah dihapus oleh pemiliknya, akun di-private/suspend, atau link tidak tersedia.",
                "uploader": f"@{user}" if user != "Twitter" else "",
            }
        if resp.status_code == 200:
            data = resp.json()
            if data.get("code") == 404:
                return {
                    "_kind": "text",
                    "title": "⚠️ Postingan Tidak Ditemukan",
                    "description": "Postingan X (Twitter) ini sudah dihapus oleh pemiliknya, akun di-private/suspend, atau link tidak tersedia.",
                    "uploader": f"@{user}" if user != "Twitter" else "",
                }
            tweet = data.get("tweet")
            if tweet:
                author = tweet.get("author") or {}
                screen_name = author.get("screen_name") or user
                uploader = f"@{screen_name}" if screen_name and screen_name != "Twitter" else ""
                text = (tweet.get("text") or "").strip()

                # Handle quote tweet
                quote_data = tweet.get("quote")
                if quote_data:
                    q_user = quote_data.get("author", {}).get("screen_name") or ""
                    q_text = (quote_data.get("text") or "").strip()
                    if q_user and q_text:
                        quote_block = f"💬 Mengutip @{q_user}:\n{q_text}"
                        text = f"{text}\n\n{quote_block}" if text else quote_block

                media = tweet.get("media") or {}
                all_media = media.get("all") or []

                if len(all_media) > 1:
                    items = []
                    for it in all_media:
                        itype = it.get("type", "photo")
                        ikind = "video" if itype in ("video", "gif") else "photo"
                        iurl = it.get("url")
                        if iurl:
                            if ikind == "photo":
                                iurl = get_best_twitter_image_url(iurl)
                            items.append({"url": iurl, "kind": ikind})
                    if items:
                        log.info("Twitter album extracted with %d items (max quality) for %s", len(items), clean_url)
                        return {
                            "_kind": "album",
                            "items": items,
                            "title": text,
                            "description": text,
                            "uploader": uploader,
                        }

                elif len(all_media) == 1:
                    item = all_media[0]
                    itype = item.get("type", "photo")
                    iurl = item.get("url")
                    if itype in ("video", "gif"):
                        thumb = item.get("thumbnail_url")
                        duration = item.get("duration")
                        # Pick highest bitrate video variant if available
                        variants = item.get("variants") or []
                        mp4_variants = [v for v in variants if v.get("url") and "mp4" in v.get("content_type", "video/mp4")]
                        if mp4_variants:
                            best_v = max(mp4_variants, key=lambda v: v.get("bitrate") or 0)
                            if best_v.get("url"):
                                iurl = best_v["url"]
                        log.info("Twitter %s extracted at best bitrate for %s", itype, clean_url)
                        return {
                            "formats": [],
                            "url": iurl,
                            "thumbnail": thumb,
                            "duration": duration,
                            "ext": "mp4",
                            "filesize": None,
                            "title": text,
                            "description": text,
                            "uploader": uploader,
                            "_kind": "animation" if itype == "gif" else "video",
                        }
                    else:
                        iurl = get_best_twitter_image_url(iurl)
                        log.info("Twitter single photo extracted at orig resolution for %s", clean_url)
                        return {
                            "formats": [],
                            "url": iurl,
                            "ext": "jpg",
                            "filesize": None,
                            "title": text,
                            "description": text,
                            "uploader": uploader,
                            "_kind": "photo",
                        }

                # Text-only tweet
                log.info("Twitter text-only post extracted for %s", clean_url)
                return {
                    "_kind": "text",
                    "title": text,
                    "description": text,
                    "uploader": uploader,
                }
    except Exception as e_fx:
        log.warning("FxTwitter API error for %s: %s", clean_url, e_fx)

    # 2. Secondary: Query VxTwitter API
    try:
        vx_url = f"https://api.vxtwitter.com/Twitter/status/{status_id}"
        log.info("Querying Twitter via VxTwitter fallback: %s", vx_url)
        resp_vx = HTTP_SESSION.get(vx_url, headers={"User-Agent": "TelegramBot"}, timeout=EXTRACT_TIMEOUT)
        if resp_vx.status_code == 200 and "application/json" in resp_vx.headers.get("content-type", ""):
            vx_data = resp_vx.json()
            vx_user = vx_data.get("user_screen_name") or user
            uploader = f"@{vx_user}" if vx_user and vx_user != "Twitter" else ""
            text = (vx_data.get("text") or "").strip()

            qrt = vx_data.get("qrt")
            if qrt and qrt.get("user_screen_name") and qrt.get("text"):
                quote_block = f"💬 Mengutip @{qrt['user_screen_name']}:\n{qrt['text'].strip()}"
                text = f"{text}\n\n{quote_block}" if text else quote_block

            vx_media = vx_data.get("media_extended") or []
            if len(vx_media) > 1:
                items = []
                for m in vx_media:
                    k = "video" if m.get("type") in ("video", "gif") else "photo"
                    if m.get("url"):
                        u_cand = get_best_twitter_image_url(m["url"]) if k == "photo" else m["url"]
                        items.append({"url": u_cand, "kind": k})
                if items:
                    return {
                        "_kind": "album",
                        "items": items,
                        "title": text,
                        "description": text,
                        "uploader": uploader,
                    }
            elif len(vx_media) == 1:
                m = vx_media[0]
                k = "video" if m.get("type") in ("video", "gif") else "photo"
                u_cand = get_best_twitter_image_url(m["url"]) if k == "photo" else m["url"]
                return {
                    "formats": [],
                    "url": u_cand,
                    "thumbnail": m.get("thumbnail_url"),
                    "ext": "mp4" if k == "video" else "jpg",
                    "filesize": None,
                    "title": text,
                    "description": text,
                    "uploader": uploader,
                    "_kind": k,
                }
            elif text:
                return {
                    "_kind": "text",
                    "title": text,
                    "description": text,
                    "uploader": uploader,
                }
        elif resp_vx.status_code == 404 or "Failed to scan your link" in resp_vx.text:
            return {
                "_kind": "text",
                "title": "⚠️ Postingan Tidak Ditemukan",
                "description": "Postingan X (Twitter) ini sudah dihapus oleh pemiliknya, akun di-private/suspend, atau link tidak tersedia.",
                "uploader": f"@{user}" if user != "Twitter" else "",
            }
    except Exception as e_vx:
        log.warning("VxTwitter fallback error for %s: %s", clean_url, e_vx)

    # 3. Tertiary: Fallback to yt-dlp
    try:
        info = ytdlp_extract(clean_url)
        if info:
            return info
    except Exception:
        pass

    return None


def extract_info(url: str) -> dict | None:
    site = site_of(url)
    if site is None:
        return None
    if site == "instagram":
        return extract_instagram(url)

    extractor = {
        "tiktok": extract_tiktok,
        "reddit": extract_reddit,
        "threads": extract_threads,
        "facebook": extract_facebook,
        "twitter": extract_twitter,
    }.get(site)
    if extractor:
        site_info = extractor(url)
        if site_info:
            return site_info

    info = ytdlp_extract_cookies_last(url)
    if info is not None:
        if info.get("_kind") not in ("album", "error", "text"):
            info["_kind"] = "photo" if info.get("ext") in ("jpg", "jpeg", "png", "webp") else "video"
        return info

    return og_scrape_fallback(url)


def pick_direct_url(info: dict, max_bytes: int = 50 * 1024 * 1024) -> dict | None:
    is_video = info.get("_kind") == "video" or any(f.get("vcodec") not in (None, "none") for f in info.get("formats", []))
    candidates = []

    if info.get("url"):
        vcodec = info.get("vcodec")
        acodec = info.get("acodec")
        ext = info.get("ext", "")
        if not (is_video and (vcodec == "none" or ext in ("m4a", "aac", "mp3", "opus"))):
            has_both = True
            if is_video and (acodec == "none" or (acodec is None and vcodec is not None)):
                has_both = False
            candidates.append({
                "url": info["url"],
                "thumbnail": info.get("thumbnail"),
                "filesize": info.get("filesize") or info.get("filesize_approx"),
                "has_both": has_both,
                "vcodec": vcodec,
                "acodec": acodec,
                "ext": ext,
                "format_id": info.get("format_id"),
                "width": info.get("width"),
                "height": info.get("height"),
                "duration": info.get("duration"),
                "cookies": info.get("cookies"),
            })

    for f in info.get("formats") or []:
        if not f.get("url"):
            continue
        vcodec = f.get("vcodec")
        acodec = f.get("acodec")
        ext = f.get("ext", "")

        if is_video and (vcodec == "none" or ext in ("m4a", "aac", "mp3", "opus")):
            continue

        has_both = (vcodec not in ("none", None) and acodec not in ("none", None)) or (f.get("format_id") in ("1", "2", "3", "b", "sd", "hd", "browser_native")) or (f.get("has_audio") is True)
        candidates.append({
            "url": f["url"],
            "thumbnail": f.get("thumbnail") or info.get("thumbnail"),
            "filesize": f.get("filesize") or f.get("filesize_approx"),
            "has_both": has_both,
            "vcodec": vcodec,
            "acodec": acodec,
            "ext": ext,
            "format_id": f.get("format_id"),
            "width": f.get("width") or info.get("width"),
            "height": f.get("height") or info.get("height"),
            "duration": f.get("duration") or info.get("duration"),
            "cookies": f.get("cookies") or info.get("cookies"),
        })

    def stream_quality_score(c: dict) -> tuple:
        h = c.get("height") or 0
        w = c.get("width") or 0
        res = h * w if (h and w) else h * 1000
        fmt_id = str(c.get("format_id") or "").lower()
        is_hd = 1 if (fmt_id in ("hd", "high") or h >= 720) else 0

        # Standard H.264 (avc) is universally supported by Telegram without transcode errors.
        # Problematic codecs (bytevc1, hevc, vp9) often cause Telegram API 400 errors or transcoding degradation.
        vc = str(c.get("vcodec") or "").lower()
        codec_pref = 2 if (vc.startswith("avc") or "h264" in vc) else (0 if ("bytevc1" in vc or "vp9" in vc or "hevc" in vc or "h265" in vc) else 1)

        fmt_pref = 0
        if fmt_id in ("hd", "high"):
            fmt_pref = 100
        elif fmt_id in ("sd", "medium"):
            fmt_pref = 50
        elif fmt_id.isdigit():
            fmt_pref = int(fmt_id)

        sz = c.get("filesize") or 0
        return (codec_pref, is_hd, res, fmt_pref, sz)

    # Detect maximum video resolution available across all formats (e.g. 1080p DASH streams on YouTube)
    max_avail_height = 0
    if is_video:
        for f in (info.get("formats") or []):
            if f.get("vcodec") not in (None, "none"):
                fh = f.get("height") or 0
                if fh > max_avail_height:
                    max_avail_height = fh

    # Filter progressive streams that have both audio and video
    valid_prog = []
    for c in candidates:
        if not c["has_both"]:
            continue
        # If source has HD streams (>= 720p), do NOT settle for low-res (< 720p, e.g. 360p format 18 on YouTube).
        # NOTE: Only skip if format height is explicitly known to be < 720p (c_h is not None and 0 < c_h < 720).
        # Instagram/Reddit/Facebook formats often have height=None for progressive streams (formats 1, 2, 3),
        # so treating None as 0 would incorrectly skip them!
        c_h = c.get("height")
        if is_video and max_avail_height >= 720 and c_h is not None and 0 < c_h < 720:
            continue
        if c.get("filesize") and c["filesize"] > max_bytes:
            continue
        valid_prog.append(c)

    if valid_prog:
        return max(valid_prog, key=stream_quality_score)

    # For video: Never pick a video-only DASH stream without audio!
    # Returning None forces yt-dlp to download and merge both video + audio streams into full HD video with sound.
    if is_video:
        return None

    # For photos / non-video items: pick highest resolution or largest size
    valid_photos = [c for c in candidates if not c.get("filesize") or c["filesize"] <= max_bytes]
    if valid_photos:
        return max(valid_photos, key=stream_quality_score)

    return None


# ---------------------------------------------------------------------------
# Step 2: Relay URL generator
# ---------------------------------------------------------------------------

def build_relay_url(direct_url: str, kind: str, ext: str = "") -> str:
    if kind == "animation" or ext == "gif" or direct_url.lower().endswith(".gif"):
        path = "a.gif"
    elif kind == "video":
        path = "v.mp4"
    elif ext == "png" or direct_url.lower().endswith(".png"):
        path = "p.png"
    elif ext == "webp" or direct_url.lower().endswith(".webp"):
        path = "p.webp"
    else:
        path = "p.jpg"
    return f"{WORKER_BASE_URL}/{path}?token={quote(WORKER_TOKEN)}&src={quote(direct_url, safe='')}"


async def cloud_upload_via_worker(
    media_url: str,
    chat_id: int,
    caption: str,
    kind: str = "video",
    duration: int | None = None,
    width: int | None = None,
    height: int | None = None,
    thumbnail_url: str | None = None,
    status_msg_id: int | None = None,
    filesize: int | None = None,
) -> dict | None:
    """Trigger Cloudflare Worker to directly stream-upload media to Telegram (True Zero-Download up to 50MB in ~1.5s)."""
    if not WORKER_BASE_URL:
        return None
    endpoint = f"{WORKER_BASE_URL}/cloud-upload"
    # The worker normally answers in 3-7s but sometimes hangs at random; give up early so the next route can take over.
    if filesize and filesize > 20 * 1024 * 1024:
        timeout = 45
    else:
        timeout = 15 if kind == "photo" or filesize else 20

    secret = WORKER_TOKEN
    tg_base = os.environ.get("TELEGRAM_API_BASE_URL", "").strip()
    if "/bot" in tg_base:
        secret_part = tg_base.split("/bot")[-1].strip("/")
        if secret_part:
            secret = secret_part

    payload = {
        "secret": secret,
        "token": secret,
        "media_url": media_url,
        "chat_id": chat_id,
        "caption": caption,
        "parse_mode": "HTML",
        "kind": kind,
        "duration": duration,
        "width": width,
        "height": height,
        "thumbnail_url": thumbnail_url,
    }
    if status_msg_id:
        payload["message_id"] = status_msg_id

    try:
        log.info("Triggering Cloudflare Worker cloud-upload for %s (chat=%s, kind=%s)", media_url, chat_id, kind)
        resp = await asyncio.to_thread(
            HTTP_SESSION.post,
            endpoint,
            json=payload,
            headers={"x-gateway-secret": secret},
            timeout=timeout,
        )
        if resp.status_code == 200:
            data = resp.json()
            if data.get("ok"):
                result = data.get("result", {})
                file_id = ""
                if result.get("video"):
                    file_id = result["video"].get("file_id")
                elif result.get("animation"):
                    file_id = result["animation"].get("file_id")
                elif result.get("photo"):
                    file_id = result["photo"][-1].get("file_id")
                log.info("Cloudflare Worker cloud-upload succeeded (file_id=%s)", file_id)
                return {
                    "file_id": file_id,
                    "message_id": result.get("message_id"),
                    "raw": result,
                }
            else:
                log.warning("Cloudflare Worker cloud-upload Telegram error: %s", data.get("description"))
        else:
            log.warning("Cloudflare Worker cloud-upload returned status %d: %s", resp.status_code, resp.text[:300])
    except Exception as e:
        log.warning("Cloudflare Worker cloud-upload failed: %s", e)
    return None


# ---------------------------------------------------------------------------
# Telegram UI & Keyboards
# ---------------------------------------------------------------------------

def get_main_keyboard(user=None) -> InlineKeyboardMarkup:
    keyboard = [
        [
            InlineKeyboardButton("🤖 Model AI Terbaru", callback_data="btn_ai_models"),
            InlineKeyboardButton("ℹ️ Daftar Fitur", callback_data="btn_help_features"),
        ],
    ]
    if is_owner(user):
        keyboard.insert(0, [
            InlineKeyboardButton("🍪 Status Cookies", callback_data="btn_cookie_status"),
            InlineKeyboardButton("📖 Panduan Cookies", callback_data="btn_cookie_guide"),
        ])
        keyboard.append([InlineKeyboardButton("🗑️ Hapus Cookies Saya", callback_data="btn_cookie_clear")])
    return InlineKeyboardMarkup(keyboard)


COOKIES_BY_ADMIN = "🍪 Cookies diurus admin bot. Kamu nggak perlu setting apa-apa, langsung kirim link aja di grup."


async def private_chat_gate(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Runs before every handler: private chat is for the owner only. Groups pass straight through."""
    chat = update.effective_chat
    if chat is None or chat.type != ChatType.PRIVATE or is_owner(update.effective_user):
        return
    if update.message and (update.message.text or "").startswith("/start"):
        context.application.create_task(update.message.reply_text("👋 Bot ini cuma melayani grup yang sudah diizinkan. Kirim link-nya di grup ya."))
    raise ApplicationHandlerStop


# ---------------------------------------------------------------------------
# Telegram Handlers
# ---------------------------------------------------------------------------

async def start_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user_name = update.effective_user.first_name if update.effective_user else "User"
    log.info("Received /start from %s (%s)", user_name, update.effective_chat.id)

    args = context.args or []
    if args and args[0].lower() == "cookies":
        text = (
            "📖 **Cara Mudah Menambahkan Cookies / Sesi Instagram**:\n\n"
            "✨ **Cara 1 (Paling Cepat - Tanpa File .txt)**:\n"
            "1. Buka Instagram di browser PC/Laptop & login.\n"
            "2. Buka **Inspect (F12)** ➔ Tab **Application** (atau Storage) ➔ **Cookies** ➔ `https://www.instagram.com`.\n"
            "3. Copy nilai/value dari **`sessionid`**.\n"
            "4. **Kirim teks `sessionid` tersebut langsung ke chat ini (PM)**!\n\n"
            "📁 **Cara 2 (File .txt)**:\n"
            "1. Pasang ekstensi *'Get cookies.txt LOCALLY'*, download `cookies.txt`, lalu kirim filenya ke sini.\n\n"
            "🔒 *Privasi Aman*: Cookies Anda tersimpan privat & aman. Anda bisa menghapus kapan saja (`/clearcookies`)."
        )
        keyboard = [
            [InlineKeyboardButton("🍪 Cek Status Cookies", callback_data="btn_cookie_status")],
            [InlineKeyboardButton("🔙 Menu Utama", callback_data="btn_main_menu")],
        ]
        await update.effective_message.reply_text(text, parse_mode=ParseMode.MARKDOWN, reply_markup=InlineKeyboardMarkup(keyboard))
        return

    text = (
        f"👋 **Halo, {user_name}!**\n\n"
        "🤖 **tg-relay-bot** siap mengunduh dan mem-post media secara instan & utuh di grup!\n\n"
        "🌐 **Platform Didukung**:\n"
        "• 🎵 **TikTok** (`video`, `photo slide`)\n"
        "• 📸 **Instagram** (`reel`, `post`, `carousel`)\n"
        "• 🎥 **YouTube** (`shorts`, `video hingga 50MB`)\n"
        "• 🤖 **Reddit** (`video`, `animasi GIF`, `gallery`, `post teks`)\n"
        "• 🧵 **Threads** (`post`, `multi-images`)\n"
        "• 🐦 **X / Twitter** (`x.com`)\n"
        "• 📘 **Facebook** (`video`, `reels`, `photo`, `album`)\n\n"
        "👇 **Gunakan tombol di bawah untuk melihat menu dan panduan:**"
    )
    await update.effective_message.reply_text(text, parse_mode=ParseMode.MARKDOWN, reply_markup=get_main_keyboard(update.effective_user))


async def allow_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Allow a group to use the bot (Owner @ThisIsTag only)."""
    message = update.effective_message
    user = update.effective_user
    if not message or not user or not is_owner(user):
        return

    target_chat_id = None
    target_chat_title = None

    if context.args:
        try:
            target_chat_id = int(context.args[0])
            target_chat_title = f"Chat {target_chat_id}"
        except ValueError:
            return
    else:
        if message.chat.type == ChatType.PRIVATE:
            return
        target_chat_id = message.chat.id
        target_chat_title = message.chat.title or f"Group {target_chat_id}"

    add_allowed_chat(target_chat_id, target_chat_title, f"@{user.username}" if user.username else str(user.id))
    log.info("Group '%s' (%s) allowed by owner @%s (%s)", target_chat_title, target_chat_id, user.username, user.id)
    await message.reply_text(
        f"✅ **Grup Berhasil Diizinkan!**\n\n"
        f"📛 **Nama**: `{target_chat_title}`\n"
        f"🆔 **Chat ID**: `{target_chat_id}`\n\n"
        f"Bot sekarang aktif dan siap melayani grup ini! 🚀",
        parse_mode=ParseMode.MARKDOWN
    )


async def disallow_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Disallow/revoke a group from using the bot (Owner @ThisIsTag only)."""
    message = update.effective_message
    user = update.effective_user
    if not message or not user or not is_owner(user):
        return

    target_chat_id = None
    if context.args:
        try:
            target_chat_id = int(context.args[0])
        except ValueError:
            return
    else:
        if message.chat.type == ChatType.PRIVATE:
            return
        target_chat_id = message.chat.id

    remove_allowed_chat(target_chat_id)
    log.info("Group %s disallowed by owner @%s", target_chat_id, user.username)
    await message.reply_text(
        f"🚫 **Izin Grup Dinonaktifkan!**\n\n"
        f"🆔 **Chat ID**: `{target_chat_id}`\n\n"
        f"Bot tidak akan lagi merespon pesan/link di grup ini.",
        parse_mode=ParseMode.MARKDOWN
    )


async def groups_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """List all allowed groups (Owner @ThisIsTag only)."""
    message = update.effective_message
    user = update.effective_user
    if not message or not user or not is_owner(user):
        return

    rows = get_all_allowed_chats()
    if not rows:
        await message.reply_text(
            "📋 **Daftar Grup yang Diizinkan**:\n\n"
            "*(Belum ada grup yang diizinkan. Ketik `/allow` di dalam grup untuk mengizinkan)*",
            parse_mode=ParseMode.MARKDOWN
        )
        return

    lines = ["📋 **Daftar Grup yang Diizinkan**:\n"]
    for idx, (cid, title, by, at) in enumerate(rows, 1):
        time_str = time.strftime("%d/%m/%Y %H:%M", time.localtime(at))
        lines.append(f"{idx}. **{title}**\n   🆔 `{cid}`\n   👤 Ditambahkan oleh: {by} ({time_str})\n")

    lines.append("💡 *Gunakan `/disallow <chat_id>` untuk mencabut izin grup.*")
    await message.reply_text("\n".join(lines), parse_mode=ParseMode.MARKDOWN)


async def ping_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    message = update.effective_message
    if not message:
        return
    if message.chat.type != ChatType.PRIVATE and not is_chat_allowed(message.chat.id, message.chat.type):
        return
    log.info("Received /ping from %s", update.effective_chat.id)
    cache_count = 0
    try:
        row = DB.execute("SELECT COUNT(*) FROM cache").fetchone()
        if row:
            cache_count = row[0]
    except Exception:
        pass
    await message.reply_text(
        f"🏓 Pong! Bot aktif dan siap melayani.\n\n"
        f"📦 Total Cache Aktif: {cache_count:,} media\n"
        f"🧹 Auto-Purge: Otomatis dibersihkan jika > {CACHE_RETENTION_DAYS} hari (2 bulan)"
    )


async def purge_cache_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    message = update.effective_message
    user = update.effective_user
    if not message or not is_owner(user):
        return
    if message.chat.type != ChatType.PRIVATE:
        await message.reply_text("🔒 Perintah `/purgecache` hanya dapat digunakan di Private Message (DM) bot.", parse_mode=ParseMode.MARKDOWN)
        return

    days_to_purge = CACHE_RETENTION_DAYS
    if context.args:
        arg = context.args[0].lower().strip()
        if arg == "all":
            days_to_purge = 0
        elif arg.isdigit():
            days_to_purge = int(arg)

    deleted = await asyncio.to_thread(purge_old_cache, days_to_purge)
    cleaned = await asyncio.to_thread(clean_orphan_temp_files)
    row = DB.execute("SELECT COUNT(*) FROM cache").fetchone()
    remaining = row[0] if row else 0

    dur_text = "semua cache" if days_to_purge == 0 else f"> {days_to_purge} hari"
    await message.reply_text(
        f"🧹 **Pembersihan Cache Selesai!**\n\n"
        f"🗑️ Dihapus: {deleted:,} item cache ({dur_text})\n"
        f"📁 File temp dibersihkan: {cleaned}\n"
        f"📦 Sisa cache aktif: {remaining:,} media",
        parse_mode=ParseMode.MARKDOWN,
    )


def render_cookie_menu(user_id: int) -> tuple[str, InlineKeyboardMarkup]:
    status = get_user_cookie_status(user_id)
    if not status["has_own"]:
        text = (
            "🍪 **Pengaturan & Status Cookies Instagram**:\n\n"
            "❌ **Status**: Belum ada cookies yang tersimpan.\n\n"
            "💡 *Cara Pasang*: Kirimkan file `cookies.txt` (atau teks `sessionid`) ke DM bot ini untuk mengaktifkan mode hybrid."
        )
        keyboard = [
            [InlineKeyboardButton("📖 Panduan Pasang", callback_data="btn_cookie_guide")],
            [InlineKeyboardButton("🔙 Menu Utama", callback_data="btn_main_menu")],
        ]
    else:
        if status["is_enabled"]:
            status_text = "🟢 **AKTIF (Hybrid Mode)**\n*(Cookies hanya dipakai sebagai fallback jika jalur publik gagal)*"
            toggle_btn = InlineKeyboardButton("⏸️ Jeda Penggunaan (Pause Cookies)", callback_data="btn_cookie_toggle")
        else:
            status_text = "⏸️ **DIJEDA (Zero-Cookies Mode)**\n*(Bot 100% tidak memakai cookies Anda sama sekali)*"
            toggle_btn = InlineKeyboardButton("▶️ Aktifkan Kembali (Resume Cookies)", callback_data="btn_cookie_toggle")

        text = (
            f"🍪 **Pengaturan & Status Cookies Instagram**:\n\n"
            f"📊 **Status**: {status_text}\n"
            f"📅 **Terakhir Diperbarui**: {status['updated_at']}\n\n"
            f"💡 *Kontrol Fleksibel*: Anda bebas menjeda (pause) atau mengaktifkan kembali cookies kapan saja dengan tombol di bawah."
        )
        keyboard = [
            [toggle_btn],
            [
                InlineKeyboardButton("🔄 Refresh Status", callback_data="btn_cookie_status"),
                InlineKeyboardButton("🗑️ Hapus Cookies", callback_data="btn_cookie_clear"),
            ],
            [InlineKeyboardButton("🔙 Menu Utama", callback_data="btn_main_menu")],
        ]
    return text, InlineKeyboardMarkup(keyboard)


async def cookies_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user = update.effective_user
    if not user:
        return
    if not is_owner(user):
        await update.effective_message.reply_text(COOKIES_BY_ADMIN)
        return
    text, reply_markup = render_cookie_menu(user.id)
    await update.effective_message.reply_text(text, parse_mode=ParseMode.MARKDOWN, reply_markup=reply_markup)


async def pause_cookies_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user = update.effective_user
    if not user:
        return
    status = get_user_cookie_status(user.id)
    if not status["has_own"]:
        await update.effective_message.reply_text("ℹ️ Anda belum memiliki cookies yang tersimpan.")
        return
    DB.execute("UPDATE user_cookies SET is_enabled = 0 WHERE user_id = ?", (user.id,))
    DB.commit()
    rebuild_active_cookies_pool()
    await update.effective_message.reply_text("⏸️ **Penggunaan Cookies Berhasil Dijeda (Paused)!**\n\nBot sekarang berjalan dalam **Zero-Cookies Mode** (tidak memakai cookies Anda sama sekali).", parse_mode=ParseMode.MARKDOWN)


async def resume_cookies_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user = update.effective_user
    if not user:
        return
    status = get_user_cookie_status(user.id)
    if not status["has_own"]:
        await update.effective_message.reply_text("ℹ️ Anda belum memiliki cookies yang tersimpan.")
        return
    DB.execute("UPDATE user_cookies SET is_enabled = 1 WHERE user_id = ?", (user.id,))
    DB.commit()
    rebuild_active_cookies_pool()
    await update.effective_message.reply_text("▶️ **Penggunaan Cookies Berhasil Diaktifkan Kembali (Active)!**\n\nBot sekarang berjalan dalam **Hybrid Mode** (cookies hanya dipakai saat jalur publik gagal).", parse_mode=ParseMode.MARKDOWN)


async def clear_cookies_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    user = update.effective_user
    if not user:
        return

    deleted = delete_user_cookies(user.id)
    if deleted:
        await update.effective_message.reply_text(
            "🗑️ **Cookies milik Anda berhasil dihapus.**",
            parse_mode=ParseMode.MARKDOWN,
        )
    else:
        await update.effective_message.reply_text(
            "ℹ️ Anda belum memiliki cookies yang tersimpan di bot ini.",
            parse_mode=ParseMode.MARKDOWN,
        )


# ---------------------------------------------------------------------------
# AI Model Watcher (Google Gemini, Anthropic Claude, OpenAI ChatGPT)
# ---------------------------------------------------------------------------

def fetch_ai_models_sync() -> list[dict]:
    """Fetch latest AI models for Google Gemini, Anthropic Claude, and OpenAI via OpenRouter public API."""
    try:
        url = "https://openrouter.ai/api/v1/models"
        resp = HTTP_SESSION.get(url, headers={"User-Agent": "Mozilla/5.0"}, timeout=25)
        if resp.status_code != 200:
            log.warning("OpenRouter models API returned status %d", resp.status_code)
            return []
        data = resp.json().get("data", [])

        provider_map = {
            "google/": "Google Gemini",
            "anthropic/": "Anthropic Claude",
            "openai/": "OpenAI (ChatGPT)",
        }

        results = []
        for m in data:
            mid = m.get("id", "")
            # Skip OpenRouter routing/tier variants (:free, :batch, :extended, :thinking, :beta, :exacto, :online, :nitro, :floor)
            if ":" in mid:
                continue
            for prefix, prov_name in provider_map.items():
                if mid.startswith(prefix):
                    arch = m.get("architecture") or {}
                    top_prov = m.get("top_provider") or {}
                    results.append({
                        "id": mid,
                        "canonical_slug": m.get("canonical_slug") or "",
                        "alias_target": m.get("alias_target"),
                        "provider": prov_name,
                        "name": m.get("name") or mid,
                        "context_length": m.get("context_length"),
                        "max_completion_tokens": top_prov.get("max_completion_tokens"),
                        "modality": arch.get("modality") or "",
                        "pricing": m.get("pricing") or {},
                        "description": m.get("description") or "",
                        "created_timestamp": m.get("created") or 0,
                    })
                    break
        return results
    except Exception as e:
        log.warning("fetch_ai_models_sync error: %s", e)
        return []


def fetch_openrouter_full_description_sync(model_id: str, fallback: str = "") -> str:
    """Fetch untruncated model description from OpenRouter model page JSON-LD.

    OpenRouter's /api/v1/models endpoint hard-truncates descriptions around ~190-205 chars
    ending in '...'. The model page itself exposes the full description in SoftwareApplication
    JSON-LD. Only called for genuinely new models so regular polling stays lightweight.
    """
    fallback = (fallback or "").strip()
    if not model_id:
        return fallback
    try:
        url = f"https://openrouter.ai/{model_id}"
        resp = HTTP_SESSION.get(
            url,
            headers={"User-Agent": "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36"},
            timeout=15,
        )
        if resp.status_code != 200:
            log.warning("OpenRouter model page %s returned status %d", model_id, resp.status_code)
            return fallback
        for blk in re.findall(r'<script[^>]+type="application/ld\+json"[^>]*>(.*?)</script>', resp.text, re.S):
            try:
                obj = json.loads(html.unescape(blk))
            except Exception:
                continue
            items = obj if isinstance(obj, list) else [obj]
            for item in items:
                if isinstance(item, dict) and item.get("@type") == "SoftwareApplication":
                    full_desc = (item.get("description") or "").strip()
                    if full_desc and len(full_desc) >= len(fallback.rstrip(".")):
                        return full_desc
    except Exception as e:
        log.warning("fetch_openrouter_full_description_sync error for %s: %s", model_id, e)
    return fallback


def is_genuinely_new_ai_model(model: dict, now: float, known_ids: set[str]) -> tuple[bool, str]:
    """Verify that an unseen OpenRouter catalog entry is genuinely newly released, not an old backfill, dated snapshot, or alias."""
    mid = model.get("id") or ""
    if model.get("alias_target"):
        return False, "explicit alias_target"

    created_ts = int(model.get("created_timestamp") or 0)
    if created_ts <= 0:
        return False, "missing created_timestamp"

    age_days = (now - created_ts) / 86400.0
    if age_days > AI_NEW_MODEL_MAX_AGE_DAYS:
        return False, f"stale release age={age_days:.1f}d"

    base_id = re.sub(r"-(?:20\d{2}-\d{2}-\d{2}|20\d{6}|\d{4})$", "", mid)
    if base_id != mid and base_id in known_ids:
        return False, f"dated snapshot of known model {base_id}"

    canonical_slug = (model.get("canonical_slug") or "").strip()
    if canonical_slug and canonical_slug != mid and canonical_slug in known_ids:
        return False, f"canonical alias of known model {canonical_slug}"

    desc_low = (model.get("description") or "").lower()
    if "is the same model as" in desc_low:
        return False, "explicit alias description"

    return True, "ok"


def sync_and_detect_new_ai_models() -> tuple[list[dict], bool]:
    """
    Sync models with SQLite database.
    Returns: (newly_discovered_models, is_initial_seed)
    """
    latest_models = fetch_ai_models_sync()
    if not latest_models:
        return [], False

    with DB_LOCK:
        cursor = DB.cursor()
        known_ids = {r[0] for r in cursor.execute("SELECT id FROM known_ai_models").fetchall()}
        is_initial_seed = (len(known_ids) == 0)

        new_models = []
        now = time.time()
        for m in latest_models:
            mid = m["id"]
            if mid not in known_ids:
                cursor.execute(
                    """INSERT OR IGNORE INTO known_ai_models 
                       (id, provider, name, context_length, description, created_timestamp, discovered_at)
                       VALUES (?, ?, ?, ?, ?, ?, ?)""",
                    (mid, m["provider"], m["name"], m["context_length"], m["description"], m["created_timestamp"], now)
                )
                if not is_initial_seed:
                    is_new, reason = is_genuinely_new_ai_model(m, now, known_ids)
                    if is_new:
                        new_models.append(m)
                    else:
                        log.info("AI Model Watcher: recorded %s without alerting (%s)", mid, reason)
                known_ids.add(mid)
        DB.commit()

    # Enrich genuinely new models with full untruncated descriptions outside DB_LOCK
    if new_models:
        updated_descs = []
        for m in new_models:
            api_desc = (m.get("description") or "").strip()
            full_desc = fetch_openrouter_full_description_sync(m["id"], fallback=api_desc)
            if full_desc and full_desc != api_desc:
                m["description"] = full_desc
                updated_descs.append((full_desc, m["id"]))
        if updated_descs:
            with DB_LOCK:
                DB.executemany("UPDATE known_ai_models SET description = ? WHERE id = ?", updated_descs)
                DB.commit()

    return new_models, is_initial_seed


def format_ai_pricing(pricing: dict) -> str:
    if not isinstance(pricing, dict) or not pricing:
        return ""
    try:
        prompt = float(pricing.get("prompt") or 0)
        completion = float(pricing.get("completion") or 0)
        req_price = float(pricing.get("request") or 0)
    except (TypeError, ValueError):
        return ""
    if prompt > 0 or completion > 0:
        return f"${prompt * 1_000_000:g}/1M in • ${completion * 1_000_000:g}/1M out"
    if req_price > 0:
        return f"${req_price:g}/request"
    return ""


def _truncate_clean(text: str, max_len: int) -> str:
    """Truncate text at a sentence or word boundary without cutting words in half."""
    if len(text) <= max_len:
        return text
    chunk = text[:max_len]
    # Prefer ending at a sentence boundary if reasonably close to the limit
    sent_idx = max(chunk.rfind(". "), chunk.rfind("! "), chunk.rfind("? "))
    if sent_idx >= int(max_len * 0.6):
        return chunk[:sent_idx + 1].strip()
    word_idx = chunk.rfind(" ")
    if word_idx > 0:
        return chunk[:word_idx].rstrip(" ,;:") + "…"
    return chunk.rstrip() + "…"


def format_ai_description_html(desc: str, max_len: int = 2500) -> str:
    """Safely render description as Telegram HTML, converting Markdown links and avoiding mid-word cutoff."""
    desc = _truncate_clean((desc or "").strip(), max_len)
    if not desc:
        return ""
    link_re = re.compile(r"\[([^\]]+)\]\((https?://[^\s)]+)\)")
    parts = []
    pos = 0
    for match in link_re.finditer(desc):
        if match.start() > pos:
            parts.append(html.escape(desc[pos:match.start()]))
        label = html.escape(match.group(1))
        url = html.escape(match.group(2), quote=True)
        parts.append(f'<a href="{url}">{label}</a>')
        pos = match.end()
    if pos < len(desc):
        parts.append(html.escape(desc[pos:]))
    return "".join(parts)


def format_new_model_alert(model: dict) -> str:
    prov_icon = "🟢" if "Google" in model["provider"] else ("🟣" if "Claude" in model["provider"] else "🔵")
    ctx = f"{model['context_length']:,} tokens" if model.get("context_length") else "N/A"
    max_out = model.get("max_completion_tokens")
    max_out_line = f"\n📤 <b>Max Output:</b> <code>{max_out:,} tokens</code>" if max_out else ""
    modality = (model.get("modality") or "").strip()
    modality_line = f"\n🔀 <b>Modality:</b> <code>{html.escape(modality)}</code>" if modality else ""
    pricing_str = format_ai_pricing(model.get("pricing") or {})
    pricing_line = f"\n💵 <b>Harga:</b> <code>{html.escape(pricing_str)}</code>" if pricing_str else ""

    created_ts = int(model.get("created_timestamp") or 0)
    date_line = ""
    if created_ts > 0:
        rel_date = time.strftime("%d %b %Y", time.localtime(created_ts))
        date_line = f"\n📅 <b>Dirilis:</b> <code>{html.escape(rel_date)}</code>"

    model_url = f"https://openrouter.ai/{html.escape(model['id'], quote=True)}"
    msg = (
        f"🚨 <b>MODEL AI BARU TERDETEKSI!</b>\n\n"
        f"{prov_icon} <b>Provider:</b> {html.escape(model['provider'])}\n"
        f"🏷️ <b>Model:</b> {html.escape(model['name'])}\n"
        f"🆔 <code>{html.escape(model['id'])}</code>\n"
        f"🧠 <b>Context Window:</b> <code>{ctx}</code>"
        f"{max_out_line}{modality_line}{pricing_line}{date_line}"
    )

    desc_html = format_ai_description_html(model.get("description") or "")
    if desc_html:
        msg += f"\n\n📝 <i>{desc_html}</i>"
    msg += f'\n\n🔗 <a href="{model_url}">Detail di OpenRouter</a>'
    return msg


async def build_aimodels_text() -> str:
    latest_models = await asyncio.to_thread(fetch_ai_models_sync)
    if not latest_models:
        return "⚠️ Gagal mengambil data model AI. Silakan coba lagi nanti."

    grouped = {"Google Gemini": [], "Anthropic Claude": [], "OpenAI (ChatGPT)": []}
    for m in latest_models:
        prov = m.get("provider")
        if prov in grouped:
            grouped[prov].append(m)

    for k in grouped:
        grouped[k].sort(key=lambda x: x.get("created_timestamp", 0), reverse=True)

    msg_parts = ["🤖 <b>Model AI Terbaru (Gemini, Claude, ChatGPT):</b>\n"]
    icons = {"Google Gemini": "🟢", "Anthropic Claude": "🟣", "OpenAI (ChatGPT)": "🔵"}

    for prov, mlist in grouped.items():
        icon = icons.get(prov, "▫️")
        msg_parts.append(f"{icon} <b>{prov}:</b>")
        for m in mlist[:3]:
            name = m.get("name") or m.get("id")
            mid = m.get("id")
            c_len = m.get("context_length")
            ctx_str = f" • <i>{c_len:,} ctx</i>" if c_len else ""
            c_time = m.get("created_timestamp")
            if c_time:
                t_str = time.strftime("%d %b %Y", time.localtime(c_time))
                time_str = f" ({t_str})"
            else:
                time_str = ""
            msg_parts.append(f"• <b>{html.escape(name)}</b>{ctx_str}{time_str}\n  <code>{html.escape(mid)}</code>")
        msg_parts.append("")

    msg_parts.append("ℹ️ <i>Bot memonitor rilis model baru Gemini, Claude & ChatGPT secara otomatis.</i>")
    return "\n".join(msg_parts)


async def ai_model_watcher_task(bot):
    """Background task to periodically monitor new releases for Gemini, Claude, and ChatGPT."""
    log.info("Starting AI Model Watcher background task (interval: %ds)...", AI_CHECK_INTERVAL_SECONDS)
    await asyncio.sleep(10.0)

    while True:
        try:
            new_models, is_seed = await asyncio.to_thread(sync_and_detect_new_ai_models)
            if is_seed:
                log.info("AI Model Watcher: Initial database seed complete.")
            elif new_models:
                log.info("AI Model Watcher: %d new model(s) detected!", len(new_models))
                with DB_LOCK:
                    chats = [r[0] for r in DB.execute("SELECT chat_id FROM allowed_chats").fetchall()]

                for m in new_models:
                    text = format_new_model_alert(m)
                    for cid in chats:
                        try:
                            await bot.send_message(
                                chat_id=cid,
                                text=text,
                                parse_mode=ParseMode.HTML,
                                **get_no_preview_kwargs(),
                            )
                            await asyncio.sleep(0.5)
                        except Exception as e_send:
                            log.warning("Failed to send AI model alert to %s: %s", cid, e_send)
        except asyncio.CancelledError:
            break
        except Exception as e:
            log.warning("AI Model Watcher loop error: %s", e)

        await asyncio.sleep(AI_CHECK_INTERVAL_SECONDS)


async def aimodels_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Show the latest models for Gemini, Claude, and ChatGPT."""
    message = update.effective_message
    if not message:
        return
    if message.chat.type != ChatType.PRIVATE and not is_chat_allowed(message.chat.id, message.chat.type):
        return

    status_msg = await message.reply_text("🔍 Mengambil data model AI terbaru...")
    text = await build_aimodels_text()
    keyboard = [
        [InlineKeyboardButton("🔄 Refresh Model", callback_data="btn_ai_models")],
    ]
    await status_msg.edit_text(text, parse_mode=ParseMode.HTML, reply_markup=InlineKeyboardMarkup(keyboard))


async def checkai_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Manually trigger immediate AI model check."""
    message = update.effective_message
    if not message:
        return
    if message.chat.type != ChatType.PRIVATE and not is_chat_allowed(message.chat.id, message.chat.type):
        return

    status_msg = await message.reply_text("🔄 Memeriksa update model baru untuk Gemini, Claude, & ChatGPT...")

    new_models, is_seed = await asyncio.to_thread(sync_and_detect_new_ai_models)
    if is_seed:
        await status_msg.edit_text("✅ Inisialisasi database model AI selesai (semua model saat ini tersimpan).")
    elif new_models:
        await status_msg.edit_text(f"🚨 Ditemukan <b>{len(new_models)}</b> model AI baru!", parse_mode=ParseMode.HTML)
        for m in new_models:
            alert_text = format_new_model_alert(m)
            await message.reply_text(
                alert_text,
                parse_mode=ParseMode.HTML,
                **get_no_preview_kwargs(),
            )
    else:
        await status_msg.edit_text("✅ Belum ada model AI baru yang dirilis. Semua model Gemini, Claude, dan ChatGPT sudah up-to-date!")


async def handle_callback_query(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    data = query.data
    user = query.from_user
    if data.startswith("btn_cookie") and data != "btn_cookie_clear" and not is_owner(user):
        await query.answer(COOKIES_BY_ADMIN, show_alert=True)
        return
    if data.startswith("orig:"):
        await send_original_photo(query, data.split(":", 1)[1], context.bot)
        return
    if data.startswith("alb:"):
        await open_album_picker(query, context.bot)
        return
    if data.startswith("pick:"):
        await handle_picker_button(query, context.bot)
        return
    if data.startswith("hd:"):
        await send_hd_video(query, data.split(":", 1)[1], context.bot)
        return
    if data.startswith(("yt_aud:", "yt_vid:")):
        choice, token = data.split(":", 1)
        session = PENDING_YOUTUBE_MUSIC.pop(token, None)
        if not session:
            await query.answer("Pilihannya sudah dipakai atau kedaluwarsa. Kirim ulang link-nya ya.", show_alert=True)
            return
        spawn(query.answer())
        if choice == "yt_aud":
            await send_youtube_music(session, query.message, context)
        else:
            spawn(_delete_quietly(query.message))
            await process_link(session["video_url"], session["message"], context, info_task=session["info_task"])
        return
    await query.answer()

    if data == "btn_main_menu":
        user_name = user.first_name if user else "User"
        text = (
            f"👋 **Halo, {user_name}!**\n\n"
            "🤖 **tg-relay-bot** siap mengunduh dan mem-post media secara instan & utuh di grup!\n\n"
            "🌐 **Platform Didukung**:\n"
            "• 🎵 **TikTok** (`video`, `photo slide`)\n"
            "• 📸 **Instagram** (`reel`, `post`, `carousel`)\n"
            "• 🎥 **YouTube** (`shorts`, `video hingga 50MB`)\n"
            "• 🤖 **Reddit** (`video`, `animasi GIF`, `gallery`, `post teks`)\n"
            "• 🧵 **Threads** (`post`, `multi-images`)\n"
            "• 🐦 **X / Twitter** (`x.com`)\n"
            "• 📘 **Facebook** (`video`, `reels`, `photo`, `album`)\n\n"
            "👇 **Gunakan tombol di bawah untuk navigasi cepat:**"
        )
        await query.edit_message_text(text, parse_mode=ParseMode.MARKDOWN, reply_markup=get_main_keyboard(user))

    elif data == "btn_cookie_status":
        text, reply_markup = render_cookie_menu(user.id)
        await query.edit_message_text(text, parse_mode=ParseMode.MARKDOWN, reply_markup=reply_markup)

    elif data == "btn_cookie_toggle":
        toggle_user_cookies(user.id)
        text, reply_markup = render_cookie_menu(user.id)
        await query.edit_message_text(text, parse_mode=ParseMode.MARKDOWN, reply_markup=reply_markup)

    elif data == "btn_cookie_guide":
        text = (
            "📖 **Cara Mudah Menambahkan Cookies / Sesi Instagram**:\n\n"
            "✨ **Cara 1 (Paling Cepat - Tanpa File .txt)**:\n"
            "1. Buka Instagram di browser PC/Laptop & login.\n"
            "2. Buka **Inspect (F12)** ➔ Tab **Application** (atau Storage) ➔ **Cookies** ➔ `https://www.instagram.com`.\n"
            "3. Copy nilai/value dari **`sessionid`**.\n"
            "4. **Kirim teks `sessionid` tersebut langsung ke chat ini (PM)**!\n\n"
            "📁 **Cara 2 (File .txt)**:\n"
            "1. Pasang ekstensi *'Get cookies.txt LOCALLY'*, download `cookies.txt`, lalu kirim filenya ke sini.\n\n"
            "🔒 *Privasi Aman*: Cookies Anda tersimpan privat & aman. Anda bisa menghapus kapan saja (`/clearcookies`)."
        )
        keyboard = [
            [InlineKeyboardButton("🍪 Cek Status Cookies", callback_data="btn_cookie_status")],
            [InlineKeyboardButton("🔙 Menu Utama", callback_data="btn_main_menu")],
        ]
        await query.edit_message_text(text, parse_mode=ParseMode.MARKDOWN, reply_markup=InlineKeyboardMarkup(keyboard))

    elif data == "btn_cookie_clear":
        deleted = delete_user_cookies(user.id)
        if deleted:
            text = "🗑️ **Cookies Anda Berhasil Dihapus!**"
        else:
            text = "ℹ️ Anda belum memiliki cookies yang tersimpan di bot ini."
        keyboard = [
            [InlineKeyboardButton("🍪 Cek Status Cookies", callback_data="btn_cookie_status")],
            [InlineKeyboardButton("🔙 Menu Utama", callback_data="btn_main_menu")],
        ]
        await query.edit_message_text(text, parse_mode=ParseMode.MARKDOWN, reply_markup=InlineKeyboardMarkup(keyboard))

    elif data == "btn_ai_models":
        text = await build_aimodels_text()
        keyboard = [
            [InlineKeyboardButton("🔄 Refresh Model", callback_data="btn_ai_models")],
            [InlineKeyboardButton("🔙 Menu Utama", callback_data="btn_main_menu")],
        ]
        await query.edit_message_text(text, parse_mode=ParseMode.HTML, reply_markup=InlineKeyboardMarkup(keyboard))

    elif data == "btn_help_features":
        text = (
            "ℹ️ **Daftar Fitur & Perintah Bot**:\n\n"
            "🤖 **Fitur AI Model Watcher**:\n"
            "• `/aimodels` - Daftar rilis model AI terbaru (Gemini, Claude, ChatGPT)\n"
            "• `/checkai` - Cek update rilis model AI baru saat ini juga\n\n"
            "🚀 **Kirimkan Link Media di Grup**:\n"
            "• **TikTok**: Video tanpa watermark & Photo Slides (+ opsi Video/Musik).\n"
            "• **Reddit**: Video utuh, GIF, gallery, post teks.\n"
            "• **Instagram**: Video Reels, single/carousel foto resolusi asli (+ opsi Video/Musik jika berlagu).\n"
            "• **Facebook**: Video, Reels, foto tunggal, & album foto.\n"
            "• **Threads**: Postingan teks (link penuh), foto, video, & album.\n"
            "• **X / Twitter**: Postingan video & foto instan.\n\n"
            "⌨️ **Perintah Bot Lainnya**:\n"
            "• `/start` - Menu utama & navigasi\n"
            "• `/cookies` - Cek status cookies Anda\n"
            "• `/clearcookies` - Hapus cookies milik Anda\n"
            "• `/ping` - Cek status bot"
        )
        keyboard = [
            [InlineKeyboardButton("🔙 Menu Utama", callback_data="btn_main_menu")],
        ]
        await query.edit_message_text(text, parse_mode=ParseMode.MARKDOWN, reply_markup=InlineKeyboardMarkup(keyboard))

    elif data.startswith("dl_mp3:"):
        token = data.split(":", 1)[1]
        session = PENDING_AUDIO_DOWNLOADS.pop(token, None)
        if not session:
            try:
                await query.edit_message_text("⏳ Sesi konfirmasi sudah kedaluwarsa atau sudah diproses.", reply_markup=None)
            except Exception:
                pass
            return

        try:
            await query.edit_message_text("⏳ Sedang mengunduh dan mengekstrak audio MP3...", reply_markup=None)
        except Exception:
            pass

        asyncio.create_task(
            execute_pending_audio_download(
                session=session,
                bot=context.bot,
                status_msg=query.message,
            )
        )

    elif data.startswith("dl_cancel:"):
        token = data.split(":", 1)[1]
        session = PENDING_AUDIO_DOWNLOADS.pop(token, None)
        size_str = ""
        if session and session.get("detected_size_mb"):
            size_str = f" (~{int(session['detected_size_mb'])} MB)"
        try:
            await query.edit_message_text(
                f"❌ <b>Pengunduhan dibatalkan.</b>\n\nUkuran video{size_str} melebihi batas 50 MB Telegram.",
                parse_mode=ParseMode.HTML,
                reply_markup=None,
            )
            async def _delayed_delete_cancel(msg_obj):
                await asyncio.sleep(5)
                try:
                    await msg_obj.delete()
                except Exception:
                    pass
            asyncio.create_task(_delayed_delete_cancel(query.message))
        except Exception:
            try:
                await query.message.delete()
            except Exception:
                pass

    elif data.startswith("pv_vid:"):
        token = data.split(":", 1)[1]
        session = PENDING_PHOTO_VIDEO_CONVERSIONS.pop(token, None)
        if not session:
            try:
                await query.edit_message_text("⏳ Sesi konfirmasi sudah kedaluwarsa atau sudah diproses.", reply_markup=None)
            except Exception:
                pass
            return

        try:
            await query.edit_message_text("⏳ Sedang menggabungkan foto & musik menjadi video MP4...", reply_markup=None)
        except Exception:
            pass

        asyncio.create_task(
            execute_photo_music_video(
                session=session,
                bot=context.bot,
                status_msg=query.message,
            )
        )

    elif data.startswith("pv_aud:"):
        token = data.split(":", 1)[1]
        session = PENDING_PHOTO_VIDEO_CONVERSIONS.pop(token, None)
        if not session:
            try:
                await query.edit_message_text("⏳ Sesi konfirmasi sudah kedaluwarsa atau sudah diproses.", reply_markup=None)
            except Exception:
                pass
            return

        try:
            await query.edit_message_text("⏳ Sedang menyiapkan audio MP3...", reply_markup=None)
        except Exception:
            pass

        asyncio.create_task(
            execute_photo_music_audio(
                session=session,
                bot=context.bot,
                status_msg=query.message,
            )
        )

    elif data.startswith("pv_no:"):
        token = data.split(":", 1)[1]
        PENDING_PHOTO_VIDEO_CONVERSIONS.pop(token, None)
        try:
            await query.edit_message_text("❌ Dibatalkan.", reply_markup=None)
            async def _delayed_delete_pv(msg_obj):
                await asyncio.sleep(5)
                try:
                    await msg_obj.delete()
                except Exception:
                    pass
            asyncio.create_task(_delayed_delete_pv(query.message))
        except Exception:
            try:
                await query.message.delete()
            except Exception:
                pass


async def handle_document(update: Update, context: ContextTypes.DEFAULT_TYPE):
    message = update.effective_message
    if not message or not message.document:
        return

    if message.chat.type != ChatType.PRIVATE:
        return

    doc = message.document
    filename = (doc.file_name or "").lower()
    if not (filename.endswith(".txt") or "cookie" in filename):
        return

    user = message.from_user
    log.info("Receiving cookie document '%s' from user %s (%s)", doc.file_name, user.id, user.username)
    status_msg = await message.reply_text("⏳ Sedang memverifikasi dan menguji cookies Anda...")

    try:
        tg_file = await context.bot.get_file(doc.file_id)
        buf = io.BytesIO()
        await tg_file.download_to_memory(buf)
        raw_text = buf.getvalue().decode("utf-8", errors="replace")

        is_valid = await asyncio.to_thread(test_and_save_user_cookies, user.id, user.username or user.first_name, raw_text)
        if is_valid:
            keyboard = [
                [InlineKeyboardButton("🍪 Cek Status Cookies", callback_data="btn_cookie_status")],
                [InlineKeyboardButton("🗑️ Hapus Cookies Saya", callback_data="btn_cookie_clear")],
            ]
            await status_msg.edit_text(
                "✅ **Cookies Instagram Anda Berhasil Disimpan & Aktif!**\n\n"
                "🎉 Terima kasih! Cookies Anda sekarang aktif dan dapat digunakan untuk membuka konten yang tidak untuk publik.\n\n"
                "🔒 *Privasi Terjamin*: Pengguna lain tidak dapat melihat atau menghapus cookies milik Anda.",
                parse_mode=ParseMode.MARKDOWN,
                reply_markup=InlineKeyboardMarkup(keyboard),
            )
        else:
            await status_msg.edit_text(
                "⚠️ **Maaf, cookies tidak dapat digunakan.**\n\n"
                "Instagram menolak sesi ini (kemungkinan sesi sudah kedaluwarsa atau terkena pembatasan IP). "
                "Bot akan tetap berjalan normal untuk semua konten publik!",
                parse_mode=ParseMode.MARKDOWN,
            )
    except Exception as e:
        log.warning("Error processing cookie document: %s", e)
        await status_msg.edit_text("⚠️ Maaf, terjadi kesalahan saat membaca file cookies.")


async def handle_message(update: Update, context: ContextTypes.DEFAULT_TYPE):
    message = update.effective_message
    if not message:
        return
    text = (message.text or message.caption or "").strip()
    user = message.from_user
    user_info = user.username or user.first_name or "Unknown" if user else "Unknown"
    is_private = message.chat.type == ChatType.PRIVATE
    chat_info = f"Chat: {message.chat.title or message.chat.type} ({message.chat.id})"

    # 1. Handling in Private Chat (DM) — Cookies / Settings ONLY
    if is_private:
        parsed = parse_cookie_input(text)
        if parsed and ("sessionid" in parsed or "# Netscape HTTP Cookie File" in parsed):
            log.info("Detected cookie/sessionid text in PM from user %s (%s)", user.id, user_info)
            status_msg = await message.reply_text("⏳ Sedang memverifikasi dan menguji sesi cookies Anda...")
            is_valid = await asyncio.to_thread(test_and_save_user_cookies, user.id, user_info, text)
            if is_valid:
                keyboard = [
                    [InlineKeyboardButton("🍪 Cek Status Cookies", callback_data="btn_cookie_status")],
                    [InlineKeyboardButton("🗑️ Hapus Cookies Saya", callback_data="btn_cookie_clear")],
                ]
                await status_msg.edit_text(
                    "✅ **Cookies Instagram Anda Berhasil Disimpan & Aktif!**\n\n"
                    "🎉 Terima kasih! Cookies Anda sekarang aktif dan dapat digunakan untuk membuka konten yang tidak untuk publik.\n\n"
                    "🔒 *Privasi Terjamin*: Pengguna lain tidak dapat melihat atau menghapus cookies milik Anda.",
                    parse_mode=ParseMode.MARKDOWN,
                    reply_markup=InlineKeyboardMarkup(keyboard),
                )
            else:
                await status_msg.edit_text(
                    "⚠️ **Maaf, cookies tidak dapat digunakan.**\n\n"
                    "Instagram menolak sesi ini (kemungkinan sesi sudah kedaluwarsa atau terkena pembatasan IP). "
                    "Bot akan tetap berjalan normal untuk semua konten publik!",
                    parse_mode=ParseMode.MARKDOWN,
                )
            return

        # Allow media links in PM / DM
        all_urls = [u.rstrip(".,;:!?)>]\"'") for u in URL_REGEX.findall(text)]
        urls = [u for u in all_urls if looks_supported(u)]
        if urls:
            log.info("Incoming PM media link from %s: %s", user_info, urls)
            await process_links(urls, message, context)
            return

        # Silently ignore casual chat in DM
        log.info("Silently ignoring non-cookie/casual message in PM from %s: %s", user_info, text[:50])
        return

    # 2. Handling in Group / Supergroup
    if not is_chat_allowed(message.chat.id, message.chat.type):
        return



    all_urls = [u.rstrip(".,;:!?)>]\"'") for u in URL_REGEX.findall(text)]
    if not all_urls:
        return

    urls = [u for u in all_urls if looks_supported(u)]
    if not urls:
        return

    # Anti-Spam Rate Limit Check: 1 user can only submit once every 10 seconds
    user_id = user.id if user else 0
    now = time.time()
    last_seen = USER_LAST_SEEN.get(user_id, 0.0)
    if (now - last_seen) < RATE_LIMIT_SECONDS:
        log.info("Rate limit triggered for user %s (%s). Cooldown active: %.1fs left", user_info, user_id, RATE_LIMIT_SECONDS - (now - last_seen))
        return

    USER_LAST_SEEN[user_id] = now
    log.info("Incoming group message from %s | %s: %s", user_info, chat_info, text)

    await process_links(urls, message, context)


async def process_links(urls: list[str], message, context: ContextTypes.DEFAULT_TYPE):
    """Process every distinct post of one message, three at a time."""
    limit = asyncio.Semaphore(3)

    async def _one(url: str):
        async with limit:
            await process_link(url, message, context)

    await asyncio.gather(*(_one(u) for u in {cache_key(u): u for u in reversed(urls)}.values()))


PENDING_AUDIO_DOWNLOADS: dict[str, dict] = {}
PENDING_PHOTO_VIDEO_CONVERSIONS: dict[str, dict] = {}
PENDING_YOUTUBE_MUSIC: dict[str, dict] = {}
YOUTUBE_MUSIC_WAIT = 120  # seconds the music/video buttons stay available


def youtube_music_track(url: str) -> str | None:
    """Return the video ID when the link is one YouTube Music track (not a playlist or artist page)."""
    if (urlparse(url).hostname or "").lower() != "music.youtube.com":
        return None
    site, _, video_id = cache_key(url).partition(":")
    return video_id if site == "youtube" else None


async def fetch_info(url: str) -> dict | None:
    async with PROCESS_LOCK:
        t_extract = time.monotonic()
        info = await asyncio.to_thread(extract_info, url)
        log.info("⏱ ekstraksi %.1fs %s", time.monotonic() - t_extract, url)
        return info


async def prompt_music_or_video(url: str, message):
    """Ask what to send. The link is analysed meanwhile, so nothing is left to wait for after the tap."""
    video_id = youtube_music_track(url)
    session = {
        "url": url,
        "video_url": f"https://www.youtube.com/watch?v={video_id}",
        "audio_key": f"youtube-audio:{video_id}",
        "message": message,
        "info_task": None,
    }
    if not (cache_get(session["audio_key"]) and cache_get(session["video_url"])):
        session["info_task"] = spawn(fetch_info(url))
    token = secrets.token_hex(6)
    PENDING_YOUTUBE_MUSIC[token] = session
    markup = InlineKeyboardMarkup([[
        InlineKeyboardButton("🎵 Musik", callback_data=f"yt_aud:{token}"),
        InlineKeyboardButton("🎬 Video", callback_data=f"yt_vid:{token}"),
    ]])
    try:
        prompt = await message.reply_text("Mau dikirim sebagai musik atau video?", reply_markup=markup)
    except Exception as e:
        PENDING_YOUTUBE_MUSIC.pop(token, None)
        log.warning("Could not send music/video choice for %s: %s", url, e)
        return

    async def _expire():
        await asyncio.sleep(YOUTUBE_MUSIC_WAIT)
        if PENDING_YOUTUBE_MUSIC.pop(token, None):
            await _delete_quietly(prompt)
    spawn(_expire())


async def _delete_quietly(msg):
    try:
        await msg.delete()
    except Exception:
        pass


async def _edit_quietly(msg, text: str):
    try:
        await msg.edit_text(text)
    except Exception:
        pass


async def send_youtube_music(session: dict, prompt, context: ContextTypes.DEFAULT_TYPE):
    url = session["url"]
    status_edit = spawn(_edit_quietly(prompt, "⏳ Mengambil musiknya..."))
    try:
        await asyncio.wait_for(_send_youtube_music(session, prompt, context), timeout=LINK_TIMEOUT)
    except Exception as e:
        log.warning("Sending music failed for %s: %s", url, e or type(e).__name__)
        await status_edit  # otherwise a late "⏳" could overwrite this message
        await _edit_quietly(prompt, f"⚠️ Maaf, musiknya gagal diambil. Link asli: {url}")


async def _send_youtube_music(session: dict, prompt, context: ContextTypes.DEFAULT_TYPE):
    """Send the original m4a track: no video, no conversion."""
    started = time.monotonic()
    url, message, audio_key = session["url"], session["message"], session["audio_key"]
    cached = cache_get(audio_key)
    if cached and await resend_cached(cached, message, audio_key, None):
        await _delete_quietly(prompt)
        return

    info = await session["info_task"] if session["info_task"] else await fetch_info(url)
    if not info:
        raise RuntimeError("no extractor result")

    caption = f'via <a href="{html.escape(url)}">YouTube Music</a>'
    fallback = {"url": url, "cache_url": audio_key, "clean_url": session["video_url"], "chat_id": message.chat_id, "orig_msg_id": message.message_id, "caption": caption, "info": info}
    if (info.get("duration") or 0) > 3000:
        # At ~128 kbps, about 50 minutes is all that fits in 50 MB: longer mixes need the smaller MP3.
        await execute_pending_audio_download(fallback, context.bot, prompt)
        return

    temp_id = time.time_ns()
    temp_dir = get_fast_temp_dir()
    thumb_task = spawn(fetch_thumbnail(f"https://i.ytimg.com/vi/{audio_key.split(':', 1)[1]}/mqdefault.jpg"))
    try:
        cmd = [
            "yt-dlp", "--no-playlist", "--no-warnings",
            "-f", "ba[ext=m4a]/ba",
            "-x", "--audio-format", "m4a",  # m4a in, m4a out: ffmpeg only copies the stream
            "--http-chunk-size", "10M",
            "--extractor-args", "youtube:player_client=default,ios",
            "-o", os.path.join(temp_dir, f"dl_{temp_id}.%(ext)s"),
        ]
        cmd.extend(await asyncio.to_thread(ytdlp_source_args, session["video_url"], info, temp_dir, temp_id))
        proc = await run_ytdlp(cmd, timeout=90)
        path = os.path.join(temp_dir, f"dl_{temp_id}.m4a")
        if not os.path.isfile(path):
            raise RuntimeError(f"yt-dlp code {proc.returncode}: {proc.stderr.strip()[-300:]}")
        size_mb = os.path.getsize(path) / (1024 * 1024)
        if size_mb > 49:
            await execute_pending_audio_download(fallback, context.bot, prompt)
            return
        downloaded = time.monotonic()

        title = info.get("track") or info.get("title") or "Audio"
        artist = ", ".join(info.get("artists") or []) or info.get("artist") or re.sub(r" - Topic$", "", info.get("uploader") or "")
        with open(path, "rb") as f:
            sent = await context.bot.send_audio(
                chat_id=message.chat_id,
                audio=f,
                filename=re.sub(r'[\\/:*?"<>|\r\n]+', " ", f"{artist} - {title}" if artist else title)[:120] + ".m4a",
                title=title,
                performer=artist or None,
                duration=int(info["duration"]) if info.get("duration") else None,
                thumbnail=await thumb_task,
                caption=caption,
                parse_mode=ParseMode.HTML,
                reply_to_message_id=message.message_id,
                allow_sending_without_reply=True,
                read_timeout=120.0,
                write_timeout=120.0,
            )
        if sent.audio:
            cache_set(audio_key, "audio", sent.audio.file_id, caption)
        done = time.monotonic()
        log.info("⏱ musik %.1f MB: unduh %.1fs, unggah %.1fs, total %.1fs %s", size_mb, downloaded - started, done - downloaded, done - started, url)
        await _delete_quietly(prompt)
    finally:
        for name in os.listdir(temp_dir):
            if name.startswith(f"dl_{temp_id}") or name == f"info_{temp_id}.json":
                try:
                    os.remove(os.path.join(temp_dir, name))
                except OSError:
                    pass


async def prompt_photo_music_conversion(
    url: str,
    photo_urls: list[str],
    info: dict,
    message,
    caption: str,
) -> None:
    """Send an interactive button prompt below a photo/album when background music audio_url is detected."""
    audio_url = (info or {}).get("audio_url")
    if not audio_url or not photo_urls:
        return

    now = time.time()
    for k, v in list(PENDING_PHOTO_VIDEO_CONVERSIONS.items()):
        if now - v.get("created_at", 0) > 300:
            PENDING_PHOTO_VIDEO_CONVERSIONS.pop(k, None)

    token = secrets.token_hex(6)
    audio_title = (info.get("audio_title") or "").strip()
    audio_artist = (info.get("audio_artist") or "").strip()
    PENDING_PHOTO_VIDEO_CONVERSIONS[token] = {
        "url": url,
        "photo_urls": photo_urls[:10],
        "audio_url": audio_url,
        "audio_title": audio_title,
        "audio_artist": audio_artist,
        "audio_start_ms": int(info.get("audio_start_ms") or 0),
        "audio_duration_ms": int(info.get("audio_duration_ms") or 0),
        "chat_id": message.chat.id,
        "orig_msg_id": message.message_id,
        "caption": caption,
        "created_at": now,
    }

    song_line = ""
    if audio_title and audio_artist:
        song_line = f"\n🎼 <i>{html.escape(audio_title)} — {html.escape(audio_artist)}</i>"
    elif audio_title:
        song_line = f"\n🎼 <i>{html.escape(audio_title)}</i>"
    elif audio_artist:
        song_line = f"\n🎼 <i>{html.escape(audio_artist)}</i>"

    prompt_text = (
        f"🎵 <b>Postingan ini memiliki musik latar</b>{song_line}\n\n"
        "Mau download versi <b>Video + Musik (MP4)</b>?"
    )
    keyboard = [
        [
            InlineKeyboardButton("🎬 Video + Musik (MP4)", callback_data=f"pv_vid:{token}"),
            InlineKeyboardButton("🎵 Audio Saja (MP3)", callback_data=f"pv_aud:{token}"),
        ],
        [
            InlineKeyboardButton("❌ Tidak", callback_data=f"pv_no:{token}"),
        ],
    ]

    try:
        target_msg = await message.reply_text(
            prompt_text,
            parse_mode=ParseMode.HTML,
            reply_markup=InlineKeyboardMarkup(keyboard),
        )
        async def _auto_expire_pv(tok: str, msg_obj):
            await asyncio.sleep(60)
            if PENDING_PHOTO_VIDEO_CONVERSIONS.pop(tok, None):
                try:
                    await msg_obj.delete()
                except Exception:
                    pass
        asyncio.create_task(_auto_expire_pv(token, target_msg))
    except Exception as e:
        log.warning("Could not send photo+music prompt for %s: %s", url, e)


ORIGINAL_BUTTON = os.environ.get("ORIGINAL_BUTTON", "1") != "0"
ORIGINAL_PHOTOS: dict[str, dict] = {}


def spawn(coro) -> asyncio.Task:
    """Run a coroutine in the background while keeping a reference to it."""
    task = asyncio.create_task(coro)
    BACKGROUND_TASKS.add(task)
    task.add_done_callback(BACKGROUND_TASKS.discard)
    return task


async def attach_original_button(bot, chat_id: int, message_id: int, media_url: str, page_url: str):
    """Telegram always recompresses photos. Add a button that sends the untouched file, after the photo is delivered."""
    token = secrets.token_hex(6)
    ORIGINAL_PHOTOS[token] = {"media_url": media_url, "page_url": page_url}
    while len(ORIGINAL_PHOTOS) > 500:
        ORIGINAL_PHOTOS.pop(next(iter(ORIGINAL_PHOTOS)))
    markup = InlineKeyboardMarkup([[InlineKeyboardButton("📎 File asli (tanpa kompresi)", callback_data=f"orig:{token}")]])
    try:
        await bot.edit_message_reply_markup(chat_id=chat_id, message_id=message_id, reply_markup=markup)
    except Exception as e:
        ORIGINAL_PHOTOS.pop(token, None)
        log.debug("Could not attach original-file button for %s: %s", page_url, e)


def instagram_hd(info: dict, url: str) -> tuple[str, int] | None:
    """(shortcode, short side) when Instagram has a sharper version than the one sent, else None.
    The ready-made H.264 file with sound stops at 720p; anything above is a silent VP9 stream that must be merged."""
    if site_of(url) != "instagram":
        return None
    m = IG_SHORTCODE_RE.search(url)
    shortcode = info.get("_shortcode") or (m.group(1) if m else None) or info.get("id")
    if not shortcode or not re.fullmatch(r"[A-Za-z0-9_-]{5,50}", str(shortcode)):
        return None
    sent_side = info.get("_sent_side") or 720
    best = max(
        (min(f["width"], f["height"]) for f in info.get("formats") or [] if f.get("width") and f.get("height")),
        default=info.get("_dash_side") or 0,
    )
    return (shortcode, best) if best > sent_side * 1.1 else None


def hd_markup(shortcode: str, side: int) -> InlineKeyboardMarkup:
    # Everything needed is in the button itself, so it keeps working after a restart.
    return InlineKeyboardMarkup([[InlineKeyboardButton(f"🎬 Versi {side}p", callback_data=f"hd:{shortcode}")]])


async def attach_hd_button(bot, chat_id: int, message_id: int, shortcode: str, side: int):
    try:
        await bot.edit_message_reply_markup(chat_id=chat_id, message_id=message_id, reply_markup=hd_markup(shortcode, side))
    except Exception as e:
        log.warning("Could not attach the HD button for %s: %s", shortcode, e)


class PrivateMessage(NamedTuple):
    """A message only one person sees: ephemeral in groups, an ordinary one in the private chat."""
    chat_id: int
    user_id: int
    ephemeral_id: int | None
    message_id: int


def private_ref(query) -> PrivateMessage:
    m = query.message
    return PrivateMessage(m.chat.id, query.from_user.id, (m.api_kwargs or {}).get("ephemeral_message_id"), m.message_id)


async def private_send(query, bot, method: str, **kwargs) -> PrivateMessage:
    """Answer a button press so that only the person who pressed it sees the message.
    Telegram allows this for 15 seconds after the press: send something at once, then private_edit() it."""
    pressed = private_ref(query)
    group = query.message.chat.type != ChatType.PRIVATE
    if group:
        kwargs["ephemeral_message_parameters"] = {"receiver_user_id": pressed.user_id}
        if query.id:
            kwargs["ephemeral_message_parameters"]["callback_query_id"] = query.id
    if not pressed.ephemeral_id:
        kwargs["reply_parameters"] = {"message_id": pressed.message_id}
    sent = await bot.do_api_request(method, api_kwargs={"chat_id": pressed.chat_id, "disable_notification": True, **kwargs})
    ref = PrivateMessage(pressed.chat_id, pressed.user_id, sent.get("ephemeral_message_id"), sent["message_id"])
    if group and not ref.ephemeral_id:
        await private_delete(bot, ref)
        raise RuntimeError("Telegram sent a private message publicly")
    return ref


def _private_target(ref: PrivateMessage) -> dict:
    if ref.ephemeral_id:
        return {"chat_id": ref.chat_id, "receiver_user_id": ref.user_id, "ephemeral_message_id": ref.ephemeral_id}
    return {"chat_id": ref.chat_id, "message_id": ref.message_id}


async def private_edit(bot, ref: PrivateMessage, what: str, **kwargs):
    """what: Text, Media or ReplyMarkup. Uploads go in as extra keyword arguments named in attach://<name>."""
    await bot.do_api_request(
        f"edit{'Ephemeral' if ref.ephemeral_id else ''}Message{what}", api_kwargs={**_private_target(ref), **kwargs},
        read_timeout=180.0, write_timeout=180.0,
    )


async def private_delete(bot, ref: PrivateMessage):
    try:
        await bot.do_api_request("deleteEphemeralMessage" if ref.ephemeral_id else "deleteMessage", api_kwargs=_private_target(ref))
    except Exception as e:
        log.debug("Could not delete a private message: %s", e)


ALBUM_PICKERS: dict[tuple[int, int], tuple[PrivateMessage, str]] = {}  # (chat, person) -> their open picker and album token
ALBUM_IN_PROGRESS: set[tuple[int, str, int]] = set()
MAX_UPLOAD_BYTES = 49 * 1024 * 1024


def album_closed_markup(token: str) -> InlineKeyboardMarkup:
    return InlineKeyboardMarkup([[InlineKeyboardButton("📥 Ambil foto", callback_data=f"alb:{token}:open")]])


def source_link_expired(url: str) -> bool:
    m = re.search(r"[?&]oe=([0-9A-Fa-f]{8})(?:&|$)", url)
    return bool(m) and int(m.group(1), 16) < time.time() + 600


def direct_download_url(url: str) -> str | None:
    """A link that makes the browser save the file. Only Meta's servers offer this (dl=1); None for the others."""
    parts = urlsplit(url)
    host = parts.hostname or ""
    if not host.endswith((".cdninstagram.com", ".fbcdn.net")) or source_link_expired(url):
        return None
    if host.startswith("instagram."):
        host = "scontent.cdninstagram.com"  # the original host can be a cache inside one internet provider
    link = f"https://{host}{parts.path}?{parts.query}&dl=1"
    return link if len(link) <= 2000 else None


def album_picker_markup(token: str, items: list[dict], n: int) -> InlineKeyboardMarkup:
    total = len(items)
    link = direct_download_url(items[n - 1]["url"])
    get = (
        InlineKeyboardButton("⬇️ Download", url=link) if link
        else InlineKeyboardButton("📎 Kirim file", callback_data=f"pick:{token}:get:{n}")
    )
    return InlineKeyboardMarkup([
        [
            InlineKeyboardButton("◀️", callback_data=f"pick:{token}:go:{(n - 2) % total + 1}"),
            InlineKeyboardButton(f"{n}/{total}", callback_data=f"pick:{token}:list:{n}"),
            InlineKeyboardButton("▶️", callback_data=f"pick:{token}:go:{n % total + 1}"),
        ],
        [get],
        [
            InlineKeyboardButton(f"📦 Semua ({total})", callback_data=f"pick:{token}:all:{n}"),
            InlineKeyboardButton("✖️ Tutup", callback_data=f"pick:{token}:close:{n}"),
        ],
    ])


def album_numbers_markup(token: str, items: list[dict], n: int) -> InlineKeyboardMarkup:
    numbers = [
        InlineKeyboardButton(
            f"{'• ' if i == n else ''}{'🎬 ' if it['kind'] == 'video' else ''}{i}", callback_data=f"pick:{token}:go:{i}")
        for i, it in enumerate(items, 1)
    ]
    return InlineKeyboardMarkup([numbers[i:i + 5] for i in range(0, len(numbers), 5)])


def refresh_album(token: str) -> list[dict]:
    """Read the post again for new source links (they expire after a few days). Keeps the old ones when that fails."""
    url, items = recall_album(token)
    fresh = ((extract_info(url) or {}).get("items") or [])[:ALBUM_LIMIT]
    if [it["kind"] for it in fresh] != [it["kind"] for it in items]:
        return items
    items = [{**old, "url": new["url"]} for old, new in zip(items, fresh)]
    remember_album(url, items)
    return items


def _fetch_original(url: str) -> bytes | None:
    """The untouched file; None when unavailable, b"" when it is too big to send."""
    try:
        with HTTP_SESSION.get(url, headers={"User-Agent": "Mozilla/5.0"}, timeout=30, stream=True) as r:
            if r.status_code != 200 or not r.headers.get("Content-Type", "").startswith(("image/", "video/", "application/octet-stream")):
                return None
            data = bytearray()
            for part in r.iter_content(256 * 1024):
                data += part
                if len(data) > MAX_UPLOAD_BYTES:
                    return b""
            return bytes(data) or None
    except requests.RequestException as e:
        log.info("Original album file download failed: %s", e)
    return None


def _original_name(url: str, n: int, kind: str, content: bytes) -> str:
    if kind == "video":
        ext = "mp4"
    else:
        ext = "png" if content.startswith(b"\x89PNG") else "webp" if content[8:12] == b"WEBP" else "gif" if content.startswith(b"GIF8") else "jpg"
    return f"{detect_platform_name(url)}_{n}.{ext}"


async def send_album_original(bot, ref: PrivateMessage, token: str, n: int):
    """Turn the private 'please wait' message into item n as an untouched file."""
    url, items = recall_album(token)
    content = await asyncio.to_thread(_fetch_original, items[n - 1]["url"])
    if content is None:
        items = await asyncio.to_thread(refresh_album, token)
        content = await asyncio.to_thread(_fetch_original, items[n - 1]["url"])
    if not content:
        why = "gagal diambil. Mungkin postingannya sudah dihapus." if content is None else "lebih dari 50 MB, lewat batas kirim bot."
        await private_edit(bot, ref, "Text", text=f"⚠️ Nomor {n} {why}")
        return
    name = _original_name(url, n, items[n - 1]["kind"], content)
    await private_edit(
        bot, ref, "Media", media={"type": "document", "media": "attach://file", "caption": f"📎 {n}/{len(items)}"},
        file=InputFile(content, filename=name),
    )


async def send_album_originals(bot, ref: PrivateMessage, token: str):
    """Turn the private 'please wait' message into one message holding every item as an untouched file."""
    url, items = recall_album(token)
    refreshed = any(source_link_expired(it["url"]) for it in items)
    if refreshed:
        items = await asyncio.to_thread(refresh_album, token)
    files: dict[int, bytes] = {}
    failed: list[int] = []
    too_big: list[int] = []
    for start in range(0, len(items), 3):  # three downloads at a time keeps memory use low
        numbers = range(start + 1, min(start + 3, len(items)) + 1)
        got = await asyncio.gather(*(asyncio.to_thread(_fetch_original, items[n - 1]["url"]) for n in numbers))
        if None in got and not refreshed:
            refreshed = True
            items = await asyncio.to_thread(refresh_album, token)
            got = [
                c if c is not None else await asyncio.to_thread(_fetch_original, items[n - 1]["url"])
                for n, c in zip(numbers, got)
            ]
        for n, content in zip(numbers, got):
            if content is None:
                failed.append(n)
            elif not content or sum(map(len, files.values())) + len(content) > MAX_UPLOAD_BYTES:
                too_big.append(n)
            else:
                files[n] = content
    notes = []
    if failed:
        notes.append(f"⚠️ Nomor {', '.join(map(str, failed))} gagal diambil.")
    if too_big:
        notes.append(f"⚠️ Nomor {', '.join(map(str, too_big))} tidak muat (batas 50 MB). Ambil satu-satu lewat 📥 Ambil foto ya.")
    if not files:
        await private_edit(bot, ref, "Text", text="\n".join(notes))
        return
    body = f"<p>📦 {len(files)} dari {len(items)} file asli</p>"
    body += "".join(f'<tg-document src="tg://document?id=f{n}"/>' for n in files)
    body += "".join(f"<p>{note}</p>" for note in notes)
    await private_edit(
        bot, ref, "Text",
        rich_message={"html": body, "media": [{"id": f"f{n}", "media": {"type": "document", "media": f"attach://f{n}"}} for n in files]},
        **{f"f{n}": InputFile(c, filename=_original_name(url, n, items[n - 1]["kind"], c)) for n, c in files.items()},
    )


async def open_album_picker(query, bot):
    """'Ambil foto' under a carousel: show the person who pressed it, and nobody else, a one-photo preview
    with arrows and a download button."""
    _, token, action = query.data.split(":", 2)
    album = recall_album(token)
    if not album:
        await query.answer("Albumnya sudah kedaluwarsa. Kirim ulang link-nya ya.", show_alert=True)
        return
    url, items = album
    if action != "open":  # number buttons from an older version
        try:
            await bot.edit_message_reply_markup(
                chat_id=query.message.chat.id, message_id=query.message.message_id, reply_markup=album_closed_markup(token))
        except Exception as e:
            log.debug("Could not reset the old album buttons: %s", e)
    if action == "close":
        await query.answer()
        return
    n = int(action) if action.isdigit() and 1 <= int(action) <= len(items) else 1
    kind = items[n - 1]["kind"]
    try:
        ref = await private_send(
            query, bot, "sendVideo" if kind == "video" else "sendPhoto",
            reply_markup=album_picker_markup(token, items, n).to_dict(), **{kind: items[n - 1]["file_id"]},
        )
    except Exception as e:
        log.warning("Could not open the album picker for %s: %s", url, e)
        await query.answer("Gagal dibuka, coba pencet lagi ya.", show_alert=True)
        return
    await query.answer()
    key = (ref.chat_id, ref.user_id)
    previous = ALBUM_PICKERS.get(key)
    ALBUM_PICKERS[key] = (ref, token)
    if previous:
        await private_delete(bot, previous[0])
    if any(source_link_expired(it["url"]) for it in items):  # after sending: reading the post again can take too long
        items = await asyncio.to_thread(refresh_album, token)
        try:
            await private_edit(bot, ref, "ReplyMarkup", reply_markup=album_picker_markup(token, items, n).to_dict())
        except Exception as e:
            log.debug("Could not renew the download link: %s", e)


async def show_album_page(bot, ref: PrivateMessage, token: str, items: list[dict], n: int):
    item = items[n - 1]
    try:
        await private_edit(
            bot, ref, "Media", media={"type": item["kind"], "media": item["file_id"]},
            reply_markup=album_picker_markup(token, items, n).to_dict(),
        )
    except Exception as e:
        if "not modified" not in str(e).lower():
            log.info("Could not turn the album page: %s", e)


async def page_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """/foto 5 jumps to photo 5 in the sender's own picker. Telegram hides the command itself from the others."""
    message = update.effective_message
    if not message or not message.from_user:
        return
    bot = context.bot
    ref, token = ALBUM_PICKERS.get((message.chat.id, message.from_user.id), (None, None))
    album = recall_album(token) if token else None
    number = (context.args or [""])[0]
    if not album:
        text = "Pencet 📥 Ambil foto di albumnya dulu ya."
    elif not re.fullmatch(r"[0-9]{1,6}", number):
        text = f"Contoh: /foto 2 (1-{len(album[1])})"
    elif int(number) > len(album[1]):
        text = f"Mentok cuma {len(album[1])} jir"
    elif int(number) == 0:
        text = "Mulainya dari 1 jir"
    else:
        await show_album_page(bot, ref, token, album[1], int(number))
        return
    command_id = (message.api_kwargs or {}).get("ephemeral_message_id")
    if not command_id:
        warning = await message.reply_text(text)
        await asyncio.sleep(8)
        await _delete_quietly(warning)
        return
    sent = await bot.do_api_request("sendMessage", api_kwargs={
        "chat_id": message.chat.id, "text": text,
        "reply_parameters": {"ephemeral_message_id": command_id},
        "ephemeral_message_parameters": {"receiver_user_id": message.from_user.id},
    })
    await asyncio.sleep(8)
    await private_delete(bot, PrivateMessage(message.chat.id, message.from_user.id, sent.get("ephemeral_message_id"), sent["message_id"]))


async def handle_picker_button(query, bot):
    _, token, action, number = query.data.split(":", 3)
    ref = private_ref(query)
    key = (ref.chat_id, ref.user_id)
    if not ref.ephemeral_id and query.message.chat.type != ChatType.PRIVATE:  # a picker from before they were private
        await query.answer("Pencet 📥 Ambil foto lagi ya, sekarang cuma kamu yang lihat.")
        await private_delete(bot, ref)
        return
    if action == "close":
        await query.answer()
        if key in ALBUM_PICKERS and ALBUM_PICKERS[key][0] == ref:
            ALBUM_PICKERS.pop(key)
        await private_delete(bot, ref)
        return
    album = recall_album(token)
    if not album:
        await query.answer("Albumnya sudah kedaluwarsa. Kirim ulang link-nya ya.", show_alert=True)
        return
    url, items = album
    ALBUM_PICKERS[key] = (ref, token)
    n = min(max(int(number), 1), len(items))
    if action == "list":
        await query.answer("Pilih nomornya")
        try:
            await private_edit(bot, ref, "ReplyMarkup", reply_markup=album_numbers_markup(token, items, n).to_dict())
        except Exception as e:
            log.info("Could not show the album numbers: %s", e)
        return
    if action not in ("get", "all"):
        await query.answer()
        await show_album_page(bot, ref, token, items, n)
        return

    job = (ref.user_id, token, 0 if action == "all" else n)
    if job in ALBUM_IN_PROGRESS:
        await query.answer("Masih disiapkan, tunggu ya.")
        return
    ALBUM_IN_PROGRESS.add(job)
    what = f"{len(items)} file" if action == "all" else f"nomor {n}"
    try:
        await deliver_privately(
            query, bot, f"⏳ Menyiapkan {what}...",
            (lambda r: send_album_originals(bot, r, token)) if action == "all" else (lambda r: send_album_original(bot, r, token, n)),
        )
    finally:
        ALBUM_IN_PROGRESS.discard(job)


async def deliver_privately(query, bot, wait_text: str, deliver):
    """Show wait_text to the person who pressed the button, then let deliver(ref) turn it into the result."""
    try:
        ref = await private_send(query, bot, "sendMessage", text=wait_text)
    except Exception as e:
        log.warning("Could not answer a button privately: %s", e)
        await query.answer("Gagal, coba pencet lagi ya.", show_alert=True)
        return
    await query.answer()
    try:
        await deliver(ref)
    except TimedOut:
        log.warning("A private delivery timed out; Telegram may still finish it")
    except Exception as e:
        log.warning("A private delivery failed: %s", e)
        try:
            await private_edit(bot, ref, "Text", text="⚠️ Gagal diambil. Coba pencet lagi ya.")
        except Exception as e2:
            log.debug("Could not show the failure: %s", e2)


HD_IN_PROGRESS: set[tuple[int, str]] = set()


async def download_instagram_hd(shortcode: str, temp_dir: str, temp_id: str) -> str | None:
    """Best Instagram video and sound joined without re-encoding. Cookies only when the public download fails."""
    out = os.path.join(temp_dir, f"{temp_id}.mp4")
    cmd = [
        "yt-dlp", "--no-playlist", "--no-warnings", "--ies", "default,-generic",
        "-f", "bv+ba/b", "-S", "res,br",
        "--merge-output-format", "mp4", "--postprocessor-args", "ffmpeg:-c copy",
        "-o", os.path.join(temp_dir, f"{temp_id}.%(ext)s"),
    ]
    link = f"https://www.instagram.com/reel/{shortcode}/"
    for extra in ([], ["--cookies", COOKIES_FILE_PATH] if has_active_cookies() else None):
        if extra is None:
            break
        proc = await run_ytdlp(cmd + extra + [link], timeout=90)
        if os.path.exists(out) and os.path.getsize(out) > 0:
            return out
        log.warning("HD download failed for %s: %s", shortcode, proc.stderr.strip()[-200:])
    return None


async def send_hd_video(query, shortcode: str, bot):
    job = (query.from_user.id, shortcode)
    if job in HD_IN_PROGRESS:
        await query.answer("Masih diproses, tunggu sebentar ya.")
        return

    async def deliver(ref: PrivateMessage):
        temp_dir = get_fast_temp_dir()
        temp_id = f"hd_{secrets.token_hex(6)}"
        try:
            os.makedirs(temp_dir, exist_ok=True)
            path = await download_instagram_hd(shortcode, temp_dir, temp_id)
            if not path:
                await private_edit(bot, ref, "Text", text="⚠️ Versi HD-nya gagal diambil. Coba pencet lagi nanti ya.")
                return
            size = os.path.getsize(path)
            if size > MAX_UPLOAD_BYTES:
                await private_edit(bot, ref, "Text", text=f"⚠️ Versi HD-nya {size / 1048576:.0f} MB, lewat batas kirim bot (50 MB).")
                return
            w, h, dur, thumb = await asyncio.to_thread(extract_video_meta_and_thumb_file, path)
            media = {"type": "video", "media": "attach://video", "supports_streaming": True}
            media.update({k: v for k, v in (("width", w), ("height", h), ("duration", dur)) if v})
            with open(path, "rb") as vf:
                files = {"video": InputFile(vf, filename=f"{shortcode}.mp4")}
            if thumb:
                media["thumbnail"] = "attach://thumb"
                files["thumb"] = InputFile(thumb, filename="thumb.jpg")
            await private_edit(bot, ref, "Media", media=media, **files)
            log.info("Sent HD video for %s (%sx%s, %.1f MB)", shortcode, w, h, size / 1048576)
        finally:
            for name in os.listdir(temp_dir) if os.path.isdir(temp_dir) else []:
                if name.startswith(temp_id):
                    try:
                        os.remove(os.path.join(temp_dir, name))
                    except OSError:
                        pass

    HD_IN_PROGRESS.add(job)
    try:
        await deliver_privately(query, bot, "⏳ Menyiapkan versi HD...", deliver)
    finally:
        HD_IN_PROGRESS.discard(job)


async def send_original_photo(query, token: str, bot):
    item = ORIGINAL_PHOTOS.get(token)
    if not item:
        await query.answer("File aslinya sudah kedaluwarsa. Kirim ulang link-nya ya.", show_alert=True)
        return

    async def deliver(ref: PrivateMessage):
        content = await asyncio.to_thread(_fetch_original, item["media_url"])
        if not content:
            raise RuntimeError(f"original photo unavailable for {item['page_url']}")
        name = _original_name(item["page_url"], 1, "photo", content)
        await private_edit(
            bot, ref, "Media", media={"type": "document", "media": "attach://file"}, file=InputFile(content, filename=name))

    await deliver_privately(query, bot, "⏳ Menyiapkan file asli...", deliver)


def _probe_audio_duration(file_path: str) -> float:
    """Return audio duration in seconds via ffprobe, or 30.0 as safe default."""
    try:
        res = subprocess.run(
            ["ffprobe", "-v", "error", "-show_entries", "format=duration", "-of", "default=noprint_wrappers=1:nokey=1", file_path],
            capture_output=True, text=True, timeout=10,
        )
        if res.returncode == 0 and res.stdout.strip():
            d = float(res.stdout.strip())
            if d > 0:
                return d
    except Exception:
        pass
    return 30.0


def _probe_image_dims(file_path: str) -> tuple[int, int]:
    """Return (width, height) rounded up/down to even integers, defaulting to (1080, 1350)."""
    try:
        res = subprocess.run(
            ["ffprobe", "-v", "error", "-select_streams", "v:0", "-show_entries", "stream=width,height", "-of", "json", file_path],
            capture_output=True, text=True, timeout=10,
        )
        if res.returncode == 0:
            streams = json.loads(res.stdout).get("streams") or []
            if streams:
                w = int(streams[0].get("width") or 1080)
                h = int(streams[0].get("height") or 1350)
                w = max(2, w - (w % 2))
                h = max(2, h - (h % 2))
                return w, h
    except Exception:
        pass
    return 1080, 1350


async def execute_photo_music_video(session: dict, bot, status_msg=None):
    """Render photo(s) + background music into a Telegram/WhatsApp-ready H.264/AAC MP4."""
    url = session["url"]
    photo_urls = session.get("photo_urls") or []
    audio_url = session.get("audio_url") or ""
    audio_start_ms = int(session.get("audio_start_ms") or 0)
    audio_duration_ms = int(session.get("audio_duration_ms") or 0)
    chat_id = session["chat_id"]
    orig_msg_id = session.get("orig_msg_id")
    caption = session.get("caption") or ""

    work_dir = os.path.join(get_fast_temp_dir(), f"pv_{int(time.time() * 1000)}_{secrets.token_hex(3)}")
    os.makedirs(work_dir, exist_ok=True)
    headers = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36"}

    try:
        audio_raw = os.path.join(work_dir, "audio_raw")
        r_aud = await asyncio.to_thread(HTTP_SESSION.get, audio_url, headers=headers, timeout=30)
        if r_aud.status_code != 200 or not r_aud.content:
            raise RuntimeError(f"Audio fetch failed ({r_aud.status_code})")
        with open(audio_raw, "wb") as af:
            af.write(r_aud.content)

        img_paths = []
        for idx, p_url in enumerate(photo_urls[:10]):
            r_img = await asyncio.to_thread(HTTP_SESSION.get, p_url, headers=headers, timeout=25)
            if r_img.status_code != 200 or not r_img.content:
                continue
            raw_p = os.path.join(work_dir, f"raw_{idx}")
            png_p = os.path.join(work_dir, f"img_{idx}.png")
            with open(raw_p, "wb") as pf:
                pf.write(r_img.content)
            # Normalize any image format (including Instagram .webp) cleanly to PNG for ffmpeg
            conv = await asyncio.to_thread(
                subprocess.run,
                ["ffmpeg", "-y", "-i", raw_p, "-frames:v", "1", png_p],
                capture_output=True, text=True, timeout=20,
            )
            if conv.returncode == 0 and os.path.exists(png_p) and os.path.getsize(png_p) > 0:
                img_paths.append(png_p)

        if not img_paths:
            raise RuntimeError("No photos downloaded")

        total_audio_dur = await asyncio.to_thread(_probe_audio_duration, audio_raw)
        start_sec = max(0.0, audio_start_ms / 1000.0)
        avail_after_start = max(5.0, total_audio_dur - start_sec) if total_audio_dur > start_sec else total_audio_dur
        if audio_duration_ms > 0:
            clip_dur = min(avail_after_start, max(5.0, audio_duration_ms / 1000.0))
        else:
            clip_dur = min(avail_after_start, 60.0)

        out_mp4 = os.path.join(work_dir, "out.mp4")

        if len(img_paths) == 1:
            cmd = ["ffmpeg", "-y", "-loop", "1", "-framerate", "15", "-i", img_paths[0]]
            if start_sec > 0:
                cmd.extend(["-ss", f"{start_sec:.2f}"])
            cmd.extend([
                "-i", audio_raw,
                "-map", "0:v:0", "-map", "1:a:0",
                "-c:v", "libx264", "-tune", "stillimage", "-preset", "veryfast", "-crf", "20",
                "-vf", "scale=trunc(iw/2)*2:trunc(ih/2)*2,format=yuv420p",
                "-c:a", "aac", "-b:a", "192k",
                "-t", f"{clip_dur:.2f}",
                "-shortest", "-movflags", "+faststart",
                out_mp4,
            ])
        else:
            cw, ch = await asyncio.to_thread(_probe_image_dims, img_paths[0])
            per_img = max(2.0, clip_dur / len(img_paths))
            actual_clip_dur = max(clip_dur, per_img * len(img_paths)) if clip_dur < per_img * len(img_paths) else clip_dur
            actual_clip_dur = min(actual_clip_dur, avail_after_start, 60.0)
            list_path = os.path.join(work_dir, "slides.txt")
            with open(list_path, "w", encoding="utf-8") as lf:
                for p in img_paths:
                    safe_p = p.replace("'", "'\\''")
                    lf.write(f"file '{safe_p}'\n")
                    lf.write(f"duration {per_img:.3f}\n")
                safe_last = img_paths[-1].replace("'", "'\\''")
                lf.write(f"file '{safe_last}'\n")

            cmd = ["ffmpeg", "-y", "-f", "concat", "-safe", "0", "-i", list_path]
            if start_sec > 0:
                cmd.extend(["-ss", f"{start_sec:.2f}"])
            vf = f"fps=24,scale={cw}:{ch}:force_original_aspect_ratio=decrease,pad={cw}:{ch}:(ow-iw)/2:(oh-ih)/2:black,setsar=1,format=yuv420p"
            cmd.extend([
                "-i", audio_raw,
                "-map", "0:v:0", "-map", "1:a:0",
                "-c:v", "libx264", "-preset", "veryfast", "-crf", "20",
                "-vf", vf,
                "-c:a", "aac", "-b:a", "192k",
                "-t", f"{actual_clip_dur:.2f}",
                "-shortest", "-movflags", "+faststart",
                out_mp4,
            ])

        proc = await asyncio.to_thread(subprocess.run, cmd, capture_output=True, text=True, timeout=120)
        if proc.returncode != 0 or not os.path.exists(out_mp4) or os.path.getsize(out_mp4) == 0:
            raise RuntimeError(f"ffmpeg failed ({proc.returncode}): {proc.stderr.strip()[-250:]}")

        if os.path.getsize(out_mp4) > 50 * 1024 * 1024:
            if status_msg:
                await status_msg.edit_text("⚠️ Hasil video melebihi batas 50 MB Telegram.")
            return

        w, h, dur, thumb_bytes = await asyncio.to_thread(extract_video_meta_and_thumb_file, out_mp4)
        thumb_file = io.BytesIO(thumb_bytes) if thumb_bytes else None
        if thumb_file:
            thumb_file.name = "thumb.jpg"

        with open(out_mp4, "rb") as vf:
            try:
                await bot.send_video(
                    chat_id=chat_id,
                    video=vf,
                    caption=caption,
                    parse_mode=ParseMode.HTML,
                    width=w,
                    height=h,
                    duration=dur,
                    thumbnail=thumb_file,
                    supports_streaming=True,
                    reply_to_message_id=orig_msg_id,
                    read_timeout=180.0,
                    write_timeout=180.0,
                )
            except Exception:
                vf.seek(0)
                if thumb_file:
                    thumb_file.seek(0)
                await bot.send_video(
                    chat_id=chat_id,
                    video=vf,
                    caption=caption,
                    parse_mode=ParseMode.HTML,
                    width=w,
                    height=h,
                    duration=dur,
                    thumbnail=thumb_file,
                    supports_streaming=True,
                    read_timeout=180.0,
                    write_timeout=180.0,
                )

        if status_msg:
            try:
                await status_msg.delete()
            except Exception:
                pass
    except Exception as exc:
        log.error("execute_photo_music_video failed for %s: %s", url, exc)
        if status_msg:
            try:
                await status_msg.edit_text("⚠️ Maaf, gagal menggabungkan foto & musik menjadi video MP4.")
            except Exception:
                pass
    finally:
        shutil.rmtree(work_dir, ignore_errors=True)


async def execute_photo_music_audio(session: dict, bot, status_msg=None):
    """Download background music and send as MP3 audio to chat."""
    url = session["url"]
    audio_url = session.get("audio_url") or ""
    audio_title = session.get("audio_title") or "Audio Track"
    audio_artist = session.get("audio_artist") or ""
    chat_id = session["chat_id"]
    orig_msg_id = session.get("orig_msg_id")
    caption = session.get("caption") or ""

    work_dir = os.path.join(get_fast_temp_dir(), f"pva_{int(time.time() * 1000)}_{secrets.token_hex(3)}")
    os.makedirs(work_dir, exist_ok=True)
    headers = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36"}

    try:
        audio_raw = os.path.join(work_dir, "audio_raw")
        out_mp3 = os.path.join(work_dir, "audio.mp3")
        r_aud = await asyncio.to_thread(HTTP_SESSION.get, audio_url, headers=headers, timeout=30)
        if r_aud.status_code != 200 or not r_aud.content:
            raise RuntimeError(f"Audio fetch failed ({r_aud.status_code})")
        with open(audio_raw, "wb") as af:
            af.write(r_aud.content)

        proc = await asyncio.to_thread(
            subprocess.run,
            ["ffmpeg", "-y", "-i", audio_raw, "-vn", "-c:a", "libmp3lame", "-b:a", "192k", out_mp3],
            capture_output=True, text=True, timeout=60,
        )
        if proc.returncode != 0 or not os.path.exists(out_mp3) or os.path.getsize(out_mp3) == 0:
            raise RuntimeError(f"ffmpeg mp3 failed: {proc.stderr.strip()[-200:]}")

        dur = int(await asyncio.to_thread(_probe_audio_duration, out_mp3))
        with open(out_mp3, "rb") as af:
            try:
                await bot.send_audio(
                    chat_id=chat_id,
                    audio=af,
                    caption=caption,
                    parse_mode=ParseMode.HTML,
                    duration=dur,
                    title=audio_title,
                    performer=audio_artist,
                    reply_to_message_id=orig_msg_id,
                    read_timeout=180.0,
                    write_timeout=180.0,
                )
            except Exception:
                af.seek(0)
                await bot.send_audio(
                    chat_id=chat_id,
                    audio=af,
                    caption=caption,
                    parse_mode=ParseMode.HTML,
                    duration=dur,
                    title=audio_title,
                    performer=audio_artist,
                    read_timeout=180.0,
                    write_timeout=180.0,
                )

        if status_msg:
            try:
                await status_msg.delete()
            except Exception:
                pass
    except Exception as exc:
        log.error("execute_photo_music_audio failed for %s: %s", url, exc)
        if status_msg:
            try:
                await status_msg.edit_text("⚠️ Maaf, gagal mengunduh audio MP3.")
            except Exception:
                pass
    finally:
        shutil.rmtree(work_dir, ignore_errors=True)


async def prompt_large_video_audio_fallback(
    url: str,
    clean_target_url: str,
    message,
    caption: str,
    status_msg=None,
    info: dict | None = None,
    detected_size_mb: float | None = None,
) -> bool:
    """Prompt user with interactive buttons when video exceeds 50MB asking if they want MP3 audio."""
    now = time.time()
    for k, v in list(PENDING_AUDIO_DOWNLOADS.items()):
        if now - v.get("created_at", 0) > 1800:
            PENDING_AUDIO_DOWNLOADS.pop(k, None)

    token = uuid.uuid4().hex[:10]
    PENDING_AUDIO_DOWNLOADS[token] = {
        "url": url,
        "clean_url": clean_target_url,
        "chat_id": message.chat.id,
        "orig_msg_id": message.message_id,
        "caption": caption,
        "info": info,
        "detected_size_mb": detected_size_mb,
        "created_at": now,
    }

    size_str = f" (~{int(detected_size_mb)} MB)" if detected_size_mb else ""
    confirm_text = (
        f"⚠️ <b>Video melebihi 50 MB{size_str}</b>\n\n"
        "Bot tidak dapat mengunggah video lebih dari <b>50 MB</b> karena ketentuan batas ukuran file dari Telegram.\n\n"
        "Apakah Anda ingin mengunduh versi <b>audio (MP3)</b> saja?"
    )

    keyboard = [
        [
            InlineKeyboardButton("🎵 Ya, Kirim MP3", callback_data=f"dl_mp3:{token}"),
            InlineKeyboardButton("❌ Batal", callback_data=f"dl_cancel:{token}"),
        ]
    ]

    reply_markup = InlineKeyboardMarkup(keyboard)

    target_msg = None
    if status_msg:
        try:
            target_msg = await status_msg.edit_text(confirm_text, parse_mode=ParseMode.HTML, reply_markup=reply_markup)
        except Exception as e:
            log.warning("Could not edit status_msg for large video prompt: %s", e)

    if not target_msg:
        try:
            target_msg = await message.reply_text(confirm_text, parse_mode=ParseMode.HTML, reply_markup=reply_markup)
        except Exception as e:
            log.warning("Could not send large video prompt: %s", e)

    # Auto-expire after 60 seconds if not clicked
    if target_msg:
        async def _auto_expire_prompt(tok: str, msg_obj):
            await asyncio.sleep(60)
            if PENDING_AUDIO_DOWNLOADS.pop(tok, None):
                try:
                    await msg_obj.delete()
                except Exception:
                    pass
        asyncio.create_task(_auto_expire_prompt(token, target_msg))

    return True


def ytdlp_source_args(url: str, info: dict | None, temp_dir: str, temp_id: int) -> list[str]:
    """Tell the yt-dlp CLI what to download (the caller deletes info_<temp_id>.json afterwards).

    When yt-dlp already analysed the link, hand that result over instead of a URL so the page is not
    extracted a second time. The generic extractor stays off: this process has no network guard.
    """
    args = ["--ies", "default,-generic"]
    if info and info.get("extractor_key") and info.get("formats"):
        path = os.path.join(temp_dir, f"info_{temp_id}.json")
        try:
            with open(path, "w", encoding="utf-8") as f:
                json.dump(info, f, default=str)
            return args + ["--load-info-json", path]
        except (OSError, TypeError, ValueError) as e:
            log.warning("Could not write info json for %s: %s", url, e)
    # Short/share links have no yt-dlp extractor of their own: resolve them through the guarded session.
    if re.search(r"//(?:v\.)?redd\.it/|//pin\.it/|/r/[^/]+/s/|//fb\.watch/|facebook\.com/share/", url):
        try:
            with HTTP_SESSION.get(url, headers={"User-Agent": "Mozilla/5.0"}, stream=True, timeout=6) as r:
                if site_of(r.url):
                    url = r.url
        except requests.RequestException as e:
            log.debug("Could not resolve short link %s: %s", url, e)
    return args + [url]


_YTDLP_BOOT = (
    "import sys, json, yt_dlp\n"
    "yt_dlp.YoutubeDL({'quiet': True}).close()\n"
    "args = sys.stdin.readline()\n"
    "if args: yt_dlp.main(json.loads(args))"
)
_ytdlp_standby: list[asyncio.subprocess.Process] = []


async def _start_ytdlp() -> asyncio.subprocess.Process:
    pipe = asyncio.subprocess.PIPE
    return await asyncio.create_subprocess_exec(sys.executable, "-c", _YTDLP_BOOT, stdin=pipe, stdout=pipe, stderr=pipe, start_new_session=True)


async def prepare_ytdlp():
    """Keep one yt-dlp process loaded and idle (~55 MB), so a download skips the slow Python + yt-dlp startup."""
    if not _ytdlp_standby:
        try:
            _ytdlp_standby.append(await _start_ytdlp())
        except OSError as e:
            log.warning("Could not start standby yt-dlp: %s", e)


async def run_ytdlp(cmd: list[str], timeout: float) -> subprocess.CompletedProcess:
    """Run a yt-dlp command line. On timeout or cancellation its aria2c/ffmpeg children are killed too."""
    proc = _ytdlp_standby.pop() if _ytdlp_standby else None
    if proc is None or proc.returncode is not None:
        proc = await _start_ytdlp()
    try:
        out, err = await asyncio.wait_for(proc.communicate(json.dumps(cmd[1:]).encode() + b"\n"), timeout)
    except BaseException:
        try:
            os.killpg(proc.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        await proc.wait()
        raise
    finally:
        spawn(prepare_ytdlp())
    return subprocess.CompletedProcess(cmd, proc.returncode, out.decode(errors="replace"), err.decode(errors="replace"))


async def fetch_thumbnail(url: str) -> bytes | None:
    try:
        r = await asyncio.to_thread(HTTP_SESSION.get, url, headers={"User-Agent": "Mozilla/5.0"}, timeout=3)
        return r.content if r.status_code == 200 else None
    except requests.RequestException:
        return None


def pick_ytdlp_format(info: dict | None, limit: int = 49 * 1024 * 1024) -> tuple[str | None, float | None]:
    """Choose the best original video+audio pair that fits Telegram's 50 MB, using sizes yt-dlp already reported.

    Returns (format, None) when something fits, (None, size_mb) when nothing HD fits,
    and (None, None) when the sizes are unknown. Nothing is ever re-encoded.
    """
    def size(f):
        return f.get("filesize") or (f.get("filesize_approx") or 0) * 1.05

    def short_side(f):
        return min(f.get("width") or 0, f.get("height") or 0) or f.get("height") or 0

    formats = (info or {}).get("formats") or []
    videos = [f for f in formats if f.get("url") and f.get("ext") == "mp4" and f.get("vcodec") not in (None, "none") and f.get("acodec") in (None, "none")]
    audios = [f for f in formats if f.get("url") and f.get("ext") == "m4a" and f.get("acodec") not in (None, "none") and f.get("vcodec") in (None, "none") and size(f)]
    if not videos or not audios:
        return None, None
    audio = max(audios, key=lambda f: (f.get("language_preference") or -1, "drc" not in str(f.get("format_id")), f.get("abr") or f.get("tbr") or 0))
    floor = min(720, max(short_side(f) for f in videos))
    videos = [f for f in videos if short_side(f) >= floor]
    if not all(size(f) for f in videos):
        return None, None
    fitting = [f for f in videos if size(f) + size(audio) <= limit]
    if not fitting:
        return None, (min(size(f) for f in videos) + size(audio)) / (1024 * 1024)
    best = max(fitting, key=lambda f: (str(f.get("vcodec")).startswith("avc"), short_side(f), f.get("fps") or 0, f.get("tbr") or 0))
    return f"{best['format_id']}+{audio['format_id']}", None


async def execute_pending_audio_download(session: dict, bot, status_msg=None):
    """Execute audio extraction and send to chat after user clicks MP3 confirmation button."""
    url = session["url"]
    clean_target_url = session["clean_url"]
    chat_id = session["chat_id"]
    orig_msg_id = session.get("orig_msg_id")
    caption = session.get("caption") or ""
    info = session.get("info")

    temp_id = int(time.time() * 1000)
    temp_dir = get_fast_temp_dir()
    os.makedirs(temp_dir, exist_ok=True)

    dur = (info.get("duration") if info else None)
    if dur and dur > 3600:
        audio_quality = "64K"
    elif dur and dur > 1800:
        audio_quality = "96K"
    else:
        audio_quality = "128K"

    cmd_audio = [
        "yt-dlp",
        "--no-playlist",
        "--no-warnings",
        "-N", "4",
        "-x",
        "--audio-format", "mp3",
        "--audio-quality", audio_quality,
        "-o", os.path.join(temp_dir, f"dl_{temp_id}.%(ext)s"),
    ]
    if (info or {}).get("_used_cookies") and has_active_cookies():
        cmd_audio.extend(["--cookies", COOKIES_FILE_PATH])
    if site_of(clean_target_url) == "youtube":
        cmd_audio.extend(["--extractor-args", "youtube:player_client=default,ios"])
    else:
        cmd_audio.extend(get_aria2c_cmd_args())
    source_args = await asyncio.to_thread(ytdlp_source_args, clean_target_url, info, temp_dir, temp_id)
    cmd_audio.extend(source_args)

    log.info("Starting requested yt-dlp audio download for %s (quality=%s)", clean_target_url, audio_quality)
    actual_file = None
    try:
        proc_aud = await run_ytdlp(cmd_audio, timeout=180)
        if proc_aud.returncode != 0:
            log.warning("yt-dlp requested audio failed (code %d) for %s: %s", proc_aud.returncode, clean_target_url, proc_aud.stderr.strip()[-300:])

        for fn in os.listdir(temp_dir):
            if fn.startswith(f"dl_{temp_id}") and not fn.endswith((".part", ".ytdl", ".temp", ".tmp")):
                fp = os.path.join(temp_dir, fn)
                if os.path.isfile(fp) and os.path.getsize(fp) > 0:
                    actual_file = fp
                    break

        if not actual_file:
            log.warning("yt-dlp audio download failed for %s", url)
            if status_msg:
                try:
                    await status_msg.edit_text(f"⚠️ Maaf, gagal mengekstrak audio dari link ini. Link asli: {url}", reply_markup=None)
                except Exception:
                    pass
            return

        filesize = os.path.getsize(actual_file)
        if filesize > 50 * 1024 * 1024:
            if status_msg:
                try:
                    await status_msg.edit_text(f"⚠️ Ukuran file audio juga melebihi batas 50 MB ({filesize // (1024*1024)} MB). Link asli: {url}", reply_markup=None)
                except Exception:
                    pass
            return

        if status_msg:
            try:
                await status_msg.edit_text("⏳ Sedang mengunggah audio ke Telegram...")
            except Exception:
                pass

        w, h, duration_val, thumb_bytes = await asyncio.to_thread(extract_video_meta_and_thumb_file, actual_file)
        thumb_file = io.BytesIO(thumb_bytes) if thumb_bytes else None
        if thumb_file:
            thumb_file.name = "thumb.jpg"

        audio_title = (info.get("title") if info else None) or "Audio Track"
        audio_performer = (info.get("uploader") or info.get("creator") if info else None) or ""

        sent = None
        with open(actual_file, "rb") as af:
            try:
                sent = await bot.send_audio(
                    chat_id=chat_id,
                    audio=af,
                    caption=caption,
                    parse_mode=ParseMode.HTML,
                    duration=duration_val,
                    thumbnail=thumb_file,
                    title=audio_title,
                    performer=audio_performer,
                    reply_to_message_id=orig_msg_id,
                    read_timeout=180.0,
                    write_timeout=180.0,
                )
            except Exception as e_reply:
                log.info("send_audio with reply_to_message_id failed (%s), sending without reply", e_reply)
                af.seek(0)
                if thumb_file:
                    thumb_file.seek(0)
                sent = await bot.send_audio(
                    chat_id=chat_id,
                    audio=af,
                    caption=caption,
                    parse_mode=ParseMode.HTML,
                    duration=duration_val,
                    thumbnail=thumb_file,
                    title=audio_title,
                    performer=audio_performer,
                    read_timeout=180.0,
                    write_timeout=180.0,
                )

        file_id = sent.audio.file_id if (sent and sent.audio) else ""
        if file_id:
            cache_set(session.get("cache_url", url), "audio", file_id, caption)
            log.info("Successfully uploaded and cached requested audio for %s (file_id=%s)", url, file_id)

        if status_msg:
            try:
                await status_msg.delete()
            except Exception:
                pass

    except Exception as exc:
        log.error("execute_pending_audio_download failed for %s: %s", url, exc)
        if status_msg:
            try:
                await status_msg.edit_text(f"⚠️ Terjadi kesalahan saat mengunggah audio: {exc}")
            except Exception:
                pass
    finally:
        for f in os.listdir(temp_dir):
            if f.startswith(f"dl_{temp_id}") or f == f"info_{temp_id}.json":
                try:
                    os.remove(os.path.join(temp_dir, f))
                except OSError:
                    pass


async def download_and_send_via_ytdlp(
    url: str,
    message,
    caption: str,
    status_msg=None,
    max_mb: int = 49,
    info: dict | None = None,
    full_html: str | None = None,
) -> bool:
    """Download video/audio directly using yt-dlp with best quality under 50MB and upload to Telegram."""
    if status_msg:
        async def _edit_dl_status():
            try:
                await status_msg.edit_text("⏳ Sedang mengunduh media...")
            except Exception:
                pass
        asyncio.create_task(_edit_dl_status())

    # Clean playlist / radio parameters from YouTube URL if any
    is_yt = site_of(url) == "youtube"
    is_ig = site_of(url) == "instagram"
    clean_target_url = (info.get("canonical_url") or url) if info else url
    if is_yt:
        m_short = re.search(r"youtube\.com/shorts/([A-Za-z0-9_-]+)", clean_target_url)
        if m_short:
            clean_target_url = f"https://www.youtube.com/watch?v={m_short.group(1)}"
        else:
            clean_target_url = re.sub(r"[?&](?:si|list|start_radio|index)=[^&]*", "", clean_target_url)
            if "?" not in clean_target_url and "&" in clean_target_url:
                clean_target_url = clean_target_url.replace("&", "?", 1)
            clean_target_url = clean_target_url.rstrip("?&")

    temp_id = int(time.time() * 1000)
    temp_dir = get_fast_temp_dir()
    os.makedirs(temp_dir, exist_ok=True)
    out_template = os.path.join(temp_dir, f"dl_{temp_id}.%(ext)s")
    final_mp4 = os.path.join(temp_dir, f"dl_{temp_id}.mp4")

    def find_completed_media(temp_dir_path: str, tid: int) -> str | None:
        if os.path.exists(final_mp4) and os.path.getsize(final_mp4) > 0:
            return final_mp4
        candidates = []
        for fn in os.listdir(temp_dir_path):
            if fn.startswith(f"dl_{tid}") and not fn.endswith((".part", ".ytdl", ".temp", ".tmp")):
                fp = os.path.join(temp_dir_path, fn)
                if os.path.isfile(fp) and os.path.getsize(fp) > 0:
                    candidates.append(fp)
        if candidates:
            # Prefer mp4 if exists, else largest completed file
            for c in candidates:
                if c.endswith(".mp4"):
                    return c
            return max(candidates, key=os.path.getsize)
        return None

    # Step 1: Pre-check duration or known filesize
    info_size = (info.get("filesize") or info.get("filesize_approx")) if info else None
    fit_format, fit_mb = pick_ytdlp_format(info)
    is_oversized_precheck = False
    detected_mb = None

    if info and info.get("duration") and info["duration"] > 1800:
        is_oversized_precheck = True
        log.info("Media duration is %ds (>1800s). Prompting user for audio confirmation for %s", info["duration"], url)
    elif fit_mb or (info_size and info_size > 50 * 1024 * 1024 and not fit_format):
        is_oversized_precheck = True
        detected_mb = fit_mb or info_size / (1024 * 1024)
        log.info("Media info filesize is %.1fMB (>50MB). Prompting user for audio confirmation for %s", detected_mb, url)

    if is_oversized_precheck:
        return await prompt_large_video_audio_fallback(
            url=url,
            clean_target_url=clean_target_url,
            message=message,
            caption=caption,
            status_msg=status_msg,
            info=info,
            detected_size_mb=detected_mb,
        )

    actual_file = None
    try:
        # Format selector: best source quality without downscaling/transcoding
        format_spec = (
            "bestvideo[ext=mp4]+bestaudio[ext=m4a]/"
            "bestvideo+bestaudio/"
            "best"
        )
        if fit_format:
            format_spec = f"{fit_format}/{format_spec}"
        source_args = await asyncio.to_thread(ytdlp_source_args, clean_target_url, info, temp_dir, temp_id)
        cmd_video = [
            "yt-dlp",
            "--no-playlist",
            "--no-warnings",
            "-N", "4",
            "--buffer-size", "1024K",
            "-f", format_spec,
            "--merge-output-format", "mp4",
            "--postprocessor-args", "ffmpeg:-c copy",
            "-o", out_template,
        ]
        if is_yt:
            cmd_video.extend(["--extractor-args", "youtube:player_client=default,ios"])
        else:
            cmd_video.extend(["--concurrent-fragments", "4", "--http-chunk-size", "10M"])
            cmd_video.extend(get_aria2c_cmd_args())
        if (info or {}).get("_used_cookies") and has_active_cookies():
            cmd_video.extend(["--cookies", COOKIES_FILE_PATH])
        cmd_video.extend(source_args)

        log.info("Starting yt-dlp video download for %s", clean_target_url)
        thumb_task = spawn(fetch_thumbnail(info["thumbnail"])) if info and info.get("thumbnail") else None
        proc_v = await run_ytdlp(cmd_video, timeout=60)
        if proc_v.returncode != 0:
            log.warning("yt-dlp video download returned code %d for %s: %s", proc_v.returncode, clean_target_url, proc_v.stderr.strip()[-300:])
        actual_file = find_completed_media(temp_dir, temp_id)

        # General format fallback if primary format spec produced no file
        if not actual_file:
            log.info("yt-dlp primary video format failed, trying general format fallback for %s", clean_target_url)
            cmd_fallback = [
                "yt-dlp",
                "--no-playlist",
                "--no-warnings",
                "-f", "bestvideo+bestaudio/best",
                "--merge-output-format", "mp4",
                "--postprocessor-args", "ffmpeg:-c copy",
                "-o", out_template,
            ]
            if is_yt:
                cmd_fallback.extend(["--extractor-args", "youtube:player_client=default,ios"])
            else:
                cmd_fallback.extend(get_aria2c_cmd_args())
            if (info or {}).get("_used_cookies") and has_active_cookies():
                cmd_fallback.extend(["--cookies", COOKIES_FILE_PATH])
            cmd_fallback.extend(source_args)
            proc_fb = await run_ytdlp(cmd_fallback, timeout=60)
            if proc_fb.returncode != 0:
                log.warning("yt-dlp fallback download returned code %d for %s: %s", proc_fb.returncode, clean_target_url, proc_fb.stderr.strip()[-300:])
            actual_file = find_completed_media(temp_dir, temp_id)

        # Check if downloaded video exceeds 50MB -> prompt user
        if actual_file and os.path.exists(actual_file):
            filesize = os.path.getsize(actual_file)
            if filesize > 50 * 1024 * 1024:
                log.info("Downloaded video is %.2fMB (>50MB). Prompting user for audio confirmation for %s", filesize / (1024 * 1024), url)
                try:
                    os.remove(actual_file)
                except OSError:
                    pass
                actual_file = None
                return await prompt_large_video_audio_fallback(
                    url=url,
                    clean_target_url=clean_target_url,
                    message=message,
                    caption=caption,
                    status_msg=status_msg,
                    info=info,
                    detected_size_mb=filesize / (1024 * 1024),
                )

        if not actual_file:
            log.warning("yt-dlp video download returned no file for %s. Attempting audio fallback.", url)
            cmd_audio = [
                "yt-dlp",
                "--no-playlist",
                "--no-warnings",
                "-N", "4",
                "-x",
                "--audio-format", "mp3",
                "--audio-quality", "128K",
                "-o", os.path.join(temp_dir, f"dl_{temp_id}.%(ext)s"),
            ]
            if is_yt:
                cmd_audio.extend(["--extractor-args", "youtube:player_client=default,ios"])
            else:
                cmd_audio.extend(get_aria2c_cmd_args())
            if (info or {}).get("_used_cookies") and has_active_cookies():
                cmd_audio.extend(["--cookies", COOKIES_FILE_PATH])
            cmd_audio.extend(source_args)
            proc_a = await run_ytdlp(cmd_audio, timeout=120)
            if proc_a.returncode != 0:
                log.warning("yt-dlp audio download returned code %d for %s: %s", proc_a.returncode, clean_target_url, proc_a.stderr.strip()[-300:])
            actual_file = find_completed_media(temp_dir, temp_id)
            if actual_file and os.path.getsize(actual_file) > 50 * 1024 * 1024:
                size_mb = os.path.getsize(actual_file) / (1024 * 1024)
                try:
                    os.remove(actual_file)
                except OSError:
                    pass
                actual_file = None
                return await prompt_large_video_audio_fallback(
                    url=url,
                    clean_target_url=clean_target_url,
                    message=message,
                    caption=caption,
                    status_msg=status_msg,
                    info=info,
                    detected_size_mb=size_mb,
                )

        if not actual_file:
            log.warning("All yt-dlp download attempts failed for %s", url)
            return False

        filesize = os.path.getsize(actual_file)
        log.info("Downloaded %s successfully (size: %.2f MB)", actual_file, filesize / (1024 * 1024))

        if filesize > 50 * 1024 * 1024:
            return await prompt_large_video_audio_fallback(
                url=url,
                clean_target_url=clean_target_url,
                message=message,
                caption=caption,
                status_msg=status_msg,
                info=info,
                detected_size_mb=filesize / (1024 * 1024),
            )

        up_status = None
        if status_msg:
            async def _edit_up_status():
                try:
                    await status_msg.edit_text("⏳ Sedang mengunggah media ke Telegram...")
                except Exception:
                    pass
            up_status = spawn(_edit_up_status())  # the upload does not wait for this

        # Probe media: inspect width, height, duration, thumbnail
        w, h, dur, thumb_bytes = None, None, None, None
        if info:
            w = info.get("width")
            h = info.get("height")
            if info.get("duration"):
                try:
                    dur = int(float(info["duration"]))
                except (ValueError, TypeError):
                    pass

        # If metadata is missing, probe with ffprobe
        if not w or not h or not dur:
            w_p, h_p, dur_p, tb_p = await asyncio.to_thread(extract_video_meta_and_thumb_file, actual_file)
            w = w or w_p
            h = h or h_p
            dur = dur or dur_p
            thumb_bytes = tb_p
        elif thumb_task:
            # Fetched while the video was downloading, instead of a slow ffmpeg frame decode
            thumb_bytes = await thumb_task

        if not thumb_bytes and (w and h):
            # Fallback to ffmpeg thumbnail only if still no thumbnail
            try:
                _, _, _, thumb_bytes = await asyncio.to_thread(extract_video_meta_and_thumb_file, actual_file)
            except Exception:
                pass

        thumb_file = io.BytesIO(thumb_bytes) if thumb_bytes else None
        if thumb_file:
            thumb_file.name = "thumb.jpg"

        # If the file has NO video stream (audio-only, e.g. mp3/m4a/opus/f251): Send as Telegram Audio!
        is_audio_only = (w is None or h is None) or actual_file.lower().endswith((".mp3", ".m4a", ".ogg", ".opus", ".wav", ".aac"))

        if is_audio_only:
            log.info("File has no video stream. Sending as Telegram Audio for %s", url)
            audio_title = (info.get("title") if info else None) or "Audio Track"
            audio_performer = (info.get("uploader") or info.get("creator") if info else None) or ""
            with open(actual_file, "rb") as af:
                sent = await message.reply_audio(
                    audio=af,
                    caption=caption,
                    parse_mode=ParseMode.HTML,
                    duration=dur,
                    thumbnail=thumb_file,
                    title=audio_title,
                    performer=audio_performer,
                    read_timeout=180.0,
                    write_timeout=180.0,
                )
            file_id = sent.audio.file_id if sent.audio else ""
            if file_id:
                cache_set(url, "audio", file_id, caption)
                log.info("Successfully uploaded and cached audio for %s (file_id=%s)", url, file_id)
        else:
            if full_html and status_msg:
                if up_status:
                    await up_status  # a late "uploading" text must not overwrite the finished post
                extra = {k: v for k, v in (("width", w), ("height", h), ("duration", dur)) if v}
                extra["supports_streaming"] = True
                with open(actual_file, "rb") as vf:
                    uploads = {"file0": InputFile(vf, filename=os.path.basename(actual_file))}
                    if thumb_bytes:
                        uploads["thumb0"] = InputFile(thumb_bytes, filename="thumb0.jpg")
                        extra["thumbnail"] = "attach://thumb0"
                    result = await _send_rich(
                        message, [{"kind": "video", "file_id": "attach://file0", "extra": extra}], full_html, url, status_msg, uploads=uploads)
                if result:
                    kind, file_id = rich_file(result)
                    if file_id:
                        cache_set(url, kind, file_id, caption, full_html)
                    return True

            with open(actual_file, "rb") as vf:
                sent = await message.reply_video(
                    video=vf,
                    caption=caption,
                    parse_mode=ParseMode.HTML,
                    width=w,
                    height=h,
                    duration=dur,
                    thumbnail=thumb_file,
                    supports_streaming=True,
                    read_timeout=180.0,
                    write_timeout=180.0,
                )
            file_id = sent.video.file_id if sent.video else ""
            if file_id:
                cache_set(url, "video", file_id, caption, full_html)
                log.info("Successfully uploaded and cached video for %s (file_id=%s)", url, file_id)
                if full_html:
                    await send_rich_post(
                        message, [{"kind": "video", "file_id": file_id}], full_html, url, replace_ids=[sent.message_id]
                    )

        if status_msg:
            try:
                await status_msg.delete()
            except Exception:
                pass

        return True

    except Exception as e:
        log.error("download_and_send_via_ytdlp exception for %s: %s", url, e)
        return False
    finally:
        for f in os.listdir(temp_dir):
            if f.startswith(f"dl_{temp_id}") or f == f"info_{temp_id}.json":
                try:
                    os.remove(os.path.join(temp_dir, f))
                except OSError:
                    pass


async def process_link(url: str, message, context: ContextTypes.DEFAULT_TYPE, info_task: asyncio.Task | None = None):
    log.info("Processing link: %s", url)
    started = time.monotonic()

    if youtube_music_track(url):
        await prompt_music_or_video(url, message)
        return

    if SHORT_LINK_RE.search(url) and _short_link_id(url) not in SHORT_LINKS:
        await asyncio.to_thread(resolve_short_link, url)  # finds the post in the cache; the extractors reuse it too
        save_short_link(url)

    # Fast-path cache hit: skip sending/deleting status placeholder completely (~1.4s faster)
    cached = cache_get(url)
    if cached:
        log.info("Cache hit (fast path) for %s", url)
        if await resend_cached(cached, message, url, None):
            return

    # Send status message concurrently with extraction so ~700ms Telegram RTT does not delay extract_info()
    async def _send_status_msg():
        for attempt in range(2):
            try:
                return await message.reply_text(
                    "⏳ Sedang memproses media...",
                    connect_timeout=4.0,
                    read_timeout=6.0,
                    write_timeout=6.0,
                )
            except Exception as e:
                if attempt == 0:
                    log.info("Status message attempt 1 failed (%s), retrying immediately...", e)
                    await asyncio.sleep(0.2)
                else:
                    log.warning("Could not send status message after retry: %s", e)
        return None

    status_task = asyncio.create_task(_send_status_msg())

    async def _await_status_task():
        try:
            return await asyncio.wait_for(asyncio.shield(status_task), timeout=2.0)
        except Exception:
            return None

    # Trigger native Telegram chat action in background task so network latency does not block status message
    try:
        asyncio.create_task(context.bot.send_chat_action(chat_id=message.chat_id, action=ChatAction.UPLOAD_DOCUMENT))
    except Exception as e:
        log.debug("send_chat_action notice: %s", e)

    try:
        # Hard watchdog per link. Must outlast one full download plus a ~49 MB upload from a home connection.
        await asyncio.wait_for(
            _process_link_internal(url, message, context, status_task=status_task, info_task=info_task),
            timeout=LINK_TIMEOUT
        )
        log.info("⏱ total %.1fs %s", time.monotonic() - started, url)
    except asyncio.TimeoutError:
        log.warning("process_link watchdog timed out after %.0fs for %s", LINK_TIMEOUT, url)
        status_msg = await _await_status_task()
        if status_msg:
            try:
                await status_msg.edit_text(f"⚠️ Waktu pemrosesan habis (server sumber lambat/timeout). Link asli: {url}")
            except Exception:
                pass
    except Exception as exc:
        log.error("Unexpected error in process_link: %s", exc)
        status_msg = await _await_status_task()
        if status_msg:
            try:
                await status_msg.delete()
            except Exception:
                pass


async def _process_link_internal(url: str, message, context: ContextTypes.DEFAULT_TYPE, status_msg=None, status_task=None, info_task=None):
    async def _resolve_status():
        nonlocal status_msg
        if status_msg is None and status_task is not None:
            try:
                status_msg = await status_task
            except Exception:
                status_msg = None
        return status_msg

    try:
        info = await info_task if info_task else None  # analysed while the user was choosing
        async with PROCESS_LOCK:
            cached = cache_get(url)
            if cached:
                log.info("Cache hit after lock for %s", url)
                await _resolve_status()
                if await resend_cached(cached, message, url, status_msg):
                    return

            if info is None:
                t_extract = time.monotonic()
                info = await asyncio.to_thread(extract_info, url)
                log.info("⏱ ekstraksi %.1fs %s", time.monotonic() - t_extract, url)
            if COURTESY_DELAY > 0:
                await asyncio.sleep(COURTESY_DELAY)

        await _resolve_status()

        if info is None:
            log.warning("No extractor worked for %s", url)
            if site_of(url) == "instagram":
                group_text = (
                    "🔒 Konten Instagram ini nggak bisa diambil. Kemungkinan akunnya privat, dibatasi umur, "
                    f"atau Instagram lagi membatasi akses.\nLink asli: {url}"
                )
                if status_msg:
                    await status_msg.edit_text(group_text)
                else:
                    await message.reply_text(group_text)
            elif site_of(url) == "facebook":
                err_text = f"⚠️ Maaf, tidak dapat mengekstrak media dari link Facebook ini (konten mungkin bersifat privat, telah dihapus, atau memerlukan login Facebook). Link asli: {url}"
                if status_msg:
                    await status_msg.edit_text(err_text)
                else:
                    await message.reply_text(err_text)
            elif site_of(url) == "tiktok":
                err_text = f"⚠️ Maaf, tidak dapat mengambil media dari link TikTok ini (video/foto mungkin bersifat privat, telah dihapus oleh pengunggah, atau server sedang membatasi akses). Link: {url}"
                if status_msg:
                    await status_msg.edit_text(err_text)
                else:
                    await message.reply_text(err_text)
            else:
                err_text = f"⚠️ Maaf, tidak dapat mengekstrak media dari link ini: {url}"
                if status_msg:
                    await status_msg.edit_text(err_text)
                else:
                    await message.reply_text(err_text)
            return

        if info.get("_kind") == "error":
            err_msg = info.get("error_message") or f"⚠️ Tidak dapat memproses link: {url}"
            if status_msg:
                await status_msg.edit_text(err_msg, parse_mode=ParseMode.HTML)
            else:
                await message.reply_text(err_msg, parse_mode=ParseMode.HTML)
            return

        # 1. Handle Text-Only Post / Discussion
        if info.get("_kind") == "text":
            text_caption = format_caption(info, url)
            no_prev = get_no_preview_kwargs()
            try:
                if status_msg:
                    await status_msg.edit_text(
                        text=text_caption,
                        parse_mode=ParseMode.HTML,
                        **no_prev,
                    )
                    sent_id = status_msg.message_id
                else:
                    sent = await message.reply_text(
                        text=text_caption,
                        parse_mode=ParseMode.HTML,
                        **no_prev,
                    )
                    sent_id = sent.message_id
                cache_set(url, "text", str(sent_id), text_caption)
                log.info("Successfully sent text-only post for %s", url)
                return
            except Exception as e:
                log.warning("Failed to send text post: %s", e)
                if status_msg:
                    await status_msg.edit_text(text=text_caption, **no_prev)
                else:
                    await message.reply_text(text=text_caption, **no_prev)
                return

        caption = format_caption(info, url)
        full_html = format_full_caption(info, url)

        # 2. Handle Multi-Image Album / Carousel
        if info.get("_kind") == "album":
            items = info.get("items", [])
            if len(items) == 1:
                info = {
                    "url": items[0]["url"],
                    "_kind": items[0]["kind"],
                    "title": info.get("title"),
                    "description": info.get("description"),
                    "uploader": info.get("uploader"),
                    "audio_url": info.get("audio_url"),
                    "audio_title": info.get("audio_title"),
                    "audio_artist": info.get("audio_artist"),
                    "audio_start_ms": info.get("audio_start_ms"),
                    "audio_duration_ms": info.get("audio_duration_ms"),
                }
            else:
                items = items[:ALBUM_LIMIT]
                log.info("Sending album with %d media items for %s", len(items), url)
                album_html = format_full_caption(info, url, always=True)
                cache_items = await send_album_carousel(message, items, album_html, url, status_msg)
                in_carousel = cache_items is not None
                sent_count = len(cache_items or [])
                if not in_carousel:
                    try:
                        sent_msgs = await send_album(message, items, caption)
                    except Exception as e:
                        log.error("Album failed for %s: %s", url, e)
                        err_msg = f"⚠️ Maaf, gagal memuat album media. Link asli: {url}"
                        if status_msg:
                            await status_msg.edit_text(err_msg)
                        else:
                            await message.reply_text(err_msg)
                        return
                    sent_count = len(sent_msgs)
                    cache_items = []
                    for sm in sent_msgs:
                        if sm.photo:
                            cache_items.append({"kind": "photo", "file_id": sm.photo[-1].file_id})
                        elif sm.video:
                            cache_items.append({"kind": "video", "file_id": sm.video.file_id})
                complete = len(cache_items) == len(items) and all(x["file_id"] for x in cache_items)
                if complete:  # never cache an incomplete album
                    cache_set_album(url, [{"kind": x["kind"], "file_id": x["file_id"]} for x in cache_items], caption, album_html)
                    remember_album(url, [{**it, "file_id": x["file_id"]} for it, x in zip(items, cache_items)])
                if not in_carousel and len(cache_items) == sent_count:
                    # The upload gave us file_ids; now show them as one carousel instead of loose photos
                    in_carousel = bool(await send_rich_post(
                        message, cache_items, album_html, url,
                        status_msg=status_msg if complete else None,
                        replace_ids=[sm.message_id for sm in sent_msgs],
                        reply_markup=album_closed_markup(album_token(url)) if complete else None,
                    ))
                    status_used = in_carousel and complete
                else:
                    status_used = in_carousel
                log.info("Successfully sent album (%d of %d items) for %s", sent_count, len(items), url)
                if sent_count < len(items):
                    note = f"⚠️ {len(items) - sent_count} dari {len(items)} media di album ini gagal dimuat. Link asli: {url}"
                    if status_msg and not status_used:
                        await status_msg.edit_text(note)
                    else:
                        await message.reply_text(note)
                elif status_msg and not status_used:
                    try:
                        await status_msg.delete()
                    except Exception:
                        pass
                if info.get("audio_url"):
                    photo_urls = [it["url"] for it in items if it.get("kind") == "photo"]
                    if photo_urls:
                        await prompt_photo_music_conversion(url, photo_urls, info, message, caption)
                return

        # 3. Handle Single Item (Animation / Video / Photo)
        platform = detect_platform_name(url)
        is_youtube = platform == "youtube"

        # Try to find a direct progressive stream (including YouTube progressive formats like format 18)
        direct = pick_direct_url(info)
        direct_url_low = (direct.get("url") or "").lower() if direct else ""
        if direct and (
            ("tiktok.com" in direct_url_low and "webapp" in direct_url_low)
            or bool(direct.get("cookies") and "tiktok" in direct_url_low)
        ):
            log.info("Cookie-gated TikTok yt-dlp stream detected; jumping straight to yt-dlp download for %s", url)
            direct = None
        filesize = direct.get("filesize") if direct else None

        # If direct progressive stream is None (e.g. YouTube DASH video requiring audio/video merge): fallback to yt-dlp
        if direct is None:
            log.info("Direct progressive stream not available. Trying yt-dlp downloader for %s", url)
            target_dl = (info.get("canonical_url") or url) if info else url
            success = await download_and_send_via_ytdlp(target_dl, message, caption, status_msg, info=info, full_html=full_html)
            if not success:
                err_msg = f"⚠️ Maaf, gagal mengunduh media dari link ini. Link asli: {url}"
                if status_msg:
                    await status_msg.edit_text(err_msg)
                else:
                    await message.reply_text(err_msg)
            return

        kind = info.get("_kind", "photo")
        ext = direct.get("ext") or info.get("ext") or ""
        if direct.get("format_id") in ("1", "2", "3") or direct.get("vcodec"):
            kind = "video"
        elif ext == "gif" or direct["url"].lower().endswith(".gif"):
            kind = "animation"

        relay_url = build_relay_url(direct["url"], kind, ext)
        width = direct.get("width") or (info.get("width") if info else None) or None
        height = direct.get("height") or (info.get("height") if info else None) or None
        duration = int(direct["duration"]) if direct.get("duration") else None

        thumb_input = None
        if direct.get("thumbnail"):
            thumb_input = build_relay_url(direct["thumbnail"], "photo", "jpg")

        log.info("Generated relay URL (kind=%s, ext=%s, w=%s, h=%s, dur=%s)", kind, ext, width, height, duration)

        file_id = ""
        was_edited = False
        sent = cloud_res = None

        can_try_relay = not filesize or filesize <= MAX_RELAY_BYTES

        # Long text: turn the status message straight into the folded version, so the normal one never shows up first.
        rich_id = None
        if full_html and status_msg:
            extra = {k: v for k, v in (("width", width), ("height", height), ("duration", duration)) if v}
            folded = await send_folded(
                message, kind, direct["url"], relay_url if can_try_relay else None, extra, full_html, url, status_msg)
            if folded:
                rich_id, kind, file_id = folded
                was_edited = True

        # Tier 1: Cloudflare Worker Cloud-Upload (True Zero-Download up to 50MB in ~1.5s)
        # Directly downloads from CDN via Cloudflare 10 Gbps and multipart-uploads to Telegram editMessageMedia.
        if not file_id and not was_edited and WORKER_BASE_URL and direct and direct.get("url") and (not filesize or filesize <= 50 * 1024 * 1024):
            status_id = status_msg.message_id if status_msg else None
            cloud_res = await cloud_upload_via_worker(
                media_url=direct["url"],
                chat_id=message.chat_id,
                caption=caption,
                kind=kind,
                duration=duration,
                width=width,
                height=height,
                thumbnail_url=direct.get("thumbnail"),
                status_msg_id=status_id,
                filesize=filesize,
            )
            if cloud_res:
                file_id = cloud_res.get("file_id", "")
                if status_id and cloud_res.get("message_id") == status_id:
                    was_edited = True
                elif status_msg:
                    try:
                        await status_msg.delete()
                    except Exception:
                        pass
                    status_msg = None

        # Tier 2: Direct URL Relay via Telegram Bot API (if Cloud-Upload was skipped or failed, and <= MAX_RELAY_BYTES)
        url_fetch_failed = False
        if not file_id and not was_edited and can_try_relay and status_msg:
            try:
                if kind == "photo":
                    sent = await status_msg.edit_media(
                        media=InputMediaPhoto(
                            media=relay_url,
                            caption=caption,
                            parse_mode=ParseMode.HTML,
                        ),
                        read_timeout=60.0,
                        write_timeout=60.0,
                    )
                    file_id = sent.photo[-1].file_id if sent.photo else ""
                    was_edited = True
                    log.info("In-place editMessageMedia succeeded for photo: %s", url)
                elif kind == "video":
                    sent = await status_msg.edit_media(
                        media=InputMediaVideo(
                            media=relay_url,
                            caption=caption,
                            parse_mode=ParseMode.HTML,
                            width=width,
                            height=height,
                            duration=duration,
                            supports_streaming=True,
                        ),
                        read_timeout=90.0,
                        write_timeout=90.0,
                    )
                    file_id = sent.video.file_id if sent.video else (sent.document.file_id if sent.document else "")
                    was_edited = True
                    log.info("In-place editMessageMedia succeeded for video: %s", url)
                elif kind == "animation":
                    sent = await status_msg.edit_media(
                        media=InputMediaAnimation(
                            media=relay_url,
                            caption=caption,
                            parse_mode=ParseMode.HTML,
                            width=width,
                            height=height,
                            duration=duration,
                        ),
                        read_timeout=90.0,
                        write_timeout=90.0,
                    )
                    file_id = sent.animation.file_id if sent.animation else (sent.document.file_id if sent.document else "")
                    was_edited = True
                    log.info("In-place editMessageMedia succeeded for animation: %s", url)
            except Exception as e_edit:
                err_str = str(e_edit).lower()
                if "failed to get http url content" in err_str or "wrong type" in err_str or "bad request" in err_str:
                    url_fetch_failed = True
                log.info("edit_media in-place fallback to direct send: %s", e_edit)

        # Tier 2 Fallback: Direct reply send if not edited in-place (and URL fetch did not fail)
        if can_try_relay and not was_edited and not file_id and not url_fetch_failed:
            try:
                if kind == "animation":
                    sent = await message.reply_animation(
                        animation=relay_url,
                        caption=caption,
                        parse_mode=ParseMode.HTML,
                        width=width,
                        height=height,
                        duration=duration,
                        read_timeout=90.0,
                        write_timeout=90.0,
                    )
                    file_id = sent.animation.file_id if sent.animation else (sent.document.file_id if sent.document else "")
                elif kind == "video":
                    sent = await message.reply_video(
                        video=relay_url,
                        caption=caption,
                        parse_mode=ParseMode.HTML,
                        width=width,
                        height=height,
                        duration=duration,
                        supports_streaming=True,
                        read_timeout=90.0,
                        write_timeout=90.0,
                    )
                    file_id = sent.video.file_id if sent.video else (sent.document.file_id if sent.document else "")
                else:
                    sent = await message.reply_photo(
                        photo=relay_url,
                        caption=caption,
                        parse_mode=ParseMode.HTML,
                        read_timeout=60.0,
                        write_timeout=60.0,
                    )
                    file_id = sent.photo[-1].file_id if sent.photo else ""
            except Exception as e:
                if "Timed out" in str(e) or isinstance(e, TimedOut):
                    log.warning("Direct URL relay request timed out on client, Telegram server is processing the URL in background: %s", e)
                    if status_msg:
                        try:
                            await status_msg.delete()
                        except Exception:
                            pass
                    return

                log.warning("Direct URL relay failed for %s: %s (will try buffer fallback)", url, e)

        # Tier 3: Stream Buffer Upload in RAM Fallback (if Tier 1 & Tier 2 failed or skipped)
        if not file_id and not was_edited:
            uploaded = False
            try:
                fetch_url = direct["url"] if (url_fetch_failed and direct and direct.get("url")) else relay_url
                r = await asyncio.to_thread(HTTP_SESSION.get, fetch_url, timeout=35)
                if (r.status_code != 200 or not r.content) and direct and direct.get("url") and fetch_url != direct["url"]:
                    log.info("Relay URL fetch failed (%d), falling back to direct URL fetch for %s", r.status_code, url)
                    r = await asyncio.to_thread(HTTP_SESSION.get, direct["url"], headers={"User-Agent": "Mozilla/5.0"}, timeout=35)
                if r.status_code == 200 and r.content:
                    thumb_file = None
                    if direct and direct.get("thumbnail"):
                        try:
                            r_th = await asyncio.to_thread(HTTP_SESSION.get, direct["thumbnail"], headers={"User-Agent": "Mozilla/5.0"}, timeout=5)
                            if r_th.status_code == 200 and r_th.content:
                                thumb_file = io.BytesIO(r_th.content)
                                thumb_file.name = "thumb.jpg"
                        except Exception:
                            thumb_file = None

                    buf = io.BytesIO(r.content)
                    buf.name = f"media.{'mp4' if kind == 'video' else ('gif' if kind == 'animation' else 'jpg')}"
                    if kind == "video":
                        if (not width or not height) and r.content:
                            p_w, p_h, p_dur, p_thumb = await asyncio.to_thread(extract_video_meta_and_thumb, r.content)
                            if p_w and p_h:
                                width, height = p_w, p_h
                            if p_dur and not duration:
                                duration = p_dur
                            if p_thumb and not thumb_file:
                                thumb_file = io.BytesIO(p_thumb)
                                thumb_file.name = "thumb.jpg"
                        sent = await message.reply_video(
                            video=buf,
                            caption=caption,
                            parse_mode=ParseMode.HTML,
                            width=width,
                            height=height,
                            duration=duration,
                            thumbnail=thumb_file,
                            supports_streaming=True,
                            read_timeout=180.0,
                            write_timeout=180.0,
                        )
                        file_id = sent.video.file_id if sent.video else (sent.document.file_id if sent.document else "")
                        uploaded = True
                    elif kind == "animation":
                        sent = await message.reply_animation(
                            animation=buf,
                            caption=caption,
                            parse_mode=ParseMode.HTML,
                            width=width,
                            height=height,
                            duration=duration,
                            thumbnail=thumb_file,
                            read_timeout=180.0,
                            write_timeout=180.0,
                        )
                        file_id = sent.animation.file_id if sent.animation else (sent.document.file_id if sent.document else "")
                        uploaded = True
                    else:
                        if r.content[:4] == b"RIFF" and r.content[8:12] == b"WEBP":
                            try:
                                conv = await asyncio.to_thread(
                                    subprocess.run,
                                    ["ffmpeg", "-y", "-f", "webp", "-i", "pipe:0", "-frames:v", "1", "-q:v", "2", "-f", "image2pipe", "-vcodec", "mjpeg", "pipe:1"],
                                    input=r.content, capture_output=True, timeout=15,
                                )
                                if conv.returncode == 0 and conv.stdout:
                                    buf = io.BytesIO(conv.stdout)
                                    buf.name = "media.jpg"
                            except Exception:
                                pass
                        sent = await message.reply_photo(
                            photo=buf,
                            caption=caption,
                            parse_mode=ParseMode.HTML,
                            read_timeout=120.0,
                            write_timeout=120.0,
                        )
                        file_id = sent.photo[-1].file_id if sent.photo else ""
                        uploaded = True
            except Exception as e2:
                log.warning("Buffer upload fallback failed for %s: %s", url, e2)

            # Tier 3: yt-dlp Direct Download Fallback
            if not uploaded:
                target_dl_url = (info.get("canonical_url") or url) if info else url
                log.info("Trying yt-dlp direct download fallback for %s", target_dl_url)
                success = await download_and_send_via_ytdlp(target_dl_url, message, caption, status_msg, info=info, full_html=full_html)
                if not success:
                    err_msg = f"⚠️ Maaf, gagal memuat media. Link asli: {url}"
                    if status_msg:
                        await status_msg.edit_text(err_msg)
                    else:
                        await message.reply_text(err_msg)
                return

        if status_msg and not was_edited:
            try:
                await status_msg.delete()
            except Exception:
                pass


        if file_id:
            hd = instagram_hd(info, url) if kind == "video" else None
            cache_set(url, kind, file_id, caption, full_html, hd_side=hd[1] if hd else None)
            log.info("Successfully sent and cached media for %s (file_id=%s)", url, file_id)
            sent_id = rich_id or (cloud_res or {}).get("message_id") or getattr(sent, "message_id", None)
            if full_html and sent_id and not rich_id:
                sent_id = await send_rich_post(
                    message, [{"kind": kind, "file_id": file_id}], full_html, url, replace_ids=[sent_id]
                ) or sent_id
            if hd and sent_id:
                spawn(attach_hd_button(context.bot, message.chat_id, sent_id, *hd))
            if kind == "photo" and ORIGINAL_BUTTON and sent_id:
                spawn(attach_original_button(context.bot, message.chat_id, sent_id, direct["url"], url))
            if kind == "photo" and info.get("audio_url"):
                await prompt_photo_music_conversion(url, [direct["url"]], info, message, caption)

    except Exception as exc:
        log.error("Unexpected error in process_link: %s", exc)
        try:
            await asyncio.wait_for(_resolve_status(), timeout=2.0)
        except Exception:
            pass
        if status_msg:
            try:
                await status_msg.delete()
            except Exception:
                pass


def album_chunks(items: list[dict]) -> list[list[dict]]:
    """Split an album into groups of 2 to 10, which is what one Telegram media group accepts."""
    chunks = [list(items[i:i + 10]) for i in range(0, len(items), 10)]
    if len(chunks) > 1 and len(chunks[-1]) == 1:
        chunks[-1].insert(0, chunks[-2].pop())
    return chunks


def album_media(media, kind: str, caption: str | None = None):
    pm = ParseMode.HTML if caption else None
    if kind == "photo":
        return InputMediaPhoto(media=media, caption=caption, parse_mode=pm)
    return InputMediaVideo(media=media, caption=caption, parse_mode=pm, supports_streaming=True)


async def send_media_group(message, media: list) -> list:
    """reply_media_group that waits once when Telegram asks to slow down (groups allow about 20 messages a minute)."""
    for attempt in range(2):
        try:
            return list(await message.reply_media_group(media=media, read_timeout=90.0, write_timeout=90.0))
        except RetryAfter as e:
            wait = e.retry_after.total_seconds() if hasattr(e.retry_after, "total_seconds") else float(e.retry_after)
            if attempt or wait > 60:
                raise
            log.info("Telegram asked to wait %.0fs before the next album part", wait)
            await asyncio.sleep(wait + 1)


async def upload_album_chunk(message, chunk: list[dict], caption: str | None) -> list:
    """Download the items here and upload them, for groups Telegram could not fetch by URL."""
    def fetch(it: dict) -> bytes | None:
        for src in (it["url"], build_relay_url(it["url"], it["kind"])):
            try:
                r = HTTP_SESSION.get(src, headers={"User-Agent": "Mozilla/5.0"}, timeout=15)
                is_media = r.headers.get("Content-Type", "").startswith(("image/", "video/", "application/octet-stream"))
                if r.status_code == 200 and r.content and is_media:
                    return r.content
            except requests.RequestException as e:
                log.info("Album item download failed: %s", e)
        return None

    contents = await asyncio.gather(*[asyncio.to_thread(fetch, it) for it in chunk])
    media = []
    for it, content in zip(chunk, contents):
        if content:
            buf = io.BytesIO(content)
            buf.name = f"item_{len(media)}.{'jpg' if it['kind'] == 'photo' else 'mp4'}"
            media.append(album_media(buf, it["kind"], None if media else caption))
    if not media:
        raise RuntimeError("no album item could be downloaded")
    if len(media) > 1:
        return await send_media_group(message, media)
    single = media[0]
    kwargs = {"caption": single.caption, "parse_mode": single.parse_mode, "read_timeout": 90.0, "write_timeout": 90.0}
    if isinstance(single, InputMediaPhoto):
        return [await message.reply_photo(photo=single.media, **kwargs)]
    return [await message.reply_video(video=single.media, supports_streaming=True, **kwargs)]


async def send_album(message, items: list[dict], caption: str) -> list:
    """Send every album item, 10 per media group, caption on the first. Raises only when nothing could be sent."""
    sent, last_error = [], None
    for chunk in album_chunks(items):
        cap = None if sent else caption
        try:
            media = [album_media(build_relay_url(it["url"], it["kind"]), it["kind"], None if i else cap) for i, it in enumerate(chunk)]
            sent += await send_media_group(message, media)
        except Exception as e:
            log.warning("Album part by URL failed (%s), uploading it instead", e)
            try:
                sent += await upload_album_chunk(message, chunk, cap)
            except Exception as e2:
                log.warning("Album part upload failed: %s", e2)
                last_error = e2
    if not sent:
        raise last_error or RuntimeError("empty album")
    return sent


async def send_rich_post(message, items: list[dict], full_html: str, url: str, status_msg=None, replace_ids=(), reply_markup=None) -> int | None:
    """Show media with its full text as a Telegram rich message, reusing uploaded file_ids; then delete replace_ids.
    Returns the message id, or None when Telegram refuses, so the normal version stays."""
    result = await _send_rich(message, items, full_html, url, status_msg, reply_markup, silent=bool(replace_ids))
    if not result:
        return None
    if replace_ids:
        try:
            await message.get_bot().delete_messages(chat_id=message.chat_id, message_ids=list(replace_ids))
        except Exception as e:
            log.warning("Could not delete the short-caption version of %s: %s", url, e)
    return result["message_id"]


def rich_file(result: dict) -> tuple[str, str]:
    """(kind, file_id) of the single photo or video in a sent rich message."""
    for b in (result.get("rich_message") or {}).get("blocks") or []:
        if b.get("type") in ("photo", "video", "animation"):
            file = b["photo"][-1] if b["type"] == "photo" else b.get(b["type"]) or {}
            return b["type"], file.get("file_id") or ""
    return "", ""


def _remote_size(url: str) -> int:
    """File size according to the server; 0 when it does not say."""
    try:
        r = HTTP_SESSION.head(url, headers={"User-Agent": "Mozilla/5.0"}, timeout=3, allow_redirects=True)
        return int(r.headers.get("Content-Length") or 0) if r.status_code == 200 else 0
    except (requests.RequestException, ValueError):
        return 0


def _remote_video_meta(url: str) -> dict:
    """Real width, height and duration, read from the start of the file without downloading it."""
    try:
        res = subprocess.run(
            ["ffprobe", "-v", "error", "-select_streams", "v:0", "-show_entries", "stream=width,height,duration", "-of", "json", url],
            capture_output=True, text=True, timeout=6)
        stream = json.loads(res.stdout)["streams"][0]
        meta = {"width": stream.get("width"), "height": stream.get("height"), "duration": int(float(stream.get("duration") or 0))}
        return {k: v for k, v in meta.items() if v}
    except Exception as e:
        log.info("Could not read the video details from its link: %s", e)
        return {}


async def upload_to_storage(bot, kind: str, media_url: str, extra: dict, size: int) -> tuple[str | None, list[int]]:
    """Let the worker upload the file to the storage channel, which is faster than uploading from here.
    Returns (file_id, storage messages to delete once the file has been used)."""
    probe = asyncio.create_task(asyncio.to_thread(_remote_video_meta, media_url)) if kind == "video" else None
    try:
        slot = await bot.send_message(STORAGE_CHAT_ID, "⏳", disable_notification=True)
    except Exception as e:
        log.warning("Storage channel cannot be used: %s", e)
        return None, []
    if probe:
        extra = {**extra, **await probe}
    res = await cloud_upload_via_worker(
        media_url, STORAGE_CHAT_ID, "", kind, extra.get("duration"), extra.get("width"), extra.get("height"),
        status_msg_id=slot.message_id, filesize=size or None,
    ) or {}
    return res.get("file_id") or None, list({slot.message_id, res.get("message_id") or slot.message_id})


async def clear_storage(bot, message_ids: list[int]):
    try:
        await bot.delete_messages(chat_id=STORAGE_CHAT_ID, message_ids=message_ids)
    except Exception as e:
        log.warning("Could not clear the storage channel: %s", e)


async def send_folded(message, kind: str, media_url: str, relay_url: str | None, extra: dict, full_html: str, url: str,
                      status_msg) -> tuple[int, str, str] | None:
    """Turn status_msg into the folded post. Telegram fetches the file itself; when it cannot, the worker uploads it
    through the storage channel, and without one it is uploaded from here.
    Returns (message id, kind, file_id), or None when both fail and the normal version has to do."""
    result, size = None, 0
    if kind == "video":
        extra = {**extra, "supports_streaming": True}
        size = await asyncio.to_thread(_remote_size, media_url)
        if size > MAX_RELAY_BYTES:
            relay_url = None  # Telegram would refuse it after several seconds
    if relay_url:
        result = await _send_rich(message, [{"kind": kind, "file_id": relay_url, "extra": extra}], full_html, url, status_msg)
    if not result and STORAGE_CHAT_ID and WORKER_BASE_URL and size <= 50 * 1024 * 1024:
        file_id, used = await upload_to_storage(message.get_bot(), kind, media_url, extra, size)
        if file_id:
            result = await _send_rich(message, [{"kind": kind, "file_id": file_id}], full_html, url, status_msg)
        if used:
            spawn(clear_storage(message.get_bot(), used))
    if not result:
        loaded = await asyncio.to_thread(_load_album_item, {"url": media_url, "kind": kind})
        if not loaded or not loaded["content"]:
            return None
        uploads = {"file0": InputFile(loaded["content"], filename=_original_name(url, 1, kind, loaded["content"]))}
        extra = {**extra, **loaded["extra"]}
        if loaded.get("thumb"):
            uploads["thumb0"] = InputFile(loaded["thumb"], filename="thumb0.jpg")
            extra["thumbnail"] = "attach://thumb0"
        result = await _send_rich(
            message, [{"kind": kind, "file_id": "attach://file0", "extra": extra}], full_html, url, status_msg, uploads=uploads)
    if not result:
        return None
    sent_kind, file_id = rich_file(result)
    return result["message_id"], sent_kind or kind, file_id


def _load_album_item(item: dict) -> dict | None:
    """Download one album item, with the size and poster that Telegram does not read from an uploaded video itself."""
    content = _fetch_original(item["url"])
    if content is None:
        content = _fetch_original(build_relay_url(item["url"], item["kind"]))
    if content is None:
        return None
    loaded = {"kind": item["kind"], "content": content, "extra": {}}
    if item["kind"] == "video" and content:
        folder = get_fast_temp_dir()
        os.makedirs(folder, exist_ok=True)
        path = os.path.join(folder, f"album_{secrets.token_hex(6)}.mp4")
        try:
            with open(path, "wb") as f:
                f.write(content)
            w, h, dur, thumb = extract_video_meta_and_thumb_file(path)
        finally:
            if os.path.exists(path):
                os.remove(path)
        loaded["extra"] = {k: v for k, v in (("width", w), ("height", h), ("duration", dur)) if v}
        loaded["extra"]["supports_streaming"] = True
        loaded["thumb"] = thumb
    return loaded


async def send_album_carousel(message, items: list[dict], album_html: str, url: str, status_msg=None) -> list[dict] | None:
    """Upload an album straight into one carousel, so no loose photos show up first.
    Returns the sent items with their file_ids (fewer than items when some could not be loaded),
    or None when it has to go the old way: too big for one upload, or refused by Telegram."""
    gate = asyncio.Semaphore(6)

    async def load(item: dict) -> dict | None:
        async with gate:
            return await asyncio.to_thread(_load_album_item, item)

    loaded = await asyncio.gather(*(load(it) for it in items))
    good = [(it, x) for it, x in zip(items, loaded) if x]
    if len(good) < 2 or any(not x["content"] for _, x in good) or sum(len(x["content"]) for _, x in good) > MAX_UPLOAD_BYTES:
        return None
    media, uploads = [], {}
    for i, (_, x) in enumerate(good):
        extra = dict(x["extra"])
        uploads[f"file{i}"] = InputFile(x["content"], filename=_original_name(url, i + 1, x["kind"], x["content"]))
        if x.get("thumb"):
            uploads[f"thumb{i}"] = InputFile(x["thumb"], filename=f"thumb{i}.jpg")
            extra["thumbnail"] = f"attach://thumb{i}"
        media.append({"kind": x["kind"], "file_id": f"attach://file{i}", "extra": extra})
    markup = album_closed_markup(album_token(url)) if len(good) == len(items) else None
    result = await _send_rich(message, media, album_html, url, status_msg, markup, uploads)
    if not result:
        return None
    blocks = next((b["blocks"] for b in result["rich_message"]["blocks"] if b["type"] == "slideshow"), [])
    sent = []
    for (item, _), b in zip(good, blocks):
        file = b["photo"][-1] if b["type"] == "photo" else b.get(b["type"]) or {}
        sent.append({"url": item["url"], "kind": item["kind"], "file_id": file.get("file_id")})
    return sent


async def _send_rich(message, items: list[dict], full_html: str, url: str, status_msg=None, reply_markup=None, uploads=None, silent=False) -> dict | None:
    """Several items become a carousel. Edits status_msg when given, otherwise replies."""
    tags, media = [], []
    for i, it in enumerate(items[:ALBUM_LIMIT]):
        tags.append(f'<img src="tg://photo?id=m{i}"/>' if it["kind"] == "photo" else f'<video src="tg://video?id=m{i}"></video>')
        media.append({"id": f"m{i}", "media": {"type": it["kind"], "media": it["file_id"], **it.get("extra", {})}})
    block = tags[0] if len(tags) == 1 else f"<tg-slideshow>{''.join(tags)}</tg-slideshow>"
    api_kwargs = {"chat_id": message.chat_id, "rich_message": {"html": block + full_html, "media": media}, **(uploads or {})}
    if reply_markup:
        api_kwargs["reply_markup"] = reply_markup.to_dict()
    if status_msg:
        method = "editMessageText"
        api_kwargs["message_id"] = status_msg.message_id
    else:
        method = "sendRichMessage"
        api_kwargs["reply_parameters"] = {"message_id": message.message_id, "allow_sending_without_reply": True}
        if silent:
            api_kwargs["disable_notification"] = True
        if message.is_topic_message and message.message_thread_id:
            api_kwargs["message_thread_id"] = message.message_thread_id
    bot = message.get_bot()
    try:
        # python-telegram-bot has no wrapper for rich messages yet
        result = await bot.do_api_request(
            method, api_kwargs=api_kwargs, read_timeout=120.0 if uploads else 60.0, write_timeout=120.0)
    except Exception as e:
        log.warning("Rich message failed for %s, using the normal version: %s", url, e)
        return None
    log.info("Sent rich message for %s", url)
    return result


async def resend_cached(cached: dict, message, url: str, status_msg=None) -> bool:
    """Send from cache. Returns False when Telegram rejects the cached file, so the caller fetches it again."""
    try:
        caption = cached.get("caption")
        m_sc = IG_SHORTCODE_RE.search(url)
        hd = (m_sc.group(1), cached["hd_side"]) if m_sc and cached.get("hd_side") else None

        if cached["kind"] == "text":
            no_prev = get_no_preview_kwargs()
            if status_msg:
                await status_msg.edit_text(
                    text=caption,
                    parse_mode=ParseMode.HTML if caption else None,
                    **no_prev,
                )
            else:
                await message.reply_text(
                    text=caption,
                    parse_mode=ParseMode.HTML if caption else None,
                    **no_prev,
                )
            log.info("Successfully resent cached text for %s", url)
            return True

        full_html = fold_saved_caption(cached)
        if full_html:
            items = cached["items"] if cached["kind"] == "album" else [cached]
            markup = None
            if cached["kind"] == "album" and recall_album(album_token(url)):
                markup = album_closed_markup(album_token(url))
            rich_id = await send_rich_post(message, items, full_html, url, status_msg=status_msg, reply_markup=markup)
            if rich_id:
                if hd:
                    spawn(attach_hd_button(message.get_bot(), message.chat_id, rich_id, *hd))
                return True

        if cached["kind"] == "album":
            for n, chunk in enumerate(album_chunks(cached["items"])):
                await send_media_group(message, [
                    album_media(it["file_id"], it["kind"], caption if n == idx == 0 else None) for idx, it in enumerate(chunk)
                ])
            if status_msg:
                try:
                    await status_msg.delete()
                except Exception:
                    pass
            log.info("Successfully resent cached album for %s", url)
            return True

        was_edited = False
        if status_msg:
            try:
                if cached["kind"] == "photo":
                    await status_msg.edit_media(
                        media=InputMediaPhoto(media=cached["file_id"], caption=caption, parse_mode=ParseMode.HTML if caption else None)
                    )
                    was_edited = True
                elif cached["kind"] == "video":
                    await status_msg.edit_media(
                        media=InputMediaVideo(media=cached["file_id"], caption=caption, parse_mode=ParseMode.HTML if caption else None, supports_streaming=True),
                        reply_markup=hd_markup(*hd) if hd else None,
                    )
                    was_edited = True
                elif cached["kind"] == "audio":
                    await status_msg.edit_media(
                        media=InputMediaAudio(media=cached["file_id"], caption=caption, parse_mode=ParseMode.HTML if caption else None)
                    )
                    was_edited = True
                elif cached["kind"] == "animation":
                    await status_msg.edit_media(
                        media=InputMediaAnimation(media=cached["file_id"], caption=caption, parse_mode=ParseMode.HTML if caption else None)
                    )
                    was_edited = True
            except Exception as e_cached:
                log.info("Cached edit_media failed, falling back to direct send: %s", e_cached)

        if not was_edited:
            if cached["kind"] == "animation":
                await message.reply_animation(
                    animation=cached["file_id"],
                    caption=caption,
                    parse_mode=ParseMode.HTML if caption else None,
                )
            elif cached["kind"] == "video":
                await message.reply_video(
                    video=cached["file_id"],
                    caption=caption,
                    parse_mode=ParseMode.HTML if caption else None,
                    supports_streaming=True,
                    reply_markup=hd_markup(*hd) if hd else None,
                )
            elif cached["kind"] == "audio":
                await message.reply_audio(
                    audio=cached["file_id"],
                    caption=caption,
                    parse_mode=ParseMode.HTML if caption else None,
                )
            else:
                await message.reply_photo(
                    photo=cached["file_id"],
                    caption=caption,
                    parse_mode=ParseMode.HTML if caption else None,
                )
            if status_msg:
                try:
                    await status_msg.delete()
                except Exception:
                    pass

        log.info("Successfully resent cached media for %s", url)
        return True
    except BadRequest as e:
        log.info("Cached file rejected for %s (%s), fetching it again", url, e)
        cache_delete(url)
        return False
    except Exception as e:
        # Timeout / network trouble: Telegram may still deliver it, so do not send a second copy.
        log.warning("Resend from cache failed for %s: %s", url, e)
        return True


# ---------------------------------------------------------------------------
# Stickers
# ---------------------------------------------------------------------------

STICKER_SECONDS = 2.9  # Telegram allows video stickers up to 3 seconds
STICKER_VIDEO_BYTES = 256 * 1024
STICKER_PHOTO_BYTES = 512 * 1024
BOT_DOWNLOAD_BYTES = 20 * 1024 * 1024  # bots cannot download bigger files from Telegram
STICKER_GATE = asyncio.Semaphore(2)
STICKER_SCALE = "scale=512:512:force_original_aspect_ratio=decrease:force_divisible_by=2:flags=lanczos"


class StickerSource(NamedTuple):
    file_id: str
    moving: bool
    size: int
    seconds: float


def sticker_sources(message) -> list[StickerSource]:
    """The photos and videos in a message, in order; a carousel has several."""
    if message.photo:
        return [StickerSource(message.photo[-1].file_id, False, message.photo[-1].file_size or 0, 0)]
    doc = message.document
    is_picture = bool(doc) and (doc.mime_type or "").startswith("image/") and doc.mime_type != "image/gif"
    if is_picture:
        return [StickerSource(doc.file_id, False, doc.file_size or 0, 0)]
    clip = message.animation or message.video or message.video_note or (doc if doc and re.match(r"video/|image/gif", doc.mime_type or "") else None)
    if clip:
        seconds = getattr(clip, "duration", 0) or 0
        return [StickerSource(clip.file_id, True, clip.file_size or 0, getattr(seconds, "total_seconds", lambda: seconds)())]

    found: list[StickerSource] = []

    def walk(blocks):
        for b in blocks or []:
            kind = b.get("type")
            if kind == "photo" and b.get("photo"):
                best = b["photo"][-1]
                found.append(StickerSource(best["file_id"], False, best.get("file_size") or 0, 0))
            elif kind in ("video", "animation") and b.get(kind):
                v = b[kind]
                found.append(StickerSource(v["file_id"], True, v.get("file_size") or 0, v.get("duration") or 0))
            elif isinstance(b.get("blocks"), list):
                walk(b["blocks"])

    walk(((message.api_kwargs or {}).get("rich_message") or {}).get("blocks"))
    return found


def make_sticker(path: str, moving: bool, start: float = 0) -> bytes | None:
    """A 512 px WEBP, or for videos a WEBM of at most 3 seconds without sound that fits Telegram's size limit."""
    if moving:
        out, limit = path + ".webm", STICKER_VIDEO_BYTES
        tries = [["-ss", str(start), "-i", path, "-t", str(STICKER_SECONDS), "-an", "-sn",
                  "-vf", f"fps='min({fps},source_fps)',{STICKER_SCALE},setsar=1,format=yuv420p",  # fewer frames first: twice as fast
                  "-c:v", "libvpx-vp9", "-b:v", rate, "-deadline", "realtime", "-cpu-used", "8",
                  "-row-mt", "1", "-tile-columns", "1", "-threads", "6"]
                 for rate, fps in (("560k", "30"), ("330k", "24"), ("170k", "15"))]
    else:
        out, limit = path + ".webp", STICKER_PHOTO_BYTES
        tries = [["-i", path, "-frames:v", "1", "-vf", STICKER_SCALE, "-c:v", "libwebp", "-quality", q] for q in ("90", "60")]
    for args in tries:
        done = subprocess.run(
            ["ffmpeg", "-y", "-nostdin", "-v", "error", *args, "-map_metadata", "-1", out], capture_output=True, timeout=60)
        if done.returncode != 0:
            log.warning("Sticker conversion failed: %s", done.stderr.decode(errors="replace")[-300:])
            return None
        with open(out, "rb") as f:
            data = f.read()
        if 0 < len(data) <= limit:
            return data
    return None


async def sticker_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """/stiker as a reply to, or caption of, a photo or video. For a carousel: /stiker 3. For a video: /stiker 5 starts at second 5."""
    message = update.effective_message
    if not message or not is_chat_allowed(message.chat_id, message.chat.type):
        return
    first = (message.text or message.caption or "").split()[0]
    if "@" in first and first.split("@", 1)[1].lower() != (context.bot.username or "").lower():
        return  # meant for another bot
    target = message.reply_to_message
    sources = sticker_sources(message) or (sticker_sources(target) if target else [])
    if not sources:
        await message.reply_text(
            "Itu udah stiker jir" if target and target.sticker else
            "Balas foto atau videonya pakai /stiker ya.\n\n• Foto ke-3 di album: /stiker 3\n• Video mulai detik ke-5: /stiker 5")
        return
    words = (message.text or message.caption or "").split()[1:3]
    if not all(re.fullmatch(r"[0-9]{1,5}", w) for w in words):
        await message.reply_text("Pakai angka aja ya, contoh: /stiker 3")
        return
    numbers = [int(w) for w in words]
    index = numbers.pop(0) if len(sources) > 1 and numbers else 1
    start = numbers[0] if numbers else 0
    if index > len(sources):
        await message.reply_text(f"Mentok cuma {len(sources)} jir")
        return
    if index == 0:
        await message.reply_text("Mulainya dari 1 jir")
        return
    source = sources[index - 1]
    if source.size > BOT_DOWNLOAD_BYTES:
        await message.reply_text("Filenya kegedean, maksimal 20 MB ya.")
        return
    if source.moving and start and start >= source.seconds > 0:
        await message.reply_text(f"Videonya cuma {source.seconds:.0f} detik jir")
        return
    async def show_busy():
        try:
            await message.reply_chat_action(ChatAction.CHOOSE_STICKER)
        except Exception as e:
            log.debug("Chat action for sticker failed: %s", e)

    spawn(show_busy())
    try:
        async with STICKER_GATE:
            with tempfile.TemporaryDirectory(prefix="sticker_") as folder:
                path = os.path.join(folder, "in")
                await (await context.bot.get_file(source.file_id)).download_to_drive(path, read_timeout=60)
                data = await asyncio.to_thread(make_sticker, path, source.moving, start if source.moving else 0)
        if not data:
            await message.reply_text("⚠️ Yang ini nggak bisa dijadiin stiker.")
            return
        await message.reply_sticker(InputFile(data, filename="stiker.webm" if source.moving else "stiker.webp"), read_timeout=30, write_timeout=60)
    except Exception as e:
        log.warning("Sticker failed: %s", e)
        await message.reply_text("⚠️ Gagal bikin stikernya, coba lagi sebentar ya.")


# ---------------------------------------------------------------------------
# Earthquakes (BMKG open data)
# ---------------------------------------------------------------------------

BMKG_LATEST = "https://www.bmkg.go.id/publik/gempa"  # the latest M5+ quake, with tsunami status
BMKG_FELT = "https://www.bmkg.go.id/publik/gempa/dirasakan"  # quakes people felt, small ones too
QUAKE_CHECK_SECONDS = 60
QUAKE_MAX_AGE = 3600  # older quakes are never announced, e.g. after the bot was off
# (below this magnitude, distance in km that still counts as near)
QUAKE_RADIUS = ((4, 50), (5, 100), (6, 250), (7, 500), (99, 1000))
QUAKE_MAX_AREAS = 20  # per chat
# The whole island as one area, stored without coordinates: Java, Madura and the sea south of it.
JAVA = "Jawa"
JAVA_BOX = (-11.0, -5.8, 105.0, 114.5)  # lat from, lat to, lon from, lon to
# Towns whose name also exists elsewhere (Banjar, Batang, Batu) are left out
JAVA_TOWNS = re.compile(
    r"\b(?:Pandeglang|Lebak|Serang|Cilegon|Tangerang|Jakarta|Kepulauan Seribu|Bogor|Depok|Bekasi|Karawang|Purwakarta|Subang|Sukabumi|"
    r"Pelabuhan ?Ratu|Cianjur|Bandung|Lembang|Cimahi|Sumedang|Garut|Tasikmalaya|Ciamis|Pangandaran|Kuningan|Cirebon|Majalengka|Indramayu|"
    r"Cilacap|Banyumas|Purwokerto|Purbalingga|Banjarnegara|Kebumen|Purworejo|Wonosobo|Magelang|Boyolali|Klaten|Sukoharjo|Wonogiri|"
    r"Karanganyar|Sragen|Grobogan|Blora|Rembang|Pati|Kudus|Jepara|Demak|Semarang|Salatiga|Temanggung|Kendal|Pekalongan|Pemalang|Tegal|"
    r"Brebes|Surakarta|Solo|Yogyakarta|Jogja|Sleman|Bantul|Kulon ?Progo|Gunung ?Kidul|Pacitan|Ponorogo|Trenggalek|Tulungagung|Blitar|"
    r"Kediri|Malang|Lumajang|Jember|Banyuwangi|Bondowoso|Situbondo|Probolinggo|Pasuruan|Sidoarjo|Surabaya|Mojokerto|Jombang|Nganjuk|"
    r"Madiun|Magetan|Ngawi|Bojonegoro|Tuban|Lamongan|Gresik|Bangkalan|Sampang|Pamekasan|Sumenep)\b", re.I)


class Quake(NamedTuple):
    time: float
    lat: float
    lon: float
    magnitude: float
    depth: str
    clock: str
    region: str
    tsunami: str
    felt: str
    shakemap: str


def parse_quake(raw: dict) -> Quake | None:
    try:
        lat, lon = (float(x) for x in raw["Coordinates"].split(","))
        return Quake(
            datetime.fromisoformat(raw["DateTime"]).timestamp(), lat, lon, float(raw["Magnitude"]), raw.get("Kedalaman") or "?",
            f"{raw.get('Tanggal', '')}, {raw.get('Jam', '')}", raw.get("Wilayah") or "?", raw.get("Potensi") or "",
            raw.get("Dirasakan") or "", raw.get("Shakemap") or "")
    except (KeyError, TypeError, ValueError, AttributeError) as e:
        log.warning("Unreadable BMKG quake %s: %s", str(raw)[:200], e)
        return None


def distance_km(lat1: float, lon1: float, lat2: float, lon2: float) -> float:
    a, b = math.radians(lat1), math.radians(lat2)
    h = math.sin((b - a) / 2) ** 2 + math.cos(a) * math.cos(b) * math.sin(math.radians(lon2 - lon1) / 2) ** 2
    return 12742 * math.asin(math.sqrt(h))


def same_quake(a_time, a_lat, a_lon, b_time, b_lat, b_lon) -> bool:
    """BMKG corrects time and position a little after the first report."""
    return abs(a_time - b_time) <= 90 and distance_km(a_lat, a_lon, b_lat, b_lon) <= 100


def fetch_quakes() -> list[Quake]:
    """Latest quakes, newest first. A quake that is in both feeds comes back once, with the details of both."""
    quakes: list[Quake] = []
    errors = []
    for url in (BMKG_LATEST, BMKG_FELT):
        try:
            resp = HTTP_SESSION.get(url, timeout=10)
            resp.raise_for_status()
            rows = resp.json()["Infogempa"]["gempa"]
        except (requests.RequestException, ValueError, KeyError, TypeError) as e:
            errors.append(e)  # one feed is enough to go on
            continue
        for q in filter(None, map(parse_quake, rows if isinstance(rows, list) else [rows])):
            for i, known in enumerate(quakes):
                if same_quake(*known[:3], *q[:3]):
                    quakes[i] = known._replace(**{f: getattr(known, f) or getattr(q, f) for f in ("tsunami", "felt", "shakemap")})
                    break
            else:
                quakes.append(q)
    if len(errors) == 2:
        raise errors[0]
    return sorted(quakes, key=lambda q: -q.time)


def tsunami_warning(q: Quake) -> bool:
    text = q.tsunami.lower()
    return "tsunami" in text and "tidak berpotensi" not in text and "berakhir" not in text


def felt_in(q: Quake, place: str) -> bool:
    return bool(re.search(rf"\b{re.escape(place)}\b", q.felt, re.I))


def quake_is_near(q: Quake, place: str, lat: float | None, lon: float | None) -> bool:
    if lat is None or lon is None:
        south, north, west, east = JAVA_BOX
        away = distance_km(q.lat, q.lon, min(max(q.lat, south), north), min(max(q.lon, west), east))
        return away < 1 or bool(JAVA_TOWNS.search(q.felt)) or (tsunami_warning(q) and away <= 1000)
    radius = next(km for below, km in QUAKE_RADIUS if q.magnitude < below)
    return tsunami_warning(q) or felt_in(q, place) or distance_km(q.lat, q.lon, lat, lon) <= radius


def quake_areas(chat_id: int) -> list[tuple[str, float | None, float | None]]:
    return DB.execute("SELECT place, lat, lon FROM quake_areas WHERE chat_id = ? ORDER BY place", (chat_id,)).fetchall()


def format_quake(q: Quake, areas=()) -> str:
    e = html.escape
    place = min((a for a in areas if a[1] is not None), key=lambda a: distance_km(q.lat, q.lon, a[1], a[2]), default=None)
    lines = [f"🌏 <b>Gempa M{q.magnitude:.1f}</b>", e(q.region), "", f"🕒 {e(q.clock)}", f"📏 Kedalaman {e(q.depth)}"]
    if tsunami_warning(q):
        lines.insert(0, f"🚨 <b>{e(q.tsunami.upper())}</b>\nIkuti arahan BMKG dan petugas setempat.\n")
    elif q.tsunami:
        lines.append(f"🌊 {e(q.tsunami)}")
    if place:
        lines.append(f"📍 Sekitar {distance_km(q.lat, q.lon, place[1], place[2]):.0f} km dari {e(place[0])}")
    if q.felt:
        felt = q.felt if len(q.felt) <= 600 else q.felt[:600].rsplit(",", 1)[0] + ", dan lainnya"
        lines.append(f"\n<b>Dirasakan (skala MMI)</b>\n{e(felt.strip(' ,'))}")
    lines.append(f'\n<a href="https://www.google.com/maps?q={q.lat},{q.lon}">Lihat di peta</a> · Sumber: BMKG')
    return "\n".join(lines)


def quake_preview(q: Quake) -> dict:
    """Show BMKG's shake map above the text when there is one."""
    if NO_LINK_PREVIEW is None or not re.fullmatch(r"[\w.-]+\.jpg", q.shakemap):
        return get_no_preview_kwargs()
    return {"link_preview_options": LinkPreviewOptions(
        url=f"https://static.bmkg.go.id/{q.shakemap}", prefer_large_media=True, show_above_text=True)}


def find_place(name: str) -> tuple[str, str, float, float] | None:
    """(short name, full name, lat, lon) of an Indonesian town. Only the typed name is sent to the lookup."""
    resp = HTTP_SESSION.get(
        "https://geocoding-api.open-meteo.com/v1/search",
        params={"name": name, "count": 10, "language": "id", "countryCode": "ID"}, timeout=10)
    resp.raise_for_status()
    found = [r for r in resp.json().get("results") or [] if r.get("country_code") == "ID"]
    if not found:
        return None
    best = max(found, key=lambda r: r.get("population") or 0)
    short = re.sub(r"^(?:Kabupaten|Kota|DI) ", "", best["name"])
    region = best.get("admin1") or ""
    return short, f"{short}, {region}" if region and region != short else short, best["latitude"], best["longitude"]


async def announce_quakes(bot, quakes: list[Quake]):
    """Tell every chat once about new quakes near any of its areas; add the felt reports to that message when they come in."""
    now = time.time()
    fresh = [q for q in quakes if now - q.time <= QUAKE_MAX_AGE]
    for (chat_id,) in DB.execute("SELECT DISTINCT chat_id FROM quake_areas").fetchall() if fresh else ():
        if chat_id < 0 and not is_chat_allowed(chat_id, ChatType.SUPERGROUP):
            continue
        areas = quake_areas(chat_id)
        told = DB.execute(
            "SELECT quake_time, lat, lon, message_id, text FROM quake_alerts WHERE chat_id = ? AND quake_time > ?",
            (chat_id, now - 2 * QUAKE_MAX_AGE)).fetchall()
        for q in reversed(fresh):
            text = format_quake(q, areas)
            known = next((t for t in told if same_quake(*t[:3], *q[:3])), None)
            try:
                if known:
                    # Once a newer quake takes its place, BMKG only lists this one without the tsunami status: keep what was said.
                    if known[4] == text or not known[3] or not q.tsunami and re.search("[🚨🌊]", known[4]):
                        continue
                    # An upgrade to a tsunami warning must ring, so it is a new message instead of an edit.
                    if tsunami_warning(q) and "🚨" not in known[4]:
                        sent = await bot.send_message(chat_id, text, parse_mode=ParseMode.HTML, **quake_preview(q))
                        message_id = sent.message_id
                    else:
                        message_id = known[3]
                        await bot.edit_message_text(text, chat_id=chat_id, message_id=message_id, parse_mode=ParseMode.HTML, **quake_preview(q))
                    DB.execute(
                        "UPDATE quake_alerts SET message_id = ?, text = ? WHERE chat_id = ? AND quake_time = ? AND lat = ? AND lon = ?",
                        (message_id, text, chat_id, *known[:3]))
                elif any(quake_is_near(q, *a) for a in areas):
                    sent = await bot.send_message(chat_id, text, parse_mode=ParseMode.HTML, **quake_preview(q))
                    DB.execute("INSERT OR REPLACE INTO quake_alerts VALUES (?, ?, ?, ?, ?, ?)", (chat_id, *q[:3], sent.message_id, text))
                    log.info("Quake M%.1f announced in %s", q.magnitude, chat_id)
                DB.commit()
            except Forbidden:
                log.info("Quake alerts off for %s: the bot can no longer write there", chat_id)
                DB.execute("DELETE FROM quake_areas WHERE chat_id = ?", (chat_id,))
                DB.commit()
                break
            except Exception as e:
                log.warning("Quake alert for %s failed: %s", chat_id, e)


async def quake_watcher_task(bot):
    failing = False
    while True:
        try:
            if DB.execute("SELECT 1 FROM quake_areas LIMIT 1").fetchone():
                await announce_quakes(bot, await asyncio.to_thread(fetch_quakes))
                if failing:
                    log.info("BMKG is reachable again")
                failing = False
        except Exception as e:
            if not failing:
                log.warning("Could not check BMKG for quakes, trying again every minute: %s", e)
            failing = True
        await asyncio.sleep(QUAKE_CHECK_SECONDS)


async def remember_adder(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Note who put the bot in a group: that person may change its settings there."""
    change = update.my_chat_member
    if change.chat.type not in (ChatType.GROUP, ChatType.SUPERGROUP):
        return
    was_in, is_in = (m.status not in ("left", "kicked") for m in (change.old_chat_member, change.new_chat_member))
    if is_in and not was_in:
        DB.execute("INSERT OR REPLACE INTO chat_adders VALUES (?, ?)", (change.chat.id, change.from_user.id))
    elif was_in and not is_in:
        DB.execute("DELETE FROM chat_adders WHERE chat_id = ?", (change.chat.id,))
    DB.commit()


async def can_change_chat_settings(message, user) -> bool:
    """The owner, an admin of this group (also when posting anonymously as the group), or whoever added the bot to it."""
    if message.chat.type == ChatType.PRIVATE:
        return True
    if is_owner(user) or (message.sender_chat and message.sender_chat.id == message.chat_id):
        return True
    try:
        if (await message.chat.get_member(user.id)).status in ("administrator", "creator"):
            return True
        return bool(DB.execute("SELECT 1 FROM chat_adders WHERE chat_id = ? AND user_id = ?", (message.chat_id, user.id)).fetchone())
    except Exception as e:
        log.info("Could not check admin rights: %s", e)
        return False


async def quake_command(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """/gempa: the latest quakes, only those near this chat's areas if it has any.
    /gempa Jawa, or /gempa Malang, Bali: add areas. /gempa hapus Malang: remove one. /gempa mati: remove all."""
    message, user = update.effective_message, update.effective_user
    if not message or not user or not is_chat_allowed(message.chat_id, message.chat.type):
        return
    chat_id, e = message.chat_id, html.escape
    arg = " ".join(context.args or []).strip()[:300]
    areas = quake_areas(chat_id)

    if arg:
        if not await can_change_chat_settings(message, user):
            await message.reply_text(
                "Yang bisa atur daerahnya cuma admin grup atau yang nambahin bot. Kalau mau lihat gempa terbaru, ketik /gempa aja.")
            return
        if arg.lower() in ("mati", "off", "stop"):
            DB.execute("DELETE FROM quake_areas WHERE chat_id = ?", (chat_id,))
            DB.commit()
            await message.reply_text("🔕 Info gempa otomatis dimatikan." if areas else "Info gempa otomatis memang belum nyala.")
            return

        notes = []
        verb, _, rest = arg.partition(" ")
        removing = verb.lower() == "hapus"
        names = list(dict.fromkeys(n.strip() for n in (rest if removing else arg).split(",") if n.strip()))[:QUAKE_MAX_AREAS]
        if not names:
            await message.reply_text("Tulis nama daerahnya ya, contoh: /gempa hapus Malang")
            return
        for name in names:
            whole_java = re.fullmatch(r"(?:se-?|pulau )?jawa", name, re.I)
            if removing:
                gone = DB.execute("DELETE FROM quake_areas WHERE chat_id = ? AND place = ?", (chat_id, JAVA if whole_java else name)).rowcount
                if not gone:
                    notes.append(f"{e(name)} memang nggak ada di daftar.")
                continue
            if whole_java:
                full, area = JAVA, (JAVA, None, None)
            elif re.match(r"jawa\b", name, re.I):
                notes.append(f"{e(name)}: per provinsi belum bisa, pakai <code>Jawa</code> atau nama kotanya.")
                continue
            else:
                try:
                    found = await asyncio.to_thread(find_place, name)
                except Exception as err:
                    log.warning("Town lookup failed: %s", err)
                    notes.append(f"{e(name)}: pencariannya lagi bermasalah, coba lagi sebentar ya.")
                    continue
                if not found:
                    notes.append(f"{e(name)} nggak ketemu, coba nama kota atau kabupaten.")
                    continue
                full, area = found[1], (found[0], found[2], found[3])
            have = {a[0].lower() for a in quake_areas(chat_id)}
            if area[0].lower() not in have and len(have) >= QUAKE_MAX_AREAS:
                notes.append(f"Mentok {QUAKE_MAX_AREAS} daerah, hapus dulu salah satu.")
                break
            DB.execute("INSERT OR REPLACE INTO quake_areas VALUES (?, ?, ?, ?)", (chat_id, *area))
            if full != area[0]:
                notes.append(f"{e(area[0])} = {e(full)}")  # shows which town was meant
        DB.commit()

        areas = quake_areas(chat_id)
        if areas:
            text = ("✅ Info gempa nyala untuk: <b>" + e(", ".join(a[0] for a in areas)) + "</b>"
                    + ("\n\n" + "\n".join(notes) if notes else "")
                    + "\n\nInfonya muncul setelah BMKG merilis datanya, jadi ini <b>bukan peringatan dini</b>."
                    + "\n\nTambah: <code>/gempa Malang, Surabaya</code>\nHapus: <code>/gempa hapus Malang</code>\nMatikan semua: /gempa mati")
        else:
            text = "\n".join([*notes, "🔕 Belum ada daerah yang dipantau."])
        await message.reply_text(text, parse_mode=ParseMode.HTML)
        return

    try:
        quakes = await asyncio.to_thread(fetch_quakes)
    except Exception as err:
        log.warning("BMKG lookup failed: %s", err)
        quakes = []
    if not quakes:
        await message.reply_text("⚠️ Data BMKG lagi nggak bisa dibuka, coba lagi sebentar ya.")
        return
    if areas:
        quakes = [q for q in quakes if any(quake_is_near(q, *a) for a in areas)]
        hint = f"🔔 Dipantau: {e(', '.join(a[0] for a in areas))}"
    else:
        hint = "🔔 Mau dikabari otomatis? Ketik /gempa nama kota, atau /gempa Jawa"
    if not quakes:
        await message.reply_text(f"Belum ada gempa di daerah ini di daftar terbaru BMKG.\n\n{hint}", parse_mode=ParseMode.HTML)
        return
    others = "\n".join(f"• M{q.magnitude:.1f} {e(q.region)} ({e(q.clock)})" for q in quakes[1:4])
    parts = [format_quake(quakes[0], areas), f"<b>Sebelumnya</b>\n{others}" if others else "", hint]
    await message.reply_text("\n\n".join(filter(None, parts)), parse_mode=ParseMode.HTML, **quake_preview(quakes[0]))


async def periodic_maintenance_task():
    """Daily background maintenance: purge cache older than 60 days and clean orphan temp files."""
    while True:
        try:
            deleted_cache = await asyncio.to_thread(purge_old_cache, CACHE_RETENTION_DAYS)
            cleaned_files = await asyncio.to_thread(clean_orphan_temp_files)
            log.info("Daily maintenance completed (purged %d cache rows, cleaned %d temp files)", deleted_cache, cleaned_files)
            await asyncio.sleep(24 * 3600)  # Wait 24 hours between runs
        except asyncio.CancelledError:
            break
        except Exception as e:
            log.warning("Periodic maintenance background task error: %s", e)
            await asyncio.sleep(3600)


async def wifi_keepalive_heartbeat() -> None:
    """Background task sending lightweight UDP discard packets to the router and public DNS
    every 2.0s to prevent AIC8800 USB Wi-Fi dongle from entering power-save sleep (ps_on)
    and stalling polling.
    """
    log.info("Starting Wi-Fi keepalive heartbeat task...")
    sock = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
    sock.setblocking(False)
    targets = [("192.168.1.1", 9), ("1.1.1.1", 9)]
    while True:
        try:
            for target in targets:
                sock.sendto(b"\x00", target)
        except Exception:
            pass
        await asyncio.sleep(2.0)


async def bot_pool_keepalive_task(bot) -> None:
    """Keep the Bot API httpx connection pool warm so replies/uploads do not stall on dropped NAT sockets."""
    log.info("Starting Telegram bot pool keepalive task...")
    while True:
        try:
            await asyncio.sleep(150.0)
            await bot.get_me(connect_timeout=5.0, read_timeout=8.0)
        except asyncio.CancelledError:
            break
        except Exception as e:
            log.debug("Telegram bot pool keepalive ping notice: %s", e)


async def post_init(application: Application):
    """Set bot commands list on Telegram."""
    commands = [
        BotCommand("start", "Mulai & Tampilkan Menu Utama"),
        # Hidden from the rest of the group, so jumping to a photo does not fill the chat
        BotCommand("foto", "Lompat ke foto nomor sekian, contoh: /foto 2", api_kwargs={"is_ephemeral": True}),
        BotCommand("stiker", "Balas foto atau video untuk dijadikan stiker"),
        BotCommand("gempa", "Info gempa terbaru dari BMKG"),
        BotCommand("aimodels", "Lihat Model AI Terbaru (Gemini, Claude, ChatGPT)"),
        BotCommand("checkai", "Cek Update Model AI Sekarang"),
        BotCommand("cookies", "Status Cookies"),
        BotCommand("clearcookies", "Hapus Cookies Milik Anda"),
        BotCommand("ping", "Cek Status Bot"),
    ]
    try:
        await application.bot.set_my_commands(commands)
        log.info("Registered Telegram bot commands successfully.")
    except Exception as e:
        log.warning("Failed to set bot commands: %s", e)

    spawn(upgrade_cache_keys())
    spawn(quake_watcher_task(application.bot))

    # Launch background tasks with strong references to prevent Python 3.11 GC reaping
    global BACKGROUND_TASKS
    task_maint = asyncio.create_task(periodic_maintenance_task(), name="periodic_maintenance")
    BACKGROUND_TASKS.add(task_maint)
    task_maint.add_done_callback(BACKGROUND_TASKS.discard)

    task_wifi = asyncio.create_task(wifi_keepalive_heartbeat(), name="wifi_keepalive")
    BACKGROUND_TASKS.add(task_wifi)
    task_wifi.add_done_callback(BACKGROUND_TASKS.discard)

    task_pool = asyncio.create_task(bot_pool_keepalive_task(application.bot), name="bot_pool_keepalive")
    BACKGROUND_TASKS.add(task_pool)
    task_pool.add_done_callback(BACKGROUND_TASKS.discard)

    task_ai = asyncio.create_task(ai_model_watcher_task(application.bot), name="ai_model_watcher")
    BACKGROUND_TASKS.add(task_ai)
    task_ai.add_done_callback(BACKGROUND_TASKS.discard)

    spawn(prepare_ytdlp())


# ---------------------------------------------------------------------------
# Entrypoint
# ---------------------------------------------------------------------------

async def global_error_handler(update: object, context: ContextTypes.DEFAULT_TYPE) -> None:
    """Log network/polling errors without letting unhandled exceptions crash updates."""
    err_str = str(context.error)
    if "Conflict" in err_str:
        log.error("CRITICAL CONFLICT: Terdeteksi konflik koneksi (reconnect collision / instance lain): %s. Memberi jeda 5 detik agar socket Telegram bersih...", err_str)
        await asyncio.sleep(5.0)
    else:
        log.warning("Telegram network/update warning: %s", context.error)


def main():
    tg_base_url = os.environ.get("TELEGRAM_API_BASE_URL", "").strip()
    builder = Application.builder().token(BOT_TOKEN)
    if tg_base_url:
        # Same layout as api.telegram.org: <root>/bot<token>/method and <root>/file/bot<token>/path
        builder = (
            builder
            .base_url(tg_base_url)
            .base_file_url(f"{tg_base_url.removesuffix('/bot')}/file/bot")
        )

    # Active TCP Keep-Alive, TCP_MAXSEG (MSS 1200), and TCP_USER_TIMEOUT options to prevent
    # silent PMTU drops and Wi-Fi/firewall stalls from freezing Telegram polling.
    # TCP_USER_TIMEOUT is set to 30s so it does not collide with Telegram's 10s long-poll hold.
    tg_socket_options = (
        (socket.SOL_SOCKET, socket.SO_KEEPALIVE, 1),
        (socket.IPPROTO_TCP, socket.TCP_KEEPIDLE, 15),
        (socket.IPPROTO_TCP, socket.TCP_KEEPINTVL, 5),
        (socket.IPPROTO_TCP, socket.TCP_KEEPCNT, 3),
        (socket.IPPROTO_TCP, socket.TCP_MAXSEG, 1200),
        (socket.IPPROTO_TCP, 18, 30000),  # TCP_USER_TIMEOUT (30 seconds)
    )

    app = (
        builder
        .post_init(post_init)
        .get_updates_socket_options(tg_socket_options)
        .socket_options(tg_socket_options)
        .get_updates_connect_timeout(10.0)
        .get_updates_read_timeout(30.0)
        .get_updates_pool_timeout(15.0)
        .connect_timeout(10.0)
        .read_timeout(60.0)
        .write_timeout(60.0)
        .pool_timeout(30.0)
        .build()
    )
    app.add_error_handler(global_error_handler)
    app.add_handler(TypeHandler(Update, private_chat_gate), group=-1)
    app.add_handler(CommandHandler("start", start_command))
    app.add_handler(CommandHandler("help", start_command))
    app.add_handler(CommandHandler("ping", ping_command))
    app.add_handler(CommandHandler("foto", page_command, block=False))
    app.add_handler(CommandHandler(["stiker", "sticker"], sticker_command, block=False))
    app.add_handler(MessageHandler(filters.CaptionRegex(r"(?i)^/stic?ker(?:@\w+)?(?:\s|$)"), sticker_command, block=False))
    app.add_handler(CommandHandler("gempa", quake_command, block=False))
    app.add_handler(ChatMemberHandler(remember_adder, ChatMemberHandler.MY_CHAT_MEMBER))
    app.add_handler(CommandHandler("purgecache", purge_cache_command))
    app.add_handler(CommandHandler("allow", allow_command))
    app.add_handler(CommandHandler("allowgroup", allow_command))
    app.add_handler(CommandHandler("disallow", disallow_command))
    app.add_handler(CommandHandler("disallowgroup", disallow_command))
    app.add_handler(CommandHandler("groups", groups_command))
    app.add_handler(CommandHandler("listgroups", groups_command))
    app.add_handler(CommandHandler("cookies", cookies_command))
    app.add_handler(CommandHandler("pausecookies", pause_cookies_command))
    app.add_handler(CommandHandler("resumecookies", resume_cookies_command))
    app.add_handler(CommandHandler("clearcookies", clear_cookies_command))
    app.add_handler(CommandHandler("aimodels", aimodels_command, block=False))
    app.add_handler(CommandHandler("aiwatch", aimodels_command, block=False))
    app.add_handler(CommandHandler("checkai", checkai_command, block=False))
    app.add_handler(CallbackQueryHandler(handle_callback_query, block=False))
    app.add_handler(MessageHandler(filters.Document.ALL, handle_document, block=False))
    app.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND, handle_message, block=False))
    log.info("Bot starting (long polling with 0.0s interval & MSS 1200)...")
    app.run_polling(allowed_updates=Update.ALL_TYPES, poll_interval=0.0, timeout=20)


if __name__ == "__main__":
    main()
