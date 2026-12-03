#!/usr/bin/env python3
"""Teknoloji Emeği Radarı: feeds.yaml'daki RSS kaynaklarını toplayıp statik site üretir.

Kullanım:
    python build.py            # çıktı: ./site
    python build.py ÇIKTI_YOLU # çıktı: verilen klasör
"""

from __future__ import annotations

import html
import http.client
import http.cookiejar
import os
import re
import socket
import sys
import threading
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
from email.utils import format_datetime
from pathlib import Path

import feedparser
from curl_cffi import requests as curl_requests
from curl_cffi.requests import exceptions as curl_exceptions
import numpy as np
import yaml
from jinja2 import Environment, FileSystemLoader, select_autoescape
from sklearn.feature_extraction.text import ENGLISH_STOP_WORDS, TfidfVectorizer

ROOT = Path(__file__).resolve().parent
FEEDS_FILE = ROOT / "feeds.yaml"
TEMPLATES_DIR = ROOT / "templates"

MAX_AGE_DAYS = 45
PAGE_LIMIT = 300
FEED_LIMIT = 100
SUMMARY_CHARS = 200
TITLE_FALLBACK_CHARS = 120
FILTER_SUMMARY_CHARS = 600  # anahtar kelime filtresi özetin ilk kaç karakterine bakar
# "Tümü" görünümünde her Bluesky hesabından en fazla kaç gönderi, kaç günlük
SOCIAL_ALL_PER_ACCOUNT = 3
SOCIAL_ALL_DAYS = 7
SOCIAL_PAGE_LIMIT = 300
# Filtre düğmelerinin sırası; feeds.yaml'daki başka kategoriler sona eklenir.
CATEGORY_ORDER = ["Haber taraması", "Sendikalar", "Analiz", "Sosyal medya"]
USER_AGENT = (
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
)

SITE_TITLE = "Teknoloji Emeği Radarı"
SITE_DESCRIPTION = (
    "Dünyada teknoloji ve oyun sektöründe örgütlenme, sendika ve işçi hakları "
    "haberleri."
)

TR_MONTHS = [
    "Ocak", "Şubat", "Mart", "Nisan", "Mayıs", "Haziran",
    "Temmuz", "Ağustos", "Eylül", "Ekim", "Kasım", "Aralık",
]

try:
    from zoneinfo import ZoneInfo

    ISTANBUL = ZoneInfo("Europe/Istanbul")
except Exception:  # tz veritabanı yoksa sabit UTC+3
    ISTANBUL = timezone(timedelta(hours=3), "Europe/Istanbul")


# --------------------------------------------------------------------------- #
# Yardımcılar
# --------------------------------------------------------------------------- #

def base_url() -> str:
    """GitHub Actions'ta Pages adresini ortam değişkenlerinden kurar."""
    repo_full = os.environ.get("GITHUB_REPOSITORY", "").strip()
    if repo_full and "/" in repo_full:
        owner_env, repo = repo_full.split("/", 1)
        owner = (os.environ.get("GITHUB_REPOSITORY_OWNER") or owner_env).strip().lower()
        if repo.lower() == f"{owner}.github.io":
            return f"https://{owner}.github.io/"
        return f"https://{owner}.github.io/{repo}/"
    return "http://localhost:8000/"


def is_google_news(url: str) -> bool:
    return "news.google." in url


def is_bluesky(url: str) -> bool:
    return "bsky.app/" in url


def is_hackernews(url: str) -> bool:
    return "hnrss.org/" in url


BSKY_NOISE = re.compile(r"\[contains quote post or other embedded content\]", re.I)


# --------------------------------------------------------------------------- #
# Anahtar kelime filtresi (feeds.yaml'da isteğe bağlı `filter: labor|tech|both`)
# Sonu * ile biten kelimeler önek olarak eşleşir; diğerleri tam kelime olmalı.
# --------------------------------------------------------------------------- #

LABOR_KEYWORDS = [
    "union", "unions", "unionize*", "unionise*", "unionization", "unionisation",
    "strike", "strikes", "striking", "walkout*", "picket*", "layoff*", "laid off",
    "lay off", "redundanc*", "job cuts", "organizing", "organising", "organize",
    "organise", "collective bargaining", "union contract", "first contract", "NLRB",
    "union-bust*", "union bust*", "workers", "worker rights", "labor", "labour",
    "severance",
]
TECH_KEYWORDS = [
    "tech", "technology", "software", "developer*", "engineer*", "programmer*",
    "Google", "Alphabet", "Amazon", "Microsoft", "Meta", "Apple", "Netflix", "Tesla",
    "Uber", "TikTok", "OpenAI", "Anthropic", "Nvidia", "Salesforce", "IBM",
    "Activision", "Blizzard", "Ubisoft", "Rockstar", "EA", "Sony", "Nintendo", "Xbox",
    "PlayStation", "video game*", "game studio*", "game dev*", "gaming",
    "Silicon Valley", "startup*", "content moderat*", "data labeler*", "data workers",
    "gig workers", "platform workers", "artificial intelligence", "generative AI",
]
# Yalnızca bu ifadelerden gelen "emek" eşleşmeleri sayılmaz.
LABOR_EXCLUDE_PHRASES = [
    "European Union", "Soviet Union", "credit union", "airstrike", "air strike",
    "drone strike", "military strike", "strike a deal", "striking a balance",
    # aynı ifadelerin çekimli halleri
    "airstrikes", "air strikes", "drone strikes", "military strikes",
    "strikes a deal", "striking a deal", "strike a balance", "strikes a balance",
]


def _keyword_regex(words: list[str]) -> re.Pattern:
    parts = []
    for w in words:
        prefix = w.endswith("*")
        body = r"\s+".join(re.escape(x) for x in w.rstrip("*").split())
        parts.append(r"\b" + body + (r"\w*" if prefix else r"\b"))
    return re.compile("|".join(parts), re.IGNORECASE)


LABOR_RE = _keyword_regex(LABOR_KEYWORDS)
TECH_RE = _keyword_regex(TECH_KEYWORDS)
AI_RE = re.compile(r"\bAI\b")  # büyük harfle ve tek başına "AI"
LABOR_EXCLUDE_RE = re.compile(
    "|".join(r"\b" + r"\s+".join(re.escape(x) for x in p.split()) + r"\b" for p in LABOR_EXCLUDE_PHRASES),
    re.IGNORECASE,
)
FILTERS = {"labor", "tech", "both"}


def matches_labor(text: str) -> bool:
    # Hariç tutulan ifadeleri çıkar; geriye başka emek kelimesi kalıyorsa eşleşir.
    return bool(LABOR_RE.search(LABOR_EXCLUDE_RE.sub(" ", text)))


def matches_tech(text: str) -> bool:
    return bool(TECH_RE.search(text) or AI_RE.search(text))


def passes_filter(kind: str | None, text: str) -> bool:
    if not kind:
        return True
    if kind == "labor":
        return matches_labor(text)
    if kind == "tech":
        return matches_tech(text)
    return matches_labor(text) and matches_tech(text)  # both


def strip_html(text: str) -> str:
    text = re.sub(r"(?is)<(script|style)\b.*?</\1>", " ", text or "")
    text = re.sub(r"(?s)<[^>]+>", " ", text)
    text = html.unescape(text)
    return re.sub(r"\s+", " ", text).strip()


def shorten(text: str, limit: int = SUMMARY_CHARS) -> str:
    """Metni kelime sınırında keser, kısaltıldıysa sonuna "…" ekler."""
    if len(text) <= limit:
        return text
    cut = text[:limit]
    if " " in cut[limit // 2:]:
        cut = cut[: cut.rfind(" ")]
    return cut.rstrip(" ,.;:-–—") + "…"


def normalize_title(title: str) -> str:
    t = unicodedata.normalize("NFKC", title).lower()
    t = "".join(ch if (ch.isalnum() or ch.isspace()) else " " for ch in t)
    return re.sub(r"\s+", " ", t).strip()


def tr_date(dt: datetime) -> str:
    d = dt.astimezone(ISTANBUL)
    return f"{d.day} {TR_MONTHS[d.month - 1]} {d.year}"


def tr_datetime(dt: datetime) -> str:
    d = dt.astimezone(ISTANBUL)
    return f"{tr_date(d)}, {d:%H:%M}"


def entry_datetime(entry) -> datetime | None:
    for key in ("published_parsed", "updated_parsed", "created_parsed"):
        st = entry.get(key)
        if st:
            try:
                # feedparser tarihleri UTC struct_time olarak verir
                return datetime(*st[:6], tzinfo=timezone.utc)
            except (TypeError, ValueError, OverflowError):
                continue
    return None


# --------------------------------------------------------------------------- #
# Toplama
# --------------------------------------------------------------------------- #

# --- İndirme: normal istek -> Chrome taklidi (curl_cffi) -> yeniden denemeler ---------
# GitHub Actions'ta bazı siteler (ör. Substack, Cloudflare arkasında) TLS el sıkışmasından
# bot olduğunu anlayıp 403 döndürüyor; tarayıcı User-Agent'ı tek başına yetmiyor.
# curl_cffi, gerçek bir Chrome'un TLS parmak izini taklit eder.

NORMAL_TIMEOUT = 30
CHROME_TIMEOUT = 45
RETRY_TIMEOUT = 60
RETRY_WAITS = (5, 15)            # zaman aşımı / bağlantı hatasında bekleme süreleri (sn)
FALLBACK_STATUSES = {403, 429, 503}
SUBSTACK_GAP = 2.0               # *.substack.com'a art arda istekler arası bekleme (sn)

METHOD_NORMAL = "normal"
METHOD_CHROME = "chrome-taklidi"
METHOD_RETRY = "yeniden deneme"

CHROME_HEADERS = {
    "Accept": "application/rss+xml, application/xml;q=0.9, text/xml;q=0.8, */*;q=0.5",
    "Accept-Language": "en-US,en;q=0.9",
}


class FetchFailure(Exception):
    """Bir deneme başarısız oldu. kind: 'blocked' (403/429/503, Cloudflare sayfası,
    besleme olmayan yanıt), 'transient' (zaman aşımı, bağlantı, 5xx) ya da 'fatal'."""

    def __init__(self, kind: str, message: str):
        super().__init__(message)
        self.kind = kind


_substack_lock = threading.Lock()
_substack_last = 0.0


def polite_wait(url: str) -> None:
    """Substack'e art arda gelen istekler arasında en az SUBSTACK_GAP saniye bırak."""
    global _substack_last
    host = (urllib.parse.urlsplit(url).hostname or "").lower()
    if not (host == "substack.com" or host.endswith(".substack.com")):
        return
    with _substack_lock:
        wait = _substack_last + SUBSTACK_GAP - time.monotonic()
        if wait > 0:
            time.sleep(wait)
        _substack_last = time.monotonic()


def is_challenge_page(data: bytes) -> bool:
    head = data[:20000]
    return b"cf-chl" in head or b"Just a moment" in head


def get_normal(url: str) -> bytes:
    """1. deneme: standart istek (çerezli, tarayıcı User-Agent'ı)."""
    opener = urllib.request.build_opener(
        urllib.request.HTTPCookieProcessor(http.cookiejar.CookieJar())
    )
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": USER_AGENT,
            "Accept": "application/rss+xml, application/atom+xml, application/xml;q=0.9, text/xml;q=0.8, */*;q=0.5",
            "Accept-Language": "tr,en;q=0.8",
        },
    )
    try:
        with opener.open(req, timeout=NORMAL_TIMEOUT) as resp:
            return resp.read()
    except urllib.error.HTTPError as exc:
        if exc.code in FALLBACK_STATUSES:
            raise FetchFailure("blocked", f"HTTP {exc.code}") from exc
        if exc.code >= 500:
            raise FetchFailure("transient", f"HTTP {exc.code}") from exc
        raise FetchFailure("fatal", f"HTTP {exc.code}") from exc
    except (TimeoutError, socket.timeout, ConnectionError, http.client.HTTPException,
            urllib.error.URLError) as exc:
        raise FetchFailure("transient", f"{type(exc).__name__}: {exc}") from exc


def get_chrome(url: str, timeout: int) -> bytes:
    """2. deneme ve yeniden denemeler: curl_cffi ile Chrome taklidi."""
    try:
        resp = curl_requests.get(url, impersonate="chrome", timeout=timeout,
                                 headers=CHROME_HEADERS, allow_redirects=True)
    except (curl_exceptions.Timeout, curl_exceptions.ConnectionError) as exc:
        raise FetchFailure("transient", f"{type(exc).__name__}: {exc}") from exc
    except curl_exceptions.RequestException as exc:
        raise FetchFailure("transient", f"{type(exc).__name__}: {exc}") from exc
    if resp.status_code in FALLBACK_STATUSES:
        raise FetchFailure("blocked", f"HTTP {resp.status_code}")
    if resp.status_code >= 500:
        raise FetchFailure("transient", f"HTTP {resp.status_code}")
    if resp.status_code >= 400:
        raise FetchFailure("fatal", f"HTTP {resp.status_code}")
    return resp.content


def parse_feed(data: bytes):
    """Baytları besleme olarak ayrıştırır. Cloudflare sayfası ya da besleme olmayan
    yanıt (bozo ve hiç öğe yok) 'blocked' sayılır ki bir sonraki yönteme geçilsin."""
    if is_challenge_page(data):
        raise FetchFailure("blocked", "Cloudflare doğrulama sayfası döndü")
    parsed = feedparser.parse(data)
    if not parsed.entries and parsed.bozo:
        raise FetchFailure("blocked", f"besleme değil ({type(parsed.bozo_exception).__name__})")
    return parsed


def fetch_parsed(url: str):
    """(ayrıştırılmış besleme, kullanılan yöntem) döndürür; hepsi başarısızsa
    FetchFailure fırlatır (mesajda denemelerin sırası yazar)."""
    trail: list[str] = []

    def attempt(label: str, getter):
        polite_wait(url)
        try:
            return parse_feed(getter())
        except FetchFailure as exc:
            trail.append(f"{label}: {exc}")
            raise

    try:
        return attempt(METHOD_NORMAL, lambda: get_normal(url)), METHOD_NORMAL
    except FetchFailure as exc:
        if exc.kind == "fatal":
            raise FetchFailure("fatal", " → ".join(trail)) from None
        need_retry = exc.kind == "transient"

    if not need_retry:  # engellendi: Chrome taklidi
        try:
            return attempt(METHOD_CHROME, lambda: get_chrome(url, CHROME_TIMEOUT)), METHOD_CHROME
        except FetchFailure as exc:
            if exc.kind != "transient":
                raise FetchFailure(exc.kind, " → ".join(trail)) from None

    for wait in RETRY_WAITS:  # zaman aşımı / bağlantı hatası: bekle, Chrome taklidiyle yeniden dene
        time.sleep(wait)
        try:
            return attempt(METHOD_RETRY, lambda: get_chrome(url, RETRY_TIMEOUT)), METHOD_RETRY
        except FetchFailure as exc:
            if exc.kind != "transient":
                break
    raise FetchFailure("fatal", " → ".join(trail))


def fetch(feed: dict) -> tuple[dict, list[dict] | None, str | None, str | None]:
    """Bir kaynağı indirir. (feed, öğeler, hata, yöntem) döndürür; asla istisna fırlatmaz."""
    try:
        parsed, method = fetch_parsed(feed["url"])
    except FetchFailure as exc:
        return feed, None, str(exc)[:300], None
    except Exception as exc:  # beklenmeyen her şey: derleme yine de sürsün
        return feed, None, f"{type(exc).__name__}: {exc}"[:300], None
    if not parsed.entries:
        return feed, None, "Hiç öğe yok", method
    try:
        return feed, parse_entries(feed, parsed.entries), None, method
    except Exception as exc:
        return feed, None, f"{type(exc).__name__}: {exc}"[:300], method


def parse_entries(feed: dict, entries) -> list[dict]:
    gn = is_google_news(feed["url"])
    bsky = is_bluesky(feed["url"])
    hn = is_hackernews(feed["url"])
    items = []
    for e in entries:
        link = (e.get("link") or "").strip()
        dt = entry_datetime(e)
        if not link or dt is None:
            continue

        source = feed["name"]
        summary_raw = e.get("summary") or ""
        if not summary_raw and e.get("content"):
            summary_raw = e["content"][0].get("value", "")
        summary = strip_html(summary_raw)
        title = strip_html(e.get("title", ""))
        # Filtre başlık + özetin girişine bakar. Bazı beslemeler (ör. Labor Notes) tam metnin
        # sonuna "son yazılar" listesi ekliyor; oradaki kelimeler yanlış eşleşme yaratmasın.
        match_text = f"{title} {summary[:FILTER_SUMMARY_CHARS]}"
        comments = ""
        if hn:
            source = "Hacker News"
            comments = (e.get("comments") or "").strip()
            summary = ""  # hnrss açıklaması yalnızca bağlantı/puan bilgisidir
            match_text = title
        if bsky:
            summary = re.sub(r"\s+", " ", BSKY_NOISE.sub(" ", summary)).strip()
            title = re.sub(r"\s+", " ", BSKY_NOISE.sub(" ", title)).strip()
            source = re.sub(r"\s*\(Bluesky\)\s*$", "", source, flags=re.I)
        # Gruplama ve etiketler için özetin tam (temizlenmiş) metni
        body = summary

        # Başlıksız öğeler (ör. Bluesky gönderileri): metnin ilk 120 karakteri başlık olur.
        # (Google Haberler hariç: orada açıklama "Başlık Yayıncı" olduğundan başlıkla eş görünür.)
        if not title or (not gn and normalize_title(title) == normalize_title(summary)):
            if not summary:
                continue
            title = shorten(summary, TITLE_FALLBACK_CHARS)
            summary = ""  # aynı metni ikinci kez göstermeyelim

        if gn:
            publisher = ""
            src = e.get("source")
            if isinstance(src, dict):
                publisher = (src.get("title") or "").strip()
            if " - " in title:
                head, tail = title.rsplit(" - ", 1)
                if not publisher or tail.strip() == publisher:
                    publisher = publisher or tail.strip()
                    title = head.strip()
            source = publisher or "Google Haberler"
            # Google Haberler özetleri yalnızca başlık + yayıncı tekrarıdır.
            summary = ""
            body = ""

        items.append({
            "title": title,
            "link": link,
            "source": source,
            "feed_url": feed["url"],
            "category": feed["category"],
            "dt": dt,
            "summary": shorten(summary) if summary else "",
            "is_gn": gn,
            "is_bsky": bsky,
            "is_social": bsky or hn,  # "Tümü"de kaynak başına sınırlanır
            "badge": "Bluesky" if bsky else ("HN" if hn else ""),
            "comments": comments,
            "match_text": match_text,
            "body": body,
        })
    return items




# --------------------------------------------------------------------------- #
# Aynı hikâyeyi gruplama (kurala dayalı; yapay zekâ / API kullanılmaz)
# --------------------------------------------------------------------------- #

SIMILARITY_THRESHOLD = 0.45   # TF-IDF kosinüs benzerliği alt sınırı
MERGE_WINDOW_HOURS = 72       # iki öğe en fazla bu kadar saat arayla birleşir
GROUP_MAX_SPAN_DAYS = 7       # bir grup en eskiden en yeniye bu kadar günü aşamaz
COMPARE_SUMMARY_CHARS = 200
TAG_SUMMARY_CHARS = 600       # etiketler başlık + özetin girişine bakar (filtreyle aynı neden)

TRACKING_PARAM_RE = re.compile(r"^(utm_|fbclid|gclid|ref)", re.I)
URL_RE = re.compile(r"https?://[^\s<>\"'\]\)]+")
GENERIC_TERMS = {"the", "a", "an", "this", "how", "why", "what", "new", "ai", "us", "uk", "ceo"}
# Başlık Biçiminde Yazılan Manşetlerde "Of", "And", "To" gibi bağlaçlar da büyük harflidir;
# bunlar ortak "anahtar terim" sayılmasın diye İngilizce durak kelimeleri de yok sayılır.
IGNORED_TERMS = GENERIC_TERMS | set(ENGLISH_STOP_WORDS)


def canonical_url(url: str) -> str:
    """Bağlantıyı karşılaştırma için sadeleştirir: küçük harfli şema/host, www./amp. yok,
    /amp yok, izleme parametreleri yok, sondaki / ve #parça yok.
    (http ve https aynı sayılır, şema anahtara katılmaz.)"""
    try:
        parts = urllib.parse.urlsplit(url.strip())
    except ValueError:
        return url.strip().lower()
    host = (parts.hostname or "").lower()
    for prefix in ("www.", "amp."):
        if host.startswith(prefix):
            host = host[len(prefix):]
    segments = [seg for seg in parts.path.split("/") if seg and seg.lower() != "amp"]
    path = "/" + "/".join(segments) if segments else ""
    query = urllib.parse.urlencode([
        (k, v) for k, v in urllib.parse.parse_qsl(parts.query, keep_blank_values=True)
        if not TRACKING_PARAM_RE.match(k)
    ])
    return host + path + (f"?{query}" if query else "")


def first_url_in(text: str) -> str | None:
    for m in URL_RE.finditer(text or ""):
        url = m.group(0).rstrip(".,;:!?…")
        if url.endswith("...") or "…" in m.group(0):
            continue  # kısaltılmış (kesik) bağlantı
        return url
    return None


def compare_text(it: dict) -> str:
    return f"{it['title']}. {it['body'][:COMPARE_SUMMARY_CHARS]}".strip()


def key_terms(text: str) -> set[str]:
    """Cümle başında olmayan büyük harfli kelimeler + sayılar (küçük harfe çevrilmiş)."""
    terms: set[str] = set()
    for sentence in re.split(r"(?<=[.!?])\s+|\n+|\s+[–—|]\s+|:\s+", text):
        words = re.findall(r"[^\W\d_][\w'’&-]*", sentence)
        for w in words[1:]:
            w = re.sub(r"['’]s$", "", w)
            if w[:1].isupper() and w.lower() not in IGNORED_TERMS:
                terms.add(w.lower())
    for num in re.findall(r"\d+(?:[.,]\d+)*", text):
        terms.add(num)
    return terms


class UnionFind:
    def __init__(self, n: int):
        self.parent = list(range(n))

    def find(self, x: int) -> int:
        while self.parent[x] != x:
            self.parent[x] = self.parent[self.parent[x]]
            x = self.parent[x]
        return x

    def union(self, a: int, b: int) -> None:
        ra, rb = self.find(a), self.find(b)
        if ra != rb:
            self.parent[rb] = ra


def drop_exact_duplicates(items: list[dict]) -> list[dict]:
    """Aynı kaynağın aynı haberi iki kez gelmesini (ör. iki Google Haberler araması) eler.
    Google Haberler dışındaki kopya tercih edilir."""
    out, seen = [], set()
    for it in sorted(items, key=lambda i: (i["is_gn"], i["dt"])):
        src = it["source"].lower()
        keys = {(src, "l", canonical_url(it["link"])), (src, "t", normalize_title(it["title"]))}
        if keys & seen:
            continue
        seen |= keys
        out.append(it)
    return out


def lead_rank(it: dict) -> tuple:
    """Grubun başında gösterilecek öğe: resmî sendika > analiz > haber sitesi >
    Google Haberler > sosyal medya; eşitlikte haberi ilk veren."""
    if it["category"] == "Sendikalar":
        rank = 0
    elif it["category"] == "Analiz":
        rank = 1
    elif it["category"] == "Sosyal medya" or it["is_social"]:
        rank = 4
    elif it["is_gn"]:
        rank = 3
    else:
        rank = 2
    return (rank, it["dt"])


def group_items(items: list[dict], threshold: float = SIMILARITY_THRESHOLD) -> list[list[dict]]:
    n = len(items)
    uf = UnionFind(n)

    # Adım A: aynı (sadeleştirilmiş) bağlantı. HN öğelerinin bağlantısı zaten asıl makale;
    # Bluesky gönderisindeki ilk bağlantı da ek anahtar olarak kullanılır.
    # Ayrıca birebir aynı başlık (en az 4 kelime) de aynı hikâye sayılır.
    owner: dict[str, int] = {}
    for idx, it in enumerate(items):
        keys = {"l:" + canonical_url(it["link"])}
        if it["is_bsky"]:
            url = first_url_in(it["body"])
            if url:
                keys.add("l:" + canonical_url(url))
        nt = normalize_title(it["title"])
        if len(nt.split()) >= 4:
            keys.add("t:" + nt)
        for k in keys:
            if k in owner:
                uf.union(owner[k], idx)
            else:
                owner[k] = idx

    # Adım B: başlık (+ özet girişi) benzerliği
    texts = [compare_text(it) for it in items]
    terms = [key_terms(t) for t in texts]
    try:
        matrix = TfidfVectorizer(stop_words="english", ngram_range=(1, 2), sublinear_tf=True).fit_transform(texts)
        sim = (matrix @ matrix.T).toarray()  # TF-IDF satırları L2-normlu: çarpım = kosinüs
    except ValueError:  # hiç kelime kalmadıysa
        sim = np.zeros((n, n))
    window = MERGE_WINDOW_HOURS * 3600
    for a, b in np.argwhere(np.triu(sim, k=1) >= threshold):
        a, b = int(a), int(b)
        if abs((items[a]["dt"] - items[b]["dt"]).total_seconds()) > window:
            continue
        if not (terms[a] & terms[b]):
            continue
        uf.union(a, b)

    clusters: dict[int, list[dict]] = {}
    for idx, it in enumerate(items):
        clusters.setdefault(uf.find(idx), []).append(it)

    # Bir grup 7 günden uzun bir aralığa yayılamaz: gerekirse zamana göre böl.
    max_span = timedelta(days=GROUP_MAX_SPAN_DAYS)
    groups: list[list[dict]] = []
    for members in clusters.values():
        members.sort(key=lambda i: i["dt"])
        chunk = [members[0]]
        for it in members[1:]:
            if it["dt"] - chunk[0]["dt"] > max_span:
                groups.append(chunk)
                chunk = [it]
            else:
                chunk.append(it)
        groups.append(chunk)
    return groups


# --------------------------------------------------------------------------- #
# Kazanım / Alarm etiketleri (anahtar kelimeyle)
# --------------------------------------------------------------------------- #

# Not: Bu listeler, gerçek verideki örneklere bakılarak özgün listeden sıkılaştırıldı:
# "union recognition", "protections", "first contract", "union contract" ve tek başına "raises"
# çok fazla yanlış eşleşme veriyordu (oylama öncesi haberler, talepler, "fight for a first
# contract", "raises concerns"); bunlar çıkarıldı. Tek başına "win"/"victory"/"victoire" de
# çoğu zaman hedef bildiriyordu ("Build to Win", "la victoire est au bout du chemin"); yerine
# sonuç bildiren kalıplar kondu.
KAZANIM_KEYWORDS = [
    "ratif*", "tentative agreement",
    "finalize union contract", "finalizes union contract", "finalized union contract",
    "finalise union contract", "finalises union contract", "finalised union contract",
    "reached an agreement", "reach agreement", "collective agreement",
    "voluntary recognition", "recognize the union", "recognise the union",
    "recognized the union", "recognised the union",
    "voted to unionize", "voted to unionise", "vote to unionize", "vote to unionise",
    "voted to join", "reinstat*", "back pay", "neutrality agreement",
    "pay rise", "pay raises", "wage raises", "ruled in favor", "ruled in favour",
    "NLRB found", "NLRB ruled",
    # Fransızca
    "réintégr*", "reconnaissance syndicale",
]
# Çok anlamlı kelimeler: yalnızca aynı metinde emek/sendika bağlamı da varsa sayılır
# (seçim zaferleri, şirket anlaşmaları, yatırım haberleri elensin diye).
KAZANIM_WIN_KEYWORDS = [
    "won", "wins", "declares victory", "declared victory", "claims victory", "claimed victory",
    "a victory for", "victory for workers", "historic victory", "major victory", "big victory",
    "big win", "major win", "huge win", "historic win",
    "victoire syndicale", "une victoire pour", "victoire pour les",
]
KAZANIM_CONTEXT_KEYWORDS = KAZANIM_WIN_KEYWORDS + ["secured", "secures", "settlement", "accord"]
KAZANIM_WIN_EXCLUDE = ["game of the year", "award", "awards", "GOTY", "esports", "tournament", "box office"]
# Bunlar geçiyorsa kazanım değil, yenilgi haberidir (ör. "staff vote against union recognition").
KAZANIM_NEGATORS = ["voted against", "vote against", "voted down", "vote down", "reject*", "voted no"]
LABOR_CONTEXT_FR = ["syndicat*", "syndical*", "grève*", "salarié*", "travailleu*"]
CONTRACTIONS_RE = re.compile(r"\bwon['’]t\b", re.I)
HASHTAG_RE = re.compile(r"#\w+")  # kampanya etiketleri (#RatifyILO190) sonuç değildir

ALARM_KEYWORDS = [
    "layoff*", "laid off", "lay off", "lays off", "job cuts", "cuts jobs", "cutting jobs",
    "cut jobs", "redundanc*", "fired", "firing", "fires", "union-bust*", "union bust*",
    "retaliat*", "unfair dismissal", "dismiss*", "closure", "closes studio", "shut down",
    "shuts down", "shutter*", "refuses to bargain", "refused to bargain",
    "refusing to bargain", "anti-union", "replaced by AI", "replace workers with AI",
    "replacing workers with AI",
    # Fransızca
    "licenci*", "suppression de postes", "suppressions de postes", "fermeture", "plan social",
]

KAZANIM_RE = _keyword_regex(KAZANIM_KEYWORDS)
KAZANIM_CONTEXT_RE = _keyword_regex(KAZANIM_CONTEXT_KEYWORDS)
KAZANIM_WIN_RE = _keyword_regex(KAZANIM_WIN_KEYWORDS)
KAZANIM_WIN_EXCLUDE_RE = _keyword_regex(KAZANIM_WIN_EXCLUDE)
KAZANIM_NEGATOR_RE = _keyword_regex(KAZANIM_NEGATORS)
LABOR_CONTEXT_FR_RE = _keyword_regex(LABOR_CONTEXT_FR)
ALARM_RE = _keyword_regex(ALARM_KEYWORDS)


def tag_text(it: dict) -> str:
    return f"{it['title']} {it['body'][:TAG_SUMMARY_CHARS]}"


def is_kazanim(text: str) -> bool:
    text = HASHTAG_RE.sub(" ", CONTRACTIONS_RE.sub(" ", text))  # "won't" bir "won" değildir
    if KAZANIM_NEGATOR_RE.search(text):
        return False
    if KAZANIM_RE.search(text):
        return True
    m = KAZANIM_CONTEXT_RE.search(text)
    if not m:
        return False
    if KAZANIM_WIN_RE.search(text) and KAZANIM_WIN_EXCLUDE_RE.search(text):
        # ödül/turnuva haberi: yalnızca win/won/victory dışı bir bağlam kelimesi varsa say
        rest = KAZANIM_WIN_RE.sub(" ", text)
        if not KAZANIM_CONTEXT_RE.search(rest):
            return False
        text = rest
    has_context = bool(matches_labor(KAZANIM_CONTEXT_RE.sub(" ", text)) or LABOR_CONTEXT_FR_RE.search(text))
    return has_context


def is_alarm(text: str) -> bool:
    return bool(ALARM_RE.search(text))


def make_group(members: list[dict]) -> dict:
    lead = min(members, key=lead_rank)
    others = sorted((m for m in members if m is not lead), key=lambda m: m["dt"], reverse=True)
    texts = [tag_text(m) for m in members]
    return {
        "lead": lead,
        "others": others,
        "size": len(members),
        "dt": max(m["dt"] for m in members),  # hikâye yeni haber aldıkça üstte kalır
        "category": lead["category"],
        "is_social": lead["is_social"],
        "feed_url": lead["feed_url"],
        "kazanim": any(is_kazanim(t) for t in texts),
        "alarm": any(is_alarm(t) for t in texts),
        "in_all": True,  # "Tümü" görünümünde gösterilsin mi
    }


# "Bugün tarihte" paylaşımları haber değildir; sosyal medyadan çıkarılır.
OTD_RE = re.compile(r"(?<![\w#])#(?:otd|onthisday)\b", re.IGNORECASE)


def drop_on_this_day(items: list[dict]) -> tuple[list[dict], dict[str, int]]:
    kept, dropped = [], {}
    for it in items:
        text = f"{it['title']} {it['summary']} {it['body']}"
        if it["category"] == "Sosyal medya" and OTD_RE.search(text):
            dropped[it["source"]] = dropped.get(it["source"], 0) + 1
        else:
            kept.append(it)
    return kept, dropped


def build_groups(items: list[dict], now: datetime, threshold: float = SIMILARITY_THRESHOLD) -> list[dict]:
    groups = [make_group(m) for m in group_items(drop_exact_duplicates(items), threshold)]
    groups.sort(key=lambda g: g["dt"], reverse=True)

    # Sosyal medya (Bluesky, Hacker News) gürültülü: başında sosyal medya öğesi olan
    # gruplardan "Tümü"de kaynak başına son 7 günün en fazla 3'ü. "Sosyal medya"
    # filtresi 45 gün içindeki hepsini gösterir.
    news = [g for g in groups if not g["is_social"]][:PAGE_LIMIT]
    social = [g for g in groups if g["is_social"]][:SOCIAL_PAGE_LIMIT]
    social_cutoff = now - timedelta(days=SOCIAL_ALL_DAYS)
    per_source: dict[str, int] = {}
    for g in social:  # en yeniden eskiye
        n = per_source.get(g["feed_url"], 0)
        g["in_all"] = g["dt"] >= social_cutoff and n < SOCIAL_ALL_PER_ACCOUNT
        if g["in_all"]:
            per_source[g["feed_url"]] = n + 1
    return sorted(news + social, key=lambda g: g["dt"], reverse=True)


# --------------------------------------------------------------------------- #
# Çıktılar
# --------------------------------------------------------------------------- #

ATOM_NS = "http://www.w3.org/2005/Atom"


def other_sources(group: dict) -> list[str]:
    lead_src = group["lead"]["source"]
    return [s for s in dict.fromkeys(m["source"] for m in group["others"]) if s != lead_src]


def write_rss(path: Path, groups: list[dict], base: str, now: datetime) -> None:
    ET.register_namespace("atom", ATOM_NS)
    rss = ET.Element("rss", {"version": "2.0"})
    ch = ET.SubElement(rss, "channel")
    ET.SubElement(ch, "title").text = SITE_TITLE
    ET.SubElement(ch, "link").text = base
    ET.SubElement(ch, "description").text = SITE_DESCRIPTION
    ET.SubElement(ch, "language").text = "tr"
    ET.SubElement(ch, "lastBuildDate").text = format_datetime(now)
    ET.SubElement(ch, "generator").text = "Teknoloji Emeği Radarı build.py"
    ET.SubElement(ch, f"{{{ATOM_NS}}}link", {
        "href": base + "feed.xml", "rel": "self", "type": "application/rss+xml",
    })
    for g in groups:
        it = g["lead"]
        prefix = ("[Kazanım] " if g["kazanim"] else "") + ("[Alarm] " if g["alarm"] else "")
        el = ET.SubElement(ch, "item")
        ET.SubElement(el, "title").text = prefix + it["title"]
        ET.SubElement(el, "link").text = it["link"]
        ET.SubElement(el, "guid", {"isPermaLink": "true"}).text = it["link"]
        ET.SubElement(el, "pubDate").text = format_datetime(g["dt"])
        ET.SubElement(el, "category").text = it["category"]
        ET.SubElement(el, "source", {"url": it["feed_url"]}).text = it["source"]
        parts = [it["summary"]] if it["summary"] else []
        also = other_sources(g)
        if also:
            parts.append("Ayrıca: " + ", ".join(also))
        if parts:
            ET.SubElement(el, "description").text = "\n\n".join(parts)
    tree = ET.ElementTree(rss)
    ET.indent(tree, space="  ")
    tree.write(path, encoding="utf-8", xml_declaration=True)


def write_opml(path: Path, feeds: list[dict], now: datetime) -> None:
    opml = ET.Element("opml", {"version": "2.0"})
    head = ET.SubElement(opml, "head")
    ET.SubElement(head, "title").text = f"{SITE_TITLE} kaynakları"
    ET.SubElement(head, "dateCreated").text = format_datetime(now)
    body = ET.SubElement(opml, "body")
    groups: dict[str, ET.Element] = {}
    for f in feeds:
        cat = f["category"]
        if cat not in groups:
            groups[cat] = ET.SubElement(body, "outline", {"text": cat, "title": cat})
        ET.SubElement(groups[cat], "outline", {
            "type": "rss", "text": f["name"], "title": f["name"], "xmlUrl": f["url"],
        })
    tree = ET.ElementTree(opml)
    ET.indent(tree, space="  ")
    tree.write(path, encoding="utf-8", xml_declaration=True)


def with_dates(it: dict) -> dict:
    return {**it, "date_tr": tr_date(it["dt"]), "date_iso": it["dt"].isoformat()}


def week_stats(groups: list[dict], now: datetime) -> dict:
    week = [g for g in groups if g["in_all"] and g["dt"] >= now - timedelta(days=7)]
    return {
        "stories": len(week),
        "kazanim": sum(g["kazanim"] for g in week),
        "alarm": sum(g["alarm"] for g in week),
    }


def write_html(path: Path, groups, feeds, failed, base, now, fallbacks=()) -> None:
    env = Environment(
        loader=FileSystemLoader(TEMPLATES_DIR),
        autoescape=select_autoescape(["html", "j2"]),
        trim_blocks=True,
        lstrip_blocks=True,
    )
    seen = list(dict.fromkeys(f["category"] for f in feeds))
    categories = [c for c in CATEGORY_ORDER if c in seen] + [c for c in seen if c not in CATEGORY_ORDER]
    page = env.get_template("index.html.j2").render(
        title=SITE_TITLE,
        description=SITE_DESCRIPTION,
        groups=[{
            **g,
            "lead": with_dates(g["lead"]),
            "others": [with_dates(m) for m in g["others"]],
            "date_iso": g["dt"].isoformat(),
        } for g in groups],
        week=week_stats(groups, now),
        categories=categories,
        failed=failed,
        fallbacks=list(fallbacks),
        feed_count=len(feeds),
        feed_url=base + "feed.xml",
        opml_url=base + "feeds.opml",
        updated=tr_datetime(now),
        updated_iso=now.isoformat(),
    )
    path.write_text(page, encoding="utf-8")


# --------------------------------------------------------------------------- #

def collect(feeds: list[dict], now: datetime) -> tuple[list[dict], list[dict], list[tuple], list[dict]]:
    """Tüm kaynakları çeker, filtreler. Döndürür: (son 45 günün öğeleri, hatalı kaynaklar,
    filtre özeti, normal yöntem dışında erişilen kaynaklar)."""
    cutoff = now - timedelta(days=MAX_AGE_DAYS)
    all_items: list[dict] = []
    failed: list[dict] = []
    fallbacks: list[dict] = []
    filter_stats: list[tuple] = []
    # Google Haberler aynı anda çok istek gelince 429 döndürür: onları sırayla,
    # aralarında kısa bir beklemeyle çek; diğer kaynakları paralel çek.
    gn_feeds = [f for f in feeds if is_google_news(f["url"])]
    other_feeds = [f for f in feeds if not is_google_news(f["url"])]

    def fetch_gn_sequential():
        out = []
        for i, f in enumerate(gn_feeds):
            if i:
                time.sleep(2)
            out.append(fetch(f))
        return out

    with ThreadPoolExecutor(max_workers=8) as pool:
        gn_future = pool.submit(fetch_gn_sequential)
        other_results = list(pool.map(fetch, other_feeds))
        gn_results = gn_future.result()
    by_url = {r[0]["url"]: r for r in gn_results + other_results}
    for feed in feeds:
        _, items, err, method = by_url[feed["url"]]
        if method and method != METHOD_NORMAL:
            fallbacks.append({"name": feed["name"], "method": method})
            print(f"  ↻ {feed['name']}: {method} ile erişildi")
        if err:
            failed.append({"name": feed["name"], "url": feed["url"], "reason": err})
            print(f"  ✗ {feed['name']}: {err}")
            continue
        kind = (feed.get("filter") or "").strip().lower() or None
        if kind and kind not in FILTERS:
            print(f"  ! {feed['name']}: bilinmeyen filtre '{kind}', filtre uygulanmadı")
            kind = None
        fetched = len(items)
        if kind:
            items = [i for i in items if passes_filter(kind, i["match_text"])]
        recent = [i for i in items if cutoff <= i["dt"] <= now + timedelta(days=1)]
        if kind:
            filter_stats.append((feed["name"], kind, fetched, len(items), len(recent)))
            print(f"  ✓ {feed['name']}: {fetched} öğe çekildi, filtreden ({kind}) {len(items)} geçti, "
                  f"{len(recent)} son {MAX_AGE_DAYS} gün")
        else:
            print(f"  ✓ {feed['name']}: {fetched} öğe, {len(recent)} son {MAX_AGE_DAYS} gün")
        all_items.extend(recent)
    return all_items, failed, filter_stats, fallbacks


def main(argv: list[str]) -> int:
    out_dir = Path(argv[1]).resolve() if len(argv) > 1 else ROOT / "site"
    out_dir.mkdir(parents=True, exist_ok=True)

    feeds = yaml.safe_load(FEEDS_FILE.read_text(encoding="utf-8"))["feeds"]
    base = base_url()
    now = datetime.now(timezone.utc).replace(microsecond=0)

    items, failed, filter_stats, fallbacks = collect(feeds, now)
    items, otd_dropped = drop_on_this_day(items)
    if otd_dropped:
        print(f"#OtD / #OnThisDay paylaşımları çıkarıldı ({sum(otd_dropped.values())}):")
        for src, n in sorted(otd_dropped.items(), key=lambda x: -x[1]):
            print(f"  {src}: {n}")
    groups = build_groups(items, now)
    rss_groups = [g for g in groups if g["in_all"]][:FEED_LIMIT]

    write_html(out_dir / "index.html", groups, feeds, failed, base, now, fallbacks)
    write_rss(out_dir / "feed.xml", rss_groups, base, now)
    write_opml(out_dir / "feeds.opml", feeds, now)

    if filter_stats:
        print("Filtre özeti (çekilen -> geçen -> son 45 gün):")
        for name, kind, fetched, kept, recent_n in filter_stats:
            print(f"  {name} [{kind}]: {fetched} -> {kept} -> {recent_n}")
    multi = [g for g in groups if g["size"] > 1]
    week = week_stats(groups, now)
    print(
        f"Gruplama: {len(items)} ham öğe -> {sum(g['size'] for g in groups)} öğe sayfada, "
        f"{len(groups)} grup ({len(multi)} çok kaynaklı, en büyüğü "
        f"{max((g['size'] for g in groups), default=0)} öğe). "
        f"Bu hafta: {week['stories']} hikâye, {week['kazanim']} Kazanım, {week['alarm']} Alarm."
    )
    print(
        f"Bitti: sayfada {len(groups)} grup (Tümü görünümünde {sum(g['in_all'] for g in groups)}), "
        f"feed.xml'de {len(rss_groups)} grup, {len(feeds) - len(failed)}/{len(feeds)} kaynak çalıştı. "
        f"Adres: {base} -> {out_dir}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
