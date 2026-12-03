#!/usr/bin/env python3
"""Teknoloji Emeği Radarı: feeds.yaml'daki RSS kaynaklarını toplayıp statik site üretir.

Kullanım:
    python build.py            # çıktı: ./site
    python build.py ÇIKTI_YOLU # çıktı: verilen klasör
"""

from __future__ import annotations

import html
import http.cookiejar
import os
import re
import sys
import time
import unicodedata
import urllib.error
import urllib.request
import xml.etree.ElementTree as ET
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timedelta, timezone
from email.utils import format_datetime
from pathlib import Path

import feedparser
import yaml
from jinja2 import Environment, FileSystemLoader, select_autoescape

ROOT = Path(__file__).resolve().parent
FEEDS_FILE = ROOT / "feeds.yaml"
TEMPLATES_DIR = ROOT / "templates"

TIMEOUT = 20
MAX_AGE_DAYS = 45
PAGE_LIMIT = 300
FEED_LIMIT = 100
SUMMARY_CHARS = 200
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


def strip_html(text: str) -> str:
    text = re.sub(r"(?is)<(script|style)\b.*?</\1>", " ", text or "")
    text = re.sub(r"(?s)<[^>]+>", " ", text)
    text = html.unescape(text)
    return re.sub(r"\s+", " ", text).strip()


def shorten(text: str, limit: int = SUMMARY_CHARS) -> str:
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

def download(url: str) -> bytes:
    """Tarayıcı gibi indirir. Çerez kullanır (bazı siteler çerezsiz yönlendirme döngüsüne girer);
    429/5xx yanıtlarında kısa bir beklemeyle iki kez daha dener."""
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
    for attempt in range(3):
        try:
            with opener.open(req, timeout=TIMEOUT) as resp:
                return resp.read()
        except urllib.error.HTTPError as exc:
            if attempt < 2 and (exc.code == 429 or exc.code >= 500):
                time.sleep(5 * (attempt + 1))
                continue
            raise
    raise RuntimeError("unreachable")


def fetch(feed: dict) -> tuple[dict, list[dict] | None, str | None]:
    """Bir kaynağı indirir. (feed, öğeler, hata) döndürür; hiçbir zaman istisna fırlatmaz."""
    try:
        parsed = feedparser.parse(download(feed["url"]))
        if not parsed.entries:
            reason = "Hiç öğe yok"
            if parsed.bozo:
                reason += f" (ayrıştırma hatası: {type(parsed.bozo_exception).__name__})"
            return feed, None, reason
        return feed, parse_entries(feed, parsed.entries), None
    except Exception as exc:  # ağ, HTTP, zaman aşımı, ayrıştırma...
        msg = str(exc) or type(exc).__name__
        return feed, None, f"{type(exc).__name__}: {msg}"[:200]


def parse_entries(feed: dict, entries) -> list[dict]:
    gn = is_google_news(feed["url"])
    items = []
    for e in entries:
        title = strip_html(e.get("title", ""))
        link = (e.get("link") or "").strip()
        if not title or not link:
            continue
        dt = entry_datetime(e)
        if dt is None:
            continue

        source = feed["name"]
        summary_raw = e.get("summary") or ""
        if not summary_raw and e.get("content"):
            summary_raw = e["content"][0].get("value", "")
        summary = strip_html(summary_raw)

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

        items.append({
            "title": title,
            "link": link,
            "source": source,
            "feed_url": feed["url"],
            "category": feed["category"],
            "dt": dt,
            "summary": shorten(summary) if summary else "",
            "is_gn": gn,
        })
    return items


def dedupe(items: list[dict]) -> list[dict]:
    # Google Haberler olmayan kopyalar önce gelsin ki tercih edilsinler.
    ordered = sorted(items, key=lambda i: (i["is_gn"], -i["dt"].timestamp()))
    seen_links: set[str] = set()
    seen_titles: set[str] = set()
    out = []
    for it in ordered:
        key_t = normalize_title(it["title"])
        if it["link"] in seen_links or (key_t and key_t in seen_titles):
            continue
        seen_links.add(it["link"])
        if key_t:
            seen_titles.add(key_t)
        out.append(it)
    return out


# --------------------------------------------------------------------------- #
# Çıktılar
# --------------------------------------------------------------------------- #

ATOM_NS = "http://www.w3.org/2005/Atom"


def write_rss(path: Path, items: list[dict], base: str, now: datetime) -> None:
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
    for it in items:
        el = ET.SubElement(ch, "item")
        ET.SubElement(el, "title").text = it["title"]
        ET.SubElement(el, "link").text = it["link"]
        ET.SubElement(el, "guid", {"isPermaLink": "true"}).text = it["link"]
        ET.SubElement(el, "pubDate").text = format_datetime(it["dt"])
        ET.SubElement(el, "category").text = it["category"]
        ET.SubElement(el, "source", {"url": it["feed_url"]}).text = it["source"]
        if it["summary"]:
            ET.SubElement(el, "description").text = it["summary"]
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


def write_html(path: Path, items, feeds, failed, base, now) -> None:
    env = Environment(
        loader=FileSystemLoader(TEMPLATES_DIR),
        autoescape=select_autoescape(["html", "j2"]),
        trim_blocks=True,
        lstrip_blocks=True,
    )
    categories = list(dict.fromkeys(f["category"] for f in feeds))
    page = env.get_template("index.html.j2").render(
        title=SITE_TITLE,
        description=SITE_DESCRIPTION,
        items=[{**it, "date_tr": tr_date(it["dt"]), "date_iso": it["dt"].isoformat()} for it in items],
        categories=categories,
        failed=failed,
        feed_count=len(feeds),
        feed_url=base + "feed.xml",
        opml_url=base + "feeds.opml",
        updated=tr_datetime(now),
        updated_iso=now.isoformat(),
    )
    path.write_text(page, encoding="utf-8")


# --------------------------------------------------------------------------- #

def main(argv: list[str]) -> int:
    out_dir = Path(argv[1]).resolve() if len(argv) > 1 else ROOT / "site"
    out_dir.mkdir(parents=True, exist_ok=True)

    feeds = yaml.safe_load(FEEDS_FILE.read_text(encoding="utf-8"))["feeds"]
    base = base_url()
    now = datetime.now(timezone.utc).replace(microsecond=0)
    cutoff = now - timedelta(days=MAX_AGE_DAYS)

    all_items: list[dict] = []
    failed: list[dict] = []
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
    results = [by_url[f["url"]] for f in feeds]
    for feed, items, err in results:
        if err:
            failed.append({"name": feed["name"], "url": feed["url"], "reason": err})
            print(f"  ✗ {feed['name']}: {err}")
            continue
        recent = [i for i in items if cutoff <= i["dt"] <= now + timedelta(days=1)]
        print(f"  ✓ {feed['name']}: {len(items)} öğe, {len(recent)} son {MAX_AGE_DAYS} gün")
        all_items.extend(recent)

    items = sorted(dedupe(all_items), key=lambda i: i["dt"], reverse=True)

    write_html(out_dir / "index.html", items[:PAGE_LIMIT], feeds, failed, base, now)
    write_rss(out_dir / "feed.xml", items[:FEED_LIMIT], base, now)
    write_opml(out_dir / "feeds.opml", feeds, now)

    print(
        f"Bitti: {len(items[:PAGE_LIMIT])} öğe sayfada, {min(len(items), FEED_LIMIT)} öğe feed.xml'de, "
        f"{len(feeds) - len(failed)}/{len(feeds)} kaynak çalıştı. Adres: {base} -> {out_dir}"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
