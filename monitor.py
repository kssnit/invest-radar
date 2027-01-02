#!/usr/bin/env python3
"""
투자 레이더 봇 (휴대폰 상시 실행 버전)

- DART 공시 (OpenDART API)           : 평일 낮 1분마다, 그 외 10분마다
- 나라장터 개찰결과 (공공데이터포털)   : 평일 낮 10분마다, 그 외 30분마다
- 전시회/결정 시한 같은 일정 알림      : config.json 의 events
새 소식은 디스코드로 알리고, 대시보드 데이터(docs/data.json)와 생존 신호(docs/alive.json)를
GitHub 저장소에 올려 GitHub Pages 대시보드가 갱신되게 합니다.

파이썬 표준 라이브러리만 사용합니다 (설치할 패키지 없음).

  python monitor.py --loop           # 계속 실행 (휴대폰에서 쓰는 방식)
  python monitor.py --once           # 한 번만 확인
  python monitor.py --once --dry-run # 디스코드·GitHub 로 보내지 않고 화면에만 출력
  python monitor.py --test-discord   # 디스코드 연결 테스트
  python monitor.py --setup-github   # 저장소에 대시보드·설정·감시 파일 올리기
"""
import argparse
import base64
import email.utils
import gzip
import hashlib
import html as htmllib
import io
import json
import math
import re
import os
import signal
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
import zipfile
from datetime import date, datetime, timedelta, timezone

try:
    import fcntl  # 안드로이드(Termux)·리눅스·맥
except ImportError:  # 윈도우
    fcntl = None

VERSION = "2.23.0-phone"
KST = timezone(timedelta(hours=9))
ROOT = os.path.dirname(os.path.abspath(__file__))
CONFIG_PATH = os.path.join(ROOT, "config.json")
STATE_PATH = os.path.join(ROOT, "state", "state.json")
LOCK_PATH = os.path.join(ROOT, "state", "bot.lock")
DATA_PATH = os.path.join(ROOT, "docs", "data.json")
ALIVE_PATH = os.path.join(ROOT, "docs", "alive.json")
LOG_PATH = os.path.join(ROOT, "logs", "bot.log")
ENV_PATH = os.path.join(ROOT, ".env")
MARKET_CACHE_PATH = os.path.join(ROOT, "state", "market_cache.json")
KR_NAMES_PATH = os.path.join(ROOT, "state", "kr_names.json")  # 국내 상장사 이름표 (일주일에 한 번 DART 에서)
FLOW_PATH = os.path.join(ROOT, "state", "flow.json")          # 외국인·기관·개인 수급 기록
FIN_PATH = os.path.join(ROOT, "state", "fin.json")            # 재무제표 요약 (국내 DART · 미국 SEC)
KAKAO_TOKEN_PATH = os.path.join(ROOT, "state", "kakao_token.json")  # 휴대폰에만 저장 (GitHub 에 안 올려요)
KAKAO_AUTH = "https://kauth.kakao.com/oauth"
KAKAO_MEMO = "https://kapi.kakao.com/v2/api/talk/memo/default/send"
KAKAO_SEND = ("all", "alerts", "important", "none")
KAKAO_DOMAINS = ["https://dart.fss.or.kr", "https://news.google.com", "https://www.g2b.go.kr"]
KAKAO_PENDING_MAX = 40

DART_LIST_URL = "https://opendart.fss.or.kr/api/list.json"
DART_CORP_URL = "https://opendart.fss.or.kr/api/corpCode.xml"
DART_VIEW_URL = "https://dart.fss.or.kr/dsaf001/main.do?rcpNo="
DART_FIN_URL = "https://opendart.fss.or.kr/api/fnlttMultiAcnt.json"   # 여러 회사의 주요 계정을 한 번에
G2B_BASE = "https://apis.data.go.kr/1230000/as/ScsbidInfoService"
GITHUB_API = "https://api.github.com"
USER_AGENT = "invest-radar-bot/" + VERSION

COLOR = {"danger": 0xE5484D, "good": 0x30A46C, "info": 0x8B8D98,
         "g2b": 0x3E63DD, "event": 0xF5A524, "system": 0x6E56CF,
         "sell": 0xF2A93B, "brief": 0x6EA8FF}
EMOJI = {"danger": "🚨", "good": "📈", "info": "📄", "g2b": "🏛️", "event": "📅"}
G2B_KIND = {"Servc": "용역", "Thng": "물품", "Cnstwk": "공사", "Frgcpt": "외자"}
LABEL = {"dart": "DART 공시", "g2b": "나라장터", "github": "대시보드 업로드", "market": "시세"}

FAIL_WARN_MINUTES = 30      # 이 시간 넘게 계속 실패하면 디스코드로 경고
PENDING_MAX = 60            # 전송 못 한 알림을 최대 몇 개까지 쌓아 둘지
LOG_MAX_BYTES = 1_000_000   # 로그 파일이 이 크기를 넘으면 새 파일로

# 저장소에 올리는 파일 (--setup-github)
SETUP_FILES = ["README.md", "config.json", "monitor.py", "watchdog.py", ".gitignore",
               "docs/index.html", "docs/data.json",
               "termux/install.sh", "termux/radar.sh",
               ".github/workflows/watchdog.yml"]

DEFAULT_SCHEDULE = {
    "fast_hours": [7, 22], "fast_weekdays_only": True,
    "dart_fast_seconds": 60, "dart_slow_seconds": 600,
    "g2b_fast_seconds": 600, "g2b_slow_seconds": 1800,
    "upload_min_seconds": 60, "alive_minutes": 20, "config_sync_minutes": 10,
    "dart_unheld_every": 3,
}
ALERT_LEVELS = {"all": {"danger", "good", "info"}, "keywords": {"danger", "good"}, "none": set()}


STOCK_TYPES = ("stock", "etf", "us", "cn")   # stock: 국내 상장사(DART 공시 확인) / etf: 국내 ETF / us: 미국 주식 / cn: 중국·홍콩 주식 (시세만)


def is_dart(c):
    return c.get("type", "stock") == "stock"


def is_held(c):
    """config 의 종목이 보유 종목인지. held 가 없으면 보유로 봅니다 (예전 설정 호환)."""
    return bool(c.get("held", True))


def held_word(held):
    return "보유" if held else "미보유"

_log_to_file = False


def now():
    return datetime.now(KST)


def log(msg):
    line = f"[{now():%m-%d %H:%M:%S}] {msg}"
    print(line, flush=True)
    if not _log_to_file:
        return
    try:
        os.makedirs(os.path.dirname(LOG_PATH), exist_ok=True)
        if os.path.exists(LOG_PATH) and os.path.getsize(LOG_PATH) > LOG_MAX_BYTES:
            os.replace(LOG_PATH, LOG_PATH + ".1")
        with open(LOG_PATH, "a", encoding="utf-8") as f:
            f.write(line + "\n")
    except OSError:
        pass


# ---------------------------------------------------------------- 파일 입출력
def load_json(path, default=None):
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except FileNotFoundError:
        return default
    except json.JSONDecodeError as e:
        if path == CONFIG_PATH:
            sys.exit(f"config.json 형식 오류: {e} (쉼표나 따옴표를 확인하세요)")
        log(f"{os.path.basename(path)} 를 읽지 못해 새로 시작합니다: {e}")
        return default


def dumps(obj):
    return json.dumps(obj, ensure_ascii=False, indent=1) + "\n"


def save_text(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        f.write(text)
    os.replace(tmp, path)


def load_dotenv():
    """.env 파일(KEY=VALUE)을 읽어 환경변수로 씁니다."""
    if not os.path.exists(ENV_PATH):
        return
    with open(ENV_PATH, encoding="utf-8") as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#") or "=" not in line:
                continue
            k, v = line.split("=", 1)
            os.environ.setdefault(k.strip(), v.strip().strip('"').strip("'"))


def validate_config(cfg):
    if not isinstance(cfg, dict):
        return "최상위가 { } 가 아님"
    comps = cfg.get("dart", {}).get("companies", [])
    if not isinstance(comps, list):
        return "dart.companies 가 목록이 아님"
    for c in comps:
        if not isinstance(c, dict) or c.get("type", "stock") not in STOCK_TYPES:
            return f"종목 항목 오류 (type 은 stock / etf / us / cn): {c}"
        code = str(c.get("stock_code", ""))
        if c.get("type", "stock") in ("stock", "etf") and not (len(code) == 6 and code.isalnum()):
            return f"국내 종목코드는 6자리여야 해요: {c}"
        if c.get("type") == "us" and (not code or " " in code):
            return f"미국 주식은 stock_code 에 티커를 적어요 (예: NVDA.O): {c}"
        if c.get("type") == "cn" and not is_cn(code):
            return f"중국·홍콩 주식은 stock_code 를 0700.HK · 600519.SS · 300750.SZ 처럼 적어요: {c}"
        if "held" in c and not isinstance(c["held"], bool):
            return f"held 는 true 또는 false 로 적어야 해요: {c}"
        if "buy_price" in c and (isinstance(c["buy_price"], bool) or not isinstance(c["buy_price"], (int, float))
                                 or c["buy_price"] < 0):
            return f"buy_price(평단가)는 숫자로 적어요 (따옴표·쉼표 없이, 예: 340000): {c}"
    for k in ("alert_held", "alert_unheld"):
        if k in cfg.get("dart", {}) and cfg["dart"][k] not in ALERT_LEVELS:
            return f"dart.{k} 는 all / keywords / none 중 하나여야 해요: {cfg['dart'][k]}"
    mk = cfg.get("market", {})
    if not isinstance(mk, dict) or not isinstance(mk.get("indices", []), list):
        return "market.indices 가 목록이 아님"
    kk = cfg.get("kakao", {})
    if not isinstance(kk, dict) or kk.get("send", "alerts") not in KAKAO_SEND:
        return f"kakao.send 는 {' / '.join(KAKAO_SEND)} 중 하나여야 해요: {kk.get('send') if isinstance(kk, dict) else kk}"
    if mk.get("news_alert", "keywords") not in ("keywords", "none"):
        return f"market.news_alert 는 keywords / none 중 하나여야 해요: {mk.get('news_alert')}"
    for ix in mk.get("indices", []):
        if not isinstance(ix, dict) or not (ix.get("code") or ix.get("symbol")) or not ix.get("name"):
            return f"market.indices 항목에는 name 과 symbol 이 있어야 해요: {ix}"
        if ix.get("kind", "world_index") not in MARKET_KINDS:
            return f"market.indices 의 kind 는 {', '.join(MARKET_KINDS)} 중 하나여야 해요: {ix}"
        if ix.get("kind") == "marketindex" and not ix.get("category"):
            return f"환율·원자재(marketindex)에는 category 가 있어야 해요: {ix}"
    evs = cfg.get("events", [])
    if not isinstance(evs, list) or not all(isinstance(e, dict) and e.get("name") and e.get("start") for e in evs):
        return "events 는 name 과 start(YYYY-MM-DD)가 있는 일정 목록이에요"
    for e in evs:
        if "remind" in e and not (isinstance(e["remind"], list) and all(type(x) is int and x >= 0 for x in e["remind"])):
            return f"events 의 remind 는 며칠 전에 알릴지 적은 숫자 목록이에요 (예: [1, 0]): {e['name']}"
    sg = cfg.get("signals", {})
    if not isinstance(sg, dict):
        return "signals 가 { } 가 아님"
    for k, v in sg.items():
        if k in DEFAULT_SIGNALS and type(DEFAULT_SIGNALS[k]) in (int, float) and (
                isinstance(v, bool) or not isinstance(v, (int, float))):
            return f"signals.{k} 는 숫자로 적어요: {v}"
    ds = cfg.get("discover", {})
    if not isinstance(ds, dict):
        return "discover 가 { } 가 아님"
    if "queries" in ds and (not isinstance(ds["queries"], list) or not all(isinstance(q, str) and q.strip() for q in ds["queries"])):
        return "discover.queries 는 검색어 목록이에요 (예: [\"특징주\", \"주가 급등\"])"
    if "always" in ds and (not isinstance(ds["always"], list) or not all(isinstance(q, str) for q in ds["always"])):
        return "discover.always 는 검색어 목록이에요 (예: [\"특징주\"])"
    for k in ("every_minutes", "night_minutes", "per_tick", "max_candidates", "show", "dart_seconds", "dart_slow_seconds"):
        if k in ds and (isinstance(ds[k], bool) or not isinstance(ds[k], (int, float)) or ds[k] <= 0):
            return f"discover.{k} 는 0보다 큰 숫자로 적어요: {ds[k]}"
    cn = cfg.get("china", {})
    if not isinstance(cn, dict):
        return "china 가 { } 가 아님"
    if "queries" in cn and (not isinstance(cn["queries"], list) or not all(isinstance(q, str) and q.strip() for q in cn["queries"])):
        return "china.queries 는 검색어 목록이에요 (예: [\"중국 증시\", \"미중 갈등\"])"
    for k in ("every_minutes", "night_minutes", "per_tick", "show"):
        if k in cn and (isinstance(cn[k], bool) or not isinstance(cn[k], (int, float)) or cn[k] <= 0):
            return f"china.{k} 는 0보다 큰 숫자로 적어요: {cn[k]}"
    for ev in cfg.get("events", []):
        try:
            date.fromisoformat(ev["start"])
        except (KeyError, ValueError, TypeError):
            return f"일정 날짜 오류: {ev}"
    return ""


# ---------------------------------------------------------------- 네트워크
def http_get(url, params=None, timeout=25, raw=False):
    if params:
        url = url + ("&" if "?" in url else "?") + urllib.parse.urlencode(params)
    req = urllib.request.Request(url, headers={"User-Agent": USER_AGENT, "Accept": "*/*"})
    with urllib.request.urlopen(req, timeout=timeout) as r:
        body = r.read()
    return body if raw else body.decode("utf-8", errors="replace")


def discord_post(webhook, payload):
    body = json.dumps(payload, ensure_ascii=False).encode("utf-8")
    for attempt in range(4):
        req = urllib.request.Request(
            webhook, data=body, method="POST",
            headers={"Content-Type": "application/json", "User-Agent": USER_AGENT})
        try:
            with urllib.request.urlopen(req, timeout=20):
                return
        except urllib.error.HTTPError as e:
            if e.code == 429 and attempt < 3:
                try:
                    wait = float(json.loads(e.read() or b"{}").get("retry_after", 2))
                except ValueError:
                    wait = 2
                time.sleep(min(wait, 15) + 0.5)
                continue
            detail = e.read()[:300].decode("utf-8", "replace")
            raise RuntimeError(f"디스코드 전송 실패 HTTP {e.code}: {detail}")


def github_request(method, url, token, body=None, timeout=25):
    """(상태코드, JSON) 을 돌려줍니다. 네트워크 오류는 예외로 올립니다."""
    data = json.dumps(body).encode("utf-8") if body is not None else None
    req = urllib.request.Request(url, data=data, method=method, headers={
        "Authorization": f"Bearer {token}", "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28", "User-Agent": USER_AGENT,
        "Content-Type": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            raw = r.read()
            return r.status, (json.loads(raw) if raw else {})
    except urllib.error.HTTPError as e:
        raw = e.read()
        try:
            return e.code, json.loads(raw)
        except ValueError:
            return e.code, {"message": raw[:200].decode("utf-8", "replace")}


class GitHub:
    """저장소 파일 읽기/쓰기 (Contents API). git 설치가 필요 없습니다."""

    def __init__(self, token, repo):
        self.token = token
        self.repo = repo.strip().strip("/")
        self.sha = {}

    def _url(self, path):
        return f"{GITHUB_API}/repos/{self.repo}/contents/{urllib.parse.quote(path)}"

    def check(self):
        code, obj = github_request("GET", f"{GITHUB_API}/repos/{self.repo}", self.token)
        if code == 200:
            return ""
        if code in (401, 403):
            return f"토큰이 거부됐어요 (HTTP {code}). 토큰 값과 권한을 확인하세요."
        if code == 404:
            return "저장소를 찾지 못했어요. '아이디/저장소이름' 이 맞는지, 토큰에 이 저장소 권한을 줬는지 확인하세요."
        return f"GitHub 오류 HTTP {code}: {obj.get('message')}"

    def get(self, path):
        code, obj = github_request("GET", self._url(path), self.token)
        if code == 404:
            self.sha.pop(path, None)
            return None
        if code != 200:
            raise RuntimeError(f"GitHub 읽기 실패 {path} HTTP {code}: {obj.get('message')}")
        self.sha[path] = obj.get("sha")
        return base64.b64decode(obj.get("content", "")).decode("utf-8")

    def put(self, path, text, message):
        body = {"message": message, "content": base64.b64encode(text.encode("utf-8")).decode("ascii")}
        for attempt in range(2):
            if path not in self.sha:
                try:
                    self.get(path)
                except RuntimeError:
                    pass
            if self.sha.get(path):
                body["sha"] = self.sha[path]
            else:
                body.pop("sha", None)
            code, obj = github_request("PUT", self._url(path), self.token, body)
            if code in (200, 201):
                self.sha[path] = obj.get("content", {}).get("sha")
                return
            if code in (409, 422) and attempt == 0:  # 파일이 그사이 바뀜 → sha 새로 받아 재시도
                self.sha.pop(path, None)
                continue
            raise RuntimeError(f"GitHub 업로드 실패 {path} HTTP {code}: {obj.get('message')}")

    def blob(self, text):
        """파일 내용만 먼저 올리고 그 번호(sha)를 받아요. publish_branch 에 {"sha": 번호} 로 넘기면 다시 올리지 않아요."""
        code, obj = github_request("POST", f"{GITHUB_API}/repos/{self.repo}/git/blobs", self.token,
                                   {"content": text, "encoding": "utf-8"})
        if code != 201:
            raise RuntimeError(f"GitHub 파일 올리기 실패 HTTP {code}: {obj.get('message')}")
        return obj["sha"]

    def publish_branch(self, branch, files, message):
        """files 만 담은 '기록 없는' 커밋 하나로 branch 를 덮어씁니다.
        시세처럼 자주 바뀌는 파일용: 저장소 기록이 쌓이지 않고, main 이 아니라 Pages 재배포도 일어나지 않아요."""
        api = f"{GITHUB_API}/repos/{self.repo}/git"
        tree = [dict({"path": p, "mode": "100644", "type": "blob"}, **(t if isinstance(t, dict) else {"content": t}))
                for p, t in files.items()]
        code, obj = github_request("POST", f"{api}/trees", self.token, {"tree": tree})
        if code != 201:
            raise RuntimeError(f"GitHub 트리 생성 실패 HTTP {code}: {obj.get('message')}")
        code, obj = github_request("POST", f"{api}/commits", self.token,
                                   {"message": message, "tree": obj["sha"], "parents": []})
        if code != 201:
            raise RuntimeError(f"GitHub 커밋 생성 실패 HTTP {code}: {obj.get('message')}")
        sha = obj["sha"]
        code, obj = github_request("PATCH", f"{api}/refs/heads/{branch}", self.token, {"sha": sha, "force": True})
        if code == 200:
            return
        if code in (404, 422):  # 브랜치가 아직 없음 → 새로 만들기
            code, obj = github_request("POST", f"{api}/refs", self.token,
                                       {"ref": f"refs/heads/{branch}", "sha": sha})
            if code == 201:
                return
        raise RuntimeError(f"GitHub 브랜치 갱신 실패 {branch} HTTP {code}: {obj.get('message')}")

    def delete(self, path, message):
        """파일이 있으면 지웁니다. 지웠으면 True, 원래 없으면 False."""
        if self.get(path) is None:
            return False
        code, obj = github_request("DELETE", self._url(path), self.token,
                                   {"message": message, "sha": self.sha[path]})
        if code != 200:
            raise RuntimeError(f"GitHub 삭제 실패 {path} HTTP {code}: {obj.get('message')}")
        self.sha.pop(path, None)
        return True


# ---------------------------------------------------------------- DART
# 공급계약 '해지'는 악재, 거래정지 '해제'·결정 '철회'는 악재·호재로 보지 않아요
_DART_CANCEL = re.compile(r"(단일판매|공급계약|기술이전|라이선스).{0,8}해지")
_DART_UNDO = re.compile(r"해제|취소|철회|신탁계약\s*해지")


def dart_special(name):
    """제목 뒤에 붙은 말로 뜻이 뒤집히는 공시 → 'danger' / 'info' / None(평소 기준대로)"""
    if _DART_CANCEL.search(name):
        return "danger"
    if _DART_UNDO.search(name) and "취소소송" not in name and "상장폐지" not in name:
        return "info"
    return None


_DART_SIDE = re.compile(r"정정|첨부추가|종속회사|자회사")      # 전에 낸 공시를 고친 것, 자회사의 일은 이 회사의 새 호재·악재로 치지 않아요


def parse_flow(obj):
    """네이버 종목 수급 → {날짜: [개인, 외국인, 기관 순매수(주), 종가, 거래량]}"""
    rows = obj if isinstance(obj, list) else (obj or {}).get("dealTrendInfos") or []
    out = {}
    for x in rows:
        d = re.sub(r"\D", "", str((x or {}).get("bizdate") or ""))
        v = [_n(x.get(k)) for k in ("individualPureBuyQuant", "foreignerPureBuyQuant", "organPureBuyQuant", "closePrice", "accumulatedTradingVolume")]
        if len(d) == 8 and v[3] and (v[1] is not None or v[2] is not None):
            out[d] = [None if a is None else int(a) for a in v]
    return out


def dart_fix(items):
    """예전 기준으로 저장된 공시도 지금 기준으로 읽어요"""
    return [dict(x, level="info") if x.get("level") != "info" and _DART_SIDE.search(x.get("title") or "") else x for x in items or []]


def classify_report(name, dcfg):
    if _DART_SIDE.search(name):
        return "info"
    sp = dart_special(name)
    if sp:
        return sp
    for kw in dcfg.get("danger_keywords", []):
        if kw in name:
            return "danger"
    for kw in dcfg.get("good_keywords", []):
        if kw in name:
            return "good"
    return "info"


def resolve_corp_codes(dcfg, state, key):
    """종목코드(6자리) → DART 고유번호(8자리). 한 번 찾으면 기억해 둡니다."""
    companies = [c for c in dcfg.get("companies", []) if is_dart(c)]
    cache = state.setdefault("corp_codes", {})
    missing = {c["stock_code"] for c in companies
               if not c.get("corp_code") and c.get("stock_code") not in cache}
    if missing:
        log(f"DART 고유번호 목록 내려받는 중 (처음 1회 또는 종목 추가 시): {sorted(missing)}")
        raw = http_get(DART_CORP_URL, {"crtfc_key": key}, timeout=120, raw=True)
        try:
            zf = zipfile.ZipFile(io.BytesIO(raw))
        except zipfile.BadZipFile:
            raise RuntimeError("DART 고유번호 다운로드 실패: " + raw[:300].decode("utf-8", "replace"))
        with zf.open(zf.namelist()[0]) as fp:
            for _, el in ET.iterparse(fp):
                if el.tag != "list":
                    continue
                sc = (el.findtext("stock_code") or "").strip()
                if sc in missing:
                    cache[sc] = (el.findtext("corp_code") or "").strip()
                el.clear()
        for sc in missing:
            cache.setdefault(sc, "")  # 못 찾은 코드는 빈 값으로 기억 (config 를 고치면 다시 찾음)
    out, problems = [], []
    for c in companies:
        code = c.get("corp_code") or cache.get(c.get("stock_code"))
        if code:
            out.append({**c, "corp_code": code})
        else:
            problems.append(f"{c.get('name')}({c.get('stock_code')})")
    return out, problems, bool(missing)


class RateLimited(RuntimeError):
    pass


def fetch_dart(cfg, state, key, include_unheld=True):
    dcfg = cfg.get("dart", {})
    companies, problems, cache_changed = resolve_corp_codes(dcfg, state, key)
    if not include_unheld:
        companies = [c for c in companies if is_held(c)]
    end = now().date()
    bgn = end - timedelta(days=int(dcfg.get("lookback_days", 3)))
    items = []
    for c in companies:
        params = {"crtfc_key": key, "corp_code": c["corp_code"],
                  "bgn_de": bgn.strftime("%Y%m%d"), "end_de": end.strftime("%Y%m%d"),
                  "sort": "date", "sort_mth": "desc", "page_count": 100}
        data = json.loads(http_get(DART_LIST_URL, params))
        status = data.get("status")
        if status == "013":  # 조회된 데이터 없음
            continue
        if status == "020":
            raise RateLimited(f"DART 하루 호출 한도 초과 (020): {data.get('message')}")
        if status != "000":
            raise RuntimeError(f"DART 오류 {status}: {data.get('message')}")
        for it in data.get("list", []):
            name = " ".join((it.get("report_nm") or "").split())
            rd = it.get("rcept_dt", "")
            items.append({
                "id": it["rcept_no"],
                "corp": c.get("name") or it.get("corp_name"),
                "stock_code": c.get("stock_code"),
                "title": name,
                "date": f"{rd[:4]}-{rd[4:6]}-{rd[6:8]}" if len(rd) == 8 else rd,
                "filer": it.get("flr_nm", ""),
                "url": DART_VIEW_URL + it["rcept_no"],
                "level": classify_report(name, dcfg),
                "held": is_held(c),
            })
        time.sleep(0.12)
    return items, problems, cache_changed, [c["stock_code"] for c in companies]


# 시장 전체 공시에서 발굴할 때 쓰는 분류 (강한 것은 무겁게). 배당 결정은 연말에 많아 가볍게.
DART_ALL_STRONG_GOOD = ["단일판매", "공급계약", "수주", "자기주식취득", "자기주식 취득", "주식소각", "무상증자", "기술이전",
                        "우선협상"]
DART_ALL_STRONG_BAD = ["유상증자", "전환사채", "신주인수권부사채", "교환사채", "감자결정", "불성실공시", "관리종목", "거래정지",
                       "매매거래정지", "상장폐지", "상장적격성", "횡령", "배임", "회생절차", "부도", "영업정지", "최대주주변경"]


def dart_all_level(name, dcfg):
    """시장 전체 공시 제목 → (danger/good/info, 강한가)"""
    sp = dart_special(name)
    if sp:
        return sp, sp == "danger"
    if re.search(r"만기\s?전\s?(사채)?\s?취득|자기\s?(전환|교환|신주인수권부)?사채|사채.{0,24}소각", name):
        return "info", False                     # 회사가 자기 사채를 되사거나 없애는 것: 새로 찍는 게 아니에요
    if any(k in name for k in DART_ALL_STRONG_BAD):
        return "danger", True
    if any(k in name for k in DART_ALL_STRONG_GOOD):
        return "good", True
    lv = classify_report(name, dcfg)
    return lv, False


def fetch_dart_all(key, day, seen, max_pages=3):
    """오늘 올라온 시장 전체 공시 (최신순). 처음 보는 것만 돌려줘요. 한 쪽이 다 새것이면 다음 쪽도."""
    out = []
    for page in range(1, max_pages + 1):
        data = json.loads(http_get(DART_LIST_URL, {"crtfc_key": key, "bgn_de": day, "end_de": day, "sort": "date",
                                                   "sort_mth": "desc", "page_no": page, "page_count": 100}))
        status = data.get("status")
        if status == "013":
            break
        if status == "020":
            raise RateLimited(f"DART 하루 호출 한도 초과 (020): {data.get('message')}")
        if status != "000":
            raise RuntimeError(f"DART 오류 {status}: {data.get('message')}")
        rows = data.get("list", [])
        new = [r for r in rows if r.get("rcept_no") and r["rcept_no"] not in seen]
        out += new
        if len(new) < len(rows) or page >= int(data.get("total_page") or 1):
            break
        time.sleep(0.12)
    return out


# ---------------------------------------------------------------- 나라장터
def _g2b_items(text):
    t = text.strip()
    if t.startswith("<"):
        try:
            root = ET.fromstring(t)
        except ET.ParseError:
            raise RuntimeError("나라장터 응답 해석 실패: " + t[:200])
        msg = (root.findtext(".//returnAuthMsg") or root.findtext(".//resultMsg")
               or root.findtext(".//errMsg") or t[:200])
        code = root.findtext(".//returnReasonCode") or root.findtext(".//resultCode") or ""
        raise RuntimeError(f"나라장터 오류 {code}: {msg}")
    try:
        data = json.loads(t)
    except json.JSONDecodeError:
        raise RuntimeError("나라장터 응답 해석 실패: " + t[:200])
    resp = data.get("response", data)
    header = resp.get("header", {})
    code = str(header.get("resultCode", "00"))
    if code not in ("00", "0", "000"):
        raise RuntimeError(f"나라장터 오류 {code}: {header.get('resultMsg')}")
    body = resp.get("body", {}) or {}
    items = body.get("items") or []
    if isinstance(items, dict):
        items = items.get("item") or []
    if isinstance(items, dict):
        items = [items]
    try:
        total = int(body.get("totalCount") or 0)
    except (TypeError, ValueError):
        total = len(items)
    return items, total


def _won(v):
    try:
        n = float(str(v).replace(",", ""))
    except ValueError:
        return ""
    if n >= 1e8:
        return f"{n / 1e8:,.1f}억원"
    if n >= 1e4:
        return f"{n / 1e4:,.0f}만원"
    return f"{n:,.0f}원"


def _parse_corp(info):
    """opengCorpInfo 예: '업체명^사업자번호^대표자^투찰금액^투찰률'"""
    if not info:
        return ""
    parts = str(info).split("|")[0].split("^")
    name = parts[0].strip()
    extra = []
    if len(parts) > 3 and _won(parts[3]):
        extra.append(_won(parts[3]))
    if len(parts) > 4 and parts[4].strip():
        extra.append(f"{parts[4].strip()}%")
    return name + (f" ({', '.join(extra)})" if extra else "")


def g2b_error(e):
    """나라장터 오류를 쉬운 말로"""
    t = str(e)
    if isinstance(e, TimeoutError) or "timed out" in t:
        return "공공데이터포털 서버의 응답이 늦어요"
    if isinstance(e, urllib.error.HTTPError):
        return f"공공데이터포털 서버 오류예요 (HTTP {e.code})" if e.code >= 500 else f"공공데이터포털이 요청을 거절했어요 (HTTP {e.code})"
    if isinstance(e, (urllib.error.URLError, ConnectionError)):
        return "공공데이터포털에 연결하지 못했어요"
    return _trim(t, 200)


def _g2b_match(items, kind, company_kw, title_kw):
    found = []
    for it in items:
        title = str(it.get("bidNtceNm") or "")
        blob = " ".join(str(v) for v in it.values() if isinstance(v, (str, int, float)))
        hits = [k for k in company_kw if k and k in blob]
        plain = re.sub(r"소방|국방", "□□", title).lower()       # '소방공사' 가 '방공' 으로 잡히지 않게
        hits += [k for k in title_kw if k and (k.lower() in plain or (len(k) > 2 and k.lower() in title.lower()))]
        if not hits:
            continue
        uid = "-".join(str(it.get(k) or "") for k in ("bidNtceNo", "bidNtceOrd", "bidClsfcNo", "rbidNo"))
        found.append({
            "id": uid, "kind": kind, "title": title,
            "notice_no": f"{it.get('bidNtceNo', '')}-{it.get('bidNtceOrd', '')}".strip("-"),
            "agency": it.get("dminsttNm") or it.get("ntceInsttNm") or "",
            "opened_at": str(it.get("opengDt") or it.get("rlOpengDt") or ""),
            "status": it.get("progrsDivCdNm") or "",
            "participants": str(it.get("prtcptCnum") or ""),
            "top": _parse_corp(it.get("opengCorpInfo")),
            "matched": sorted(set(hits)),
            "url": "https://www.g2b.go.kr",
        })
    return found


def _g2b_span(op, key, div, bgn, end, until, depth=0):
    """한 기간의 개찰결과. 응답이 늦으면 기간을 반으로 나눠 조금씩 다시 받아요 (최대 세 번 나눔)"""
    out, page, rows = [], 1, 999 if depth == 0 else 300
    try:
        while True:
            params = {"serviceKey": key, "pageNo": page, "numOfRows": rows, "type": "json", "inqryDiv": div,
                      "inqryBgnDt": bgn.strftime("%Y%m%d%H%M"), "inqryEndDt": end.strftime("%Y%m%d%H%M")}
            items, total = _g2b_items(http_get(f"{G2B_BASE}/{op}", params, timeout=40))
            out += items
            if page * rows >= total or not items:
                return out
            page += 1
            time.sleep(0.3)
    except (TimeoutError, urllib.error.URLError, ConnectionError) as e:
        if isinstance(e, urllib.error.HTTPError) and e.code < 500:
            raise
        if depth >= 3 or time.time() > until:
            raise
        time.sleep(2 * (depth + 1))
        if end - bgn <= timedelta(minutes=30):
            return _g2b_span(op, key, div, bgn, end, until, depth + 1)
        mid = bgn + (end - bgn) / 2
        return (_g2b_span(op, key, div, bgn, mid, until, depth + 1)
                + _g2b_span(op, key, div, mid, end, until, depth + 1))


def fetch_g2b(cfg, key, hours=None):
    """개찰결과에서 우리 회사·관심 낱말이 나오는 것 → (찾은 것, 실패한 업무 이유들). 업무(용역·물품)별로 따로 받아서 하나가 막혀도 나머지는 살려요."""
    gcfg = cfg.get("g2b", {})
    key = urllib.parse.unquote(key)  # Encoding/Decoding 키 둘 다 동작
    end = now()
    bgn = end - timedelta(hours=min(float(hours or gcfg.get("lookback_hours", 3)), 160))     # 한 번에 7일까지만 조회돼요
    found, fails = [], []
    for op in gcfg.get("operations", ["getOpengResultListInfoServc", "getOpengResultListInfoThng"]):
        kind = next((v for k, v in G2B_KIND.items() if op.endswith(k)), "")
        try:
            items = _g2b_span(op, key, str(gcfg.get("inqry_div", "2")), bgn, end, time.time() + 150)
        except Exception as e:  # noqa: BLE001
            fails.append((kind, e))
            continue
        found += _g2b_match(items, kind, gcfg.get("company_keywords", []), gcfg.get("title_keywords", []))
    if fails and len(fails) == len(gcfg.get("operations", [1, 2])):
        raise fails[0][1]
    return found, fails


# ---------------------------------------------------------------- 일정
def due_reminders(cfg, state):
    t = now()
    if t.hour < int(cfg.get("event_remind_hour", 8)):
        return []
    today = t.date()
    sent = state.setdefault("event_sent", [])
    out = []
    for ev in cfg.get("events", []):
        try:
            start = date.fromisoformat(ev["start"])
        except (KeyError, ValueError, TypeError):
            continue
        if ev.get("status") == "done":
            continue
        for d in ev.get("remind", cfg.get("event_remind_days", [7, 1, 0])):
            if today == start - timedelta(days=int(d)):
                k = f"{ev.get('name')}|{ev['start']}|{d}"
                if k not in sent:
                    sent.append(k)
                    out.append((ev, int(d)))
    state["event_sent"] = sent[-500:]
    return out


# ---------------------------------------------------------------- 디스코드 메시지
def _trim(s, n):
    s = str(s or "")
    return s if len(s) <= n else s[: n - 1] + "…"


def embed_dart(it):
    held = it.get("held", True)
    return {
        "title": _trim(f"{EMOJI[it['level']]} [{it['corp']} · {held_word(held)}] {it['title']}", 256),
        "url": it["url"], "color": COLOR[it["level"]],
        "fields": [{"name": "제출인", "value": _trim(it.get("filer") or "-", 100), "inline": True},
                   {"name": "접수일", "value": it.get("date") or "-", "inline": True}],
        "footer": {"text": "DART 전자공시 · " + ("보유 종목" if held else "미보유 관심 종목")},
    }


def count_held(cfg, dart_only=False):
    comps = [c for c in cfg.get("dart", {}).get("companies", []) if is_dart(c) or not dart_only]
    h = sum(1 for c in comps if is_held(c))
    return h, len(comps) - h


def config_diff(old, new):
    """종목 추가·삭제·보유 변경을 사람이 읽을 문장으로."""
    o = {c["stock_code"]: c for c in old.get("dart", {}).get("companies", [])}
    n = {c["stock_code"]: c for c in new.get("dart", {}).get("companies", [])}
    lines = []
    for code, c in n.items():
        if code not in o:
            lines.append(f"➕ 추가: {c.get('name')} ({held_word(is_held(c))})")
        elif is_held(o[code]) != is_held(c):
            lines.append(f"🔁 {c.get('name')}: {held_word(is_held(o[code]))} → {held_word(is_held(c))}")
        a, b = (o.get(code) or {}).get("buy_price") or 0, c.get("buy_price") or 0
        if a != b and is_held(c):
            lines.append(f"💰 {c.get('name')} 평단가: " + (f"{a:,} → {b:,}" if a and b else f"{b:,}" if b else "지움"))
    for code, c in o.items():
        if code not in n:
            lines.append(f"➖ 삭제: {c.get('name')}")
    return lines


def embed_g2b(it):
    fields = [{"name": "수요기관", "value": _trim(it.get("agency") or "-", 100), "inline": True},
              {"name": "개찰일시", "value": it.get("opened_at") or "-", "inline": True}]
    if it.get("top"):
        fields.append({"name": "1순위", "value": _trim(it["top"], 200), "inline": False})
    if it.get("status"):
        fields.append({"name": "진행", "value": it["status"], "inline": True})
    fields.append({"name": "공고번호", "value": it.get("notice_no") or "-", "inline": True})
    return {
        "title": _trim(f"{EMOJI['g2b']} [개찰 {it.get('kind', '')}] {it['title']}", 256),
        "url": it["url"], "color": COLOR["g2b"],
        "description": "키워드: " + ", ".join(it.get("matched", [])),
        "fields": fields, "footer": {"text": "나라장터 개찰결과"},
    }


def embed_event(ev, d):
    when = "오늘 시작" if d == 0 else f"D-{d}"
    end = ev.get("end") or ev["start"]
    period = (ev["start"] if end == ev["start"] else f"{ev['start']} ~ {end}") + (f" {ev['time']}" if ev.get("time") else "")
    if ev.get("tbd"):
        period += " (예상일이라 바뀔 수 있어요)"
    desc = period + (f" · {ev['place']}" if ev.get("place") else "")
    if ev.get("note"):
        desc += f"\n{ev['note']}"
    e = {"title": _trim(f"{EMOJI['event']} {when} · {ev.get('name')}", 256),
         "color": COLOR["event"], "description": _trim(desc, 2000), "footer": {"text": "일정 알림"}}
    if str(ev.get("url", "")).startswith("http"):
        e["url"] = ev["url"]
    return e


def system_embed(title, desc):
    return {"title": _trim(title, 256), "description": _trim(desc, 3500),
            "color": COLOR["system"], "footer": {"text": "투자 레이더 봇"}}


def _embed_len(e):
    n = len(str(e.get("title", ""))) + len(str(e.get("description", ""))) + len(str((e.get("footer") or {}).get("text", "")))
    return n + sum(len(str(f.get("name", ""))) + len(str(f.get("value", ""))) for f in e.get("fields") or [])


def _chunks(embeds, limit=5500):
    """디스코드 한 메시지: 임베드 10개, 글자 합 6000자까지"""
    out, cur, size = [], [], 0
    for e in embeds:
        n = _embed_len(e)
        if cur and (len(cur) >= 10 or size + n > limit):
            out.append(cur)
            cur, size = [], 0
        cur.append(e)
        size += n
    if cur:
        out.append(cur)
    return out


def send_embeds(webhook, cfg, embeds, content="", dry_run=False):
    """10개(글자 합 6000자)씩 나눠 보냅니다. 보낸 개수를 돌려주고, 실패하면 예외(보낸 개수 포함)."""
    dc = cfg.get("discord", {})
    sent = 0
    for i, chunk in enumerate(_chunks(embeds)):
        payload = {"username": dc.get("username", "투자 레이더"),
                   "embeds": [{k: v for k, v in e.items() if k != "kakao"} for e in chunk]}
        if content and i == 0:
            payload["content"] = content
            payload["allowed_mentions"] = {"parse": ["everyone", "roles", "users"]}
        if dry_run or not webhook:
            print(json.dumps(payload, ensure_ascii=False, indent=1))
        else:
            try:
                discord_post(webhook, payload)
            except Exception as e:  # noqa: BLE001
                e.sent = sent
                raise
            time.sleep(1.1)
        sent += len(chunk)
    return sent


# ---------------------------------------------------------------- 카카오톡 (나에게 보내기)
# 카카오 디벨로퍼스 앱의 REST API 키로 '나와의 채팅'에 알림을 남겨요. 키·토큰은 휴대폰 .env / state 에만 있어요.
class KakaoAuthError(RuntimeError):
    """다시 연결(radar kakao)해야 하는 오류"""


def _plain(text):
    text = re.sub(r"\[([^\]]+)\]\((https?://[^)]+)\)", r"\1", str(text or ""))
    return re.sub(r"[*`_]{1,2}", "", text).strip()


def dashboard_url(repo):
    if repo and "/" in repo:
        owner, name = repo.split("/", 1)
        return f"https://{owner.lower()}.github.io/{name}/"
    return ""


def embed_to_kakao(e, dash, domains):
    if e.get("kakao"):
        url = str(e.get("url") or "")
        ok = url.startswith("https://") and any(url == d or url.startswith(d.rstrip("/") + "/") for d in domains)
        return {"text": _trim(_plain(e["kakao"]), 200), "url": url if ok else dash, "button": "원문 보기" if ok else "대시보드 열기"}
    lines = [_plain(e.get("title"))]
    if e.get("description"):
        lines.append(_plain(e["description"]))
    for f in (e.get("fields") or [])[:3]:
        lines.append(f"{_plain(f.get('name'))}: {_plain(f.get('value'))}")
    text = _trim("\n".join(x for x in lines if x), 200)
    url = str(e.get("url") or "")
    ok = url.startswith("https://") and any(url == d or url.startswith(d.rstrip("/") + "/") for d in domains)
    return {"text": text, "url": url if ok else dash, "button": "원문 보기" if ok else "대시보드 열기"}


def kakao_wanted(e, mode):
    """보낼 알림 고르기: all 전부 / alerts 시스템 메시지 빼고 / important 주의·호재·입찰만.
    몇 분마다 오는 짧은 점검(바뀐 게 없을 때)은 카카오톡으로 보내지 않아요."""
    if e.get("_quiet"):
        return False
    if mode == "all":
        return True
    if mode == "none":
        return False
    color = e.get("color")
    if mode == "important":
        return color in (COLOR["danger"], COLOR["good"], COLOR["g2b"], COLOR["sell"], COLOR["brief"])
    return color != COLOR["system"]


class Kakao:
    def __init__(self, rest_key, secret="", redirect=""):
        self.key, self.secret, self.redirect = rest_key, secret, redirect

    @staticmethod
    def linked():
        data = load_json(KAKAO_TOKEN_PATH, {}) or {}
        return bool(data.get("refresh_token")) and not data.get("broken")

    @staticmethod
    def mark_broken(reason):
        data = load_json(KAKAO_TOKEN_PATH, {}) or {}
        if data:
            data["broken"] = _trim(reason, 300)
            save_text(KAKAO_TOKEN_PATH, dumps(data))

    def _post(self, url, fields, token=None, timeout=20):
        body = urllib.parse.urlencode(fields).encode("utf-8")
        headers = {"Content-Type": "application/x-www-form-urlencoded;charset=utf-8", "User-Agent": USER_AGENT}
        if token:
            headers["Authorization"] = "Bearer " + token
        req = urllib.request.Request(url, data=body, method="POST", headers=headers)
        try:
            with urllib.request.urlopen(req, timeout=timeout) as r:
                return json.loads(r.read() or b"{}")
        except urllib.error.HTTPError as e:
            raw = e.read()[:400].decode("utf-8", "replace")
            try:
                info = json.loads(raw)
            except ValueError:
                info = {"msg": raw}
            err = RuntimeError(f"카카오 HTTP {e.code}: {info.get('error_description') or info.get('msg') or raw}")
            err.code, err.info = e.code, info
            raise err

    def auth_url(self):
        q = {"client_id": self.key, "redirect_uri": self.redirect, "response_type": "code", "scope": "talk_message"}
        return f"{KAKAO_AUTH}/authorize?" + urllib.parse.urlencode(q)

    def _save(self, tok, old=None):
        t = time.time()
        data = dict(old or {})
        data["access_token"] = tok["access_token"]
        data["expires_at"] = int(t + int(tok.get("expires_in", 21599)) - 120)
        if tok.get("refresh_token"):
            data["refresh_token"] = tok["refresh_token"]
            data["refresh_expires_at"] = int(t + int(tok.get("refresh_token_expires_in", 5183999)))
        save_text(KAKAO_TOKEN_PATH, dumps(data))
        return data

    def exchange(self, code):
        f = {"grant_type": "authorization_code", "client_id": self.key, "redirect_uri": self.redirect, "code": code}
        if self.secret:
            f["client_secret"] = self.secret
        return self._save(self._post(f"{KAKAO_AUTH}/token", f))

    def token(self, force=False):
        data = load_json(KAKAO_TOKEN_PATH, {}) or {}
        if not data.get("refresh_token"):
            raise KakaoAuthError("카카오 연결 정보가 없어요")
        if not force and data.get("access_token") and time.time() < data.get("expires_at", 0):
            return data["access_token"]
        f = {"grant_type": "refresh_token", "client_id": self.key, "refresh_token": data["refresh_token"]}
        if self.secret:
            f["client_secret"] = self.secret
        try:
            return self._save(self._post(f"{KAKAO_AUTH}/token", f), data)["access_token"]
        except RuntimeError as e:
            if getattr(e, "code", 0) in (400, 401):
                raise KakaoAuthError(f"카카오 로그인이 만료됐어요 ({e})") from e
            raise

    def send(self, text, url, button="대시보드 열기"):
        tpl = {"object_type": "text", "text": _trim(text, 200),
               "link": {"web_url": url, "mobile_web_url": url}, "button_title": button}
        fields = {"template_object": json.dumps(tpl, ensure_ascii=False)}
        try:
            return self._post(KAKAO_MEMO, fields, self.token())
        except RuntimeError as e:
            code = getattr(e, "code", 0)
            if code == 401:  # 액세스 토큰 만료 → 한 번 새로 받아서 다시
                return self._post(KAKAO_MEMO, fields, self.token(force=True))
            if code == 403 or (getattr(e, "info", {}) or {}).get("code") in (-3, -402):
                raise KakaoAuthError(f"메시지 전송 권한이 없어요. 동의항목(카카오톡 메시지 전송)을 확인하세요 ({e})") from e
            raise


# ---------------------------------------------------------------- 시세 (네이버 증권, 키 필요 없음)
# 국내 종목·지수 / 미국 지수 / 환율·유가·금·국채를 네이버 증권의 공개 JSON 에서 받아요.
# (Yahoo 는 2025년부터 브라우저가 아닌 프로그램 요청을 429 로 막아서 쓰지 않아요.)
NAVER_POLL = "https://polling.finance.naver.com/api/realtime"
NAVER_MI = "https://m.stock.naver.com/front-api/marketIndex"
NAVER_CHART = "https://api.stock.naver.com/chart"
NAVER_SISE = "https://api.finance.naver.com/siseJson.naver"
BROWSER_UA = ("Mozilla/5.0 (Linux; Android 13; SM-G981N) AppleWebKit/537.36 "
              "(KHTML, like Gecko) Chrome/126.0.0.0 Mobile Safari/537.36")
FLOW_BRANCH, FLOW_FILE = "flow", "flow.json"    # 외국인·기관·개인 수급 기록. 신호로 쓸 만한지 시험하려고 모아요
FIN_BRANCH, FIN_FILE = "fin", "fin.json"      # 재무 요약은 며칠에 한 번만 바뀌어서 따로 올려요
MARKET_BRANCH = "market"
MARKET_FILE = "market.json"
CHART_FILE = "charts.json"          # 종목·지수 봉차트 자료 (중계 서버가 막힌 인터넷에서 대시보드가 써요)
CHART_SECONDS, CHART_DAYS = 600, 750  # 장중 10분마다, 일봉은 약 3년치
MARKET_KINDS = ("kr_index", "world_index", "marketindex")
NEWS_RSS = "https://news.google.com/rss/search"
DEFAULT_NEWS_GOOD = ["급등", "상승", "신고가", "최고가", "호실적", "어닝 서프라이즈", "깜짝 실적", "목표가 상향", "목표주가 상향",
                     "수주", "계약 체결", "승인", "자사주 매입", "배당 인상", "증액", "상한가", "껑충", "훨훨", "치솟", "강세",
                     "급반등", "목표가↑", "흑자 전환", "흑자전환", "서프라이즈"]
DEFAULT_NEWS_BAD = ["급락", "하락", "신저가", "폭락", "소송", "리콜", "조사", "제재", "적자", "어닝 쇼크", "목표가 하향",
                    "목표주가 하향", "감원", "해고", "규제", "벌금", "배당 삭감", "하한가", "뚝", "털썩", "휘청", "약세",
                    "곤두박질", "목표가↓", "유상증자", "횡령", "배임", "상장폐지", "거래정지"]
DEFAULT_MARKET = {"enabled": True, "open_seconds": 120, "closed_minutes": 30, "history_hours": 6,
                  "news_minutes": 30, "news_types": ["stock", "etf", "us", "cn"], "news_alert": "keywords",
                  "news_alert_pct": 5, "news_alert_cooldown_hours": 3, "news_alert_daily_max": 4,
                  "intraday_minutes": 15, "upload_seconds": 120, "news_fetch": 30, "indices": []}
# 종목 발굴: 경제 뉴스 검색어를 돌아가며 받아(한 번에 per_tick 개) 아직 안 산 종목을 찾아요
DEFAULT_DISCOVER = {"enabled": True, "every_minutes": 2, "night_minutes": 15, "per_tick": 1, "when": "1d",
                    "always": ["특징주"],
                    "queries": ["주가 급등", "주가 급락", "수주 공급계약 주가", "목표주가 상향", "목표주가 하향",
                                "실적 발표 주가", "뉴욕증시 특징주", "미국 주식 급등", "미국 주식 급락", "공습 증시"],
                    "dart_all": True, "dart_seconds": 60, "dart_slow_seconds": 600,
                    "max_candidates": 14, "show": 5, "exclude": []}
# 중국 주요 뉴스: 중국 관련 검색어를 돌아가며 받아(4분마다 하나) 같은 소식은 묶고, 중요한 것만 골라 보여줘요
DEFAULT_CHINA = {"enabled": True, "every_minutes": 4, "night_minutes": 20, "per_tick": 1, "when": "1d",
                 "queries": ["중국 증시", "중국 경제", "중국 부양책", "미중 갈등", "중국 수출 통제", "중국 반도체",
                             "위안화 환율", "항셍지수", "상하이종합지수", "중국 관세", "중국 인민은행", "중국 수혜주"],
                 "show": 8}
# 들어가기/빠지기 점검: 장 시작 뒤 몇 분에 알릴지, 보유 종목 정리 검토 기준 (cn: 중국·홍콩 종목의 장중 바로 알림)
DEFAULT_SIGNALS = {"enabled": True, "kr": True, "us": True, "cn": True, "kr_after_open_minutes": 60, "us_after_open_minutes": 60,
                   "take_profit_pct": 30, "trail_pct": 8, "stop_loss_pct": -10, "ma20_gap_pct": 15, "peak_days": 60,
                   "sell_min": 3, "include_etf": False, "brief_picks": 3, "news_min": 2.5, "chase_pct": 12, "chase_rsi": 75,
                   "instant": True, "instant_after_open_minutes": 10, "instant_buy_score": 38, "instant_risk_score": -35,
                   "instant_daily_max": 6, "brief_every_minutes": 2, "brief_full_minutes": 30, "brief_open_only": True}


def naver_get(url, referer=None):
    headers = {"User-Agent": BROWSER_UA, "Accept": "application/json, text/plain, */*"}
    if referer:
        headers["Referer"] = referer
    req = urllib.request.Request(url, headers=headers)
    with urllib.request.urlopen(req, timeout=15) as r:
        return r.read().decode("utf-8", "replace")


def _n(v):
    """'1,234.5' / '-0.81' / '+3' / 숫자 → float"""
    if v is None or v == "":
        return None
    if isinstance(v, (int, float)):
        return float(v)
    t = str(v).replace(",", "").replace("+", "").replace("−", "-").strip()
    try:
        return float(t)
    except ValueError:
        return None


def _signed(v, direction):
    x = _n(v)
    name = direction.get("name") if isinstance(direction, dict) else direction
    if x is not None and x > 0 and name in ("FALLING", "LOWER_LIMIT"):
        return -x
    return x


def _epoch(iso):
    try:
        dt = datetime.fromisoformat(str(iso))
    except ValueError:
        return None
    return int((dt if dt.tzinfo else dt.replace(tzinfo=KST)).timestamp())


def _quote(price, chg, pct, high=None, low=None, vol=None, when=None, status="", opn=None, mcap=None):
    prev = round(price - chg, 4) if price is not None and chg is not None else None
    if pct is None and prev:
        pct = round(chg / prev * 100, 2)
    return {"price": price, "chg": chg, "pct": pct, "prev": prev, "high": high, "low": low,
            "vol": int(vol) if vol else None, "time": when, "status": status or "", "open": opn, "mcap": mcap}


def parse_poll_row(d):
    """polling.finance.naver.com 의 datas[] 한 줄 (국내 종목·국내 지수·해외 지수 공통)"""
    def g(k):
        return d.get(k + "Raw", d.get(k))
    dirn = d.get("compareToPreviousPrice")
    return _quote(_n(g("closePrice")), _signed(g("compareToPreviousClosePrice"), dirn),
                  _signed(g("fluctuationsRatio"), dirn), _n(g("highPrice")), _n(g("lowPrice")),
                  _n(g("accumulatedTradingVolume")), _epoch(d.get("localTradedAt") or ""), d.get("marketStatus"),
                  _n(g("openPrice")), _n(d.get("marketValueFullRaw")))


def _poll_rows(obj):
    out = {}
    for d in (obj.get("datas") or []) if isinstance(obj, dict) else []:
        if isinstance(d, dict):
            for k in ("itemCode", "reutersCode", "symbolCode", "code"):
                if d.get(k):
                    out[str(d[k])] = d
    return out


# 중국·홍콩 실시간: 네이버는 중국·홍콩 시세가 15분 늦어요. 동방재부(eastmoney) 공개 시세로 바꿔 받고, 안 되면 네이버 값을 써요.
EM_URL = "https://push2.eastmoney.com/api/qt/ulist.np/get"
EM_INDEX = {".SSEC": "1.000001", ".CSI300": "1.000300", ".SZSC": "0.399106", ".SZI": "0.399001", ".STAR50": "1.000688",
            ".HSI": "100.HSI", ".HSCE": "100.HSCEI"}


def em_secid(code):
    code = str(code or "")
    if code in EM_INDEX:
        return EM_INDEX[code]
    base, _, suf = code.rpartition(".")
    if suf == "SS" and base.isdigit():
        return "1." + base
    if suf == "SZ" and base.isdigit():
        return "0." + base
    if suf == "HK" and base.isdigit():
        return "116." + base.zfill(5)
    return None


def cn_trading(code, ts):
    """지금 중국·홍콩 정규장 시간인가 (점심 휴장 빼고). 공휴일은 시세 시각으로 걸러요"""
    w = session_window("world_index", ts, code)
    if not w or not (w[0] <= ts <= w[1]):
        return False
    hk = str(code).endswith(".HK") or code in HK_INDEX
    lunch0 = w[0] + (2.5 if hk else 2.0) * 3600      # 홍콩 12:00, 본토 11:30 (현지)
    return not (lunch0 <= ts < w[0] + 3.5 * 3600)      # 13:00 에 다시


def em_quotes(codes, ts):
    """{네이버 코드: 시세} (동방재부 실시간)"""
    ids = {}
    for c in codes:
        sid = em_secid(c)
        if sid:
            ids[sid] = c
    if not ids:
        return {}
    url = EM_URL + "?" + urllib.parse.urlencode({"fltt": 2, "invt": 2, "secids": ",".join(ids),
                                                 "fields": "f2,f3,f4,f5,f12,f13,f15,f16,f18,f124"})
    obj = json.loads(naver_get(url, referer="https://quote.eastmoney.com/"))
    diff = ((obj or {}).get("data") or {}).get("diff") or []
    if isinstance(diff, dict):
        diff = list(diff.values())
    out = {}
    for d in diff:
        code = ids.get(f"{d.get('f13')}.{d.get('f12')}")
        price = _n(d.get("f2"))
        if not code or price is None:
            continue
        when = int(_n(d.get("f124")) or ts)
        st = "OPEN" if cn_trading(code, ts) and ts - when < 20 * 60 else "CLOSE"
        q = _quote(price, _n(d.get("f4")), _n(d.get("f3")), _n(d.get("f15")), _n(d.get("f16")), _n(d.get("f5")), when, st)
        q["src"] = "em"
        if q["vol"] and code.endswith((".SS", ".SZ")):
            q["vol"] *= 100           # 본토 주식 거래량은 100주(手) 단위로 와요
        out[code] = q
    return out


def poll_quotes(cache, kind, codes, ts):
    """발굴 종목 시세를 한 번에 받아 cache['q'] 에 넣어요. 미국 코드는 거래소 꼬리표를 바꿔 가며 찾아요."""
    path = "domestic/stock" if kind == "kr_stock" else "worldstock/stock"
    usmap, usx, usfail = cache.setdefault("usmap", {}), cache.setdefault("usx", {}), cache.setdefault("usfail", {})
    n = 0
    cn = [c for c in codes if kind == "us_stock" and is_cn(c)]
    if cn:
        try:
            got = em_quotes(cn, ts)
        except Exception as e:  # noqa: BLE001 - 네이버 값으로
            log(f"중국 실시간 시세 못 받음 (네이버 값으로): {_trim(str(e), 100)}")
            got = {}
        for c, q in got.items():
            q["at"] = ts
            cache["q"][kind + ":" + c] = q
            n += 1
        codes = [c for c in codes if c not in got]
    for i in range(0, len(codes), 20):
        part = codes[i:i + 20]
        qc = [usmap.get(c, c) if kind == "us_stock" else c for c in part]
        try:
            rows = _poll_rows(json.loads(naver_get(f"{NAVER_POLL}/{path}/" +
                                                   ",".join(urllib.parse.quote(x, safe="") for x in qc))))
        except Exception as e:  # noqa: BLE001
            log(f"발굴 종목 시세 못 받음: {_trim(str(e), 100)}")
            rows = {}
        for c, q in zip(part, qc):
            d = rows.get(q)
            if d is None and kind == "us_stock" and not is_cn(c) and ts - usfail.get(c, 0) > 6 * 3600:
                base = c.split(".")[0]
                for cand in (base + ".O", base, base + ".N", base + ".K"):
                    if cand == q:
                        continue
                    try:
                        got = _poll_rows(json.loads(naver_get(f"{NAVER_POLL}/{path}/" + urllib.parse.quote(cand, safe=""))))
                    except Exception:  # noqa: BLE001
                        got = {}
                    time.sleep(0.2)
                    if cand in got:
                        d, usmap[c] = got[cand], cand
                        break
                else:
                    usfail[c] = ts
            if d is None:
                continue
            if kind == "us_stock":
                ex = d.get("stockExchangeType")
                name = (ex.get("name") or ex.get("code")) if isinstance(ex, dict) else (ex or d.get("stockExchangeName"))
                if name:
                    usx[c] = str(name).upper()
            qq = parse_poll_row(d)
            if qq.get("price") is None:
                continue
            qq["at"] = ts
            qq["time"] = qq.get("time") or int(ts)
            cache["q"][kind + ":" + c] = qq
            n += 1
        time.sleep(0.2)
    return n


def parse_marketindex(obj):
    r = obj.get("result") if isinstance(obj.get("result"), dict) else obj
    dirn = r.get("fluctuationsType")
    # 국내 금(M04020000)은 고가·저가가 0으로 와요 → 없음으로 봐요
    return _quote(_n(r.get("calcPrice")) or _n(r.get("closePrice")), _signed(r.get("fluctuations"), dirn),
                  _signed(r.get("fluctuationsRatio"), dirn), _n(r.get("highPrice")) or None, _n(r.get("lowPrice")) or None,
                  None, _epoch(r.get("localTradedAt") or ""), "OPEN" if now().weekday() < 5 else "CLOSE")


def _code_of(d):
    return str(d.get("itemCode") or d.get("reutersCode") or d.get("symbolCode") or d.get("code") or "")


def _digits(v):
    return "".join(ch for ch in str(v or "") if ch.isdigit())


def parse_rows(obj):
    """여러 모양의 일봉 응답 → {yyyymmdd: (종가, 고가, 저가, 거래량, 시가, 외국인 보유율)}"""
    if isinstance(obj, dict):
        rows = obj.get("priceInfos") or obj.get("result") or obj.get("datas") or []
    else:
        rows = obj or []
    out = {}
    for r in rows:
        if not isinstance(r, dict):
            continue
        day = _digits(r.get("localDate") or r.get("localTradedAt") or r.get("localDateTime") or r.get("bizdate"))[:8]
        c = _n(r.get("closePrice")) or _n(r.get("currentPrice"))
        if len(day) == 8 and c:
            out[int(day)] = (c, _n(r.get("highPrice")) or c, _n(r.get("lowPrice")) or c,
                             int(_n(r.get("accumulatedTradingVolume")) or 0), _n(r.get("openPrice")),
                             _n(r.get("foreignRetentionRate")))
    return out


def parse_sise_json(text):
    """siseJson.naver 응답(JS 배열 글자) → {yyyymmdd: (종가, 고가, 저가, 거래량, 시가, 외국인 보유율)}"""
    import re
    out = {}
    for m in re.finditer(r'\["(\d{8})",\s*([\d.\-]+),\s*([\d.\-]+),\s*([\d.\-]+),\s*([\d.\-]+),\s*([\d.\-]+)(?:,\s*([\d.\-]+))?', text):
        c = float(m.group(5))
        if not c:
            continue
        out[int(m.group(1))] = (c, float(m.group(3)) or c, float(m.group(4)) or c, int(float(m.group(6))),
                                float(m.group(2)) or None, float(m.group(7)) if m.group(7) else None)
    return out


SHAPE_DAYS = 45


def daily_summary(rows):
    days = sorted(rows)[-260:]
    full = days[:-1]
    vols = [rows[x][3] for x in full[-20:] if rows[x][3]]
    v60 = [rows[x][3] or 0 for x in full[-60:]]
    near = days[-SHAPE_DAYS:]   # 차트 모양·거래량을 보는 최근 구간 (시가·고가·저가·거래량)
    return {"o": [rows[x][4] for x in near], "h": [rows[x][1] for x in near], "l": [rows[x][2] for x in near],
            "v": [rows[x][3] for x in near], "f": [rows[x][5] for x in days[-25:]],
            "d": days, "c": [rows[x][0] for x in days],
            "hi52": max((rows[x][1] for x in days[-252:]), default=None),
            "lo52": min((rows[x][2] for x in days[-252:]), default=None),
            "vol20": int(sum(vols) / len(vols)) if vols else None,
            "v60": int(sum(v60) / len(v60)) if len(v60) >= 40 else None}     # 장기 전망의 손바뀜 (어제까지 60거래일)


def fetch_daily(tgt):
    kind, code = tgt["kind"], tgt["code"]
    if kind in ("kr_stock", "kr_index"):
        end = now().date()
        q = urllib.parse.urlencode({"symbol": code, "requestType": 1, "timeframe": "day",
                                    "startTime": (end - timedelta(days=int(CHART_DAYS * 1.5))).strftime("%Y%m%d"),
                                    "endTime": end.strftime("%Y%m%d")})
        rows = parse_sise_json(naver_get(f"{NAVER_SISE}?{q}", referer="https://finance.naver.com/"))
    elif kind == "world_index":
        rows = parse_rows(json.loads(naver_get(
            f"{NAVER_CHART}/foreign/index/{urllib.parse.quote(code, safe='')}?periodType=dayCandle")))
    elif kind == "us_stock":
        base = f"{NAVER_CHART}/foreign/item/{urllib.parse.quote(tgt.get('rcode') or code, safe='')}?periodType=dayCandle"
        exch = tgt.get("exch") or ""
        rows = parse_rows(json.loads(naver_get(base + (f"&stockExchangeType={exch}" if exch else ""))))
        if not rows and exch:
            rows = parse_rows(json.loads(naver_get(base)))
    else:
        rows = {}
        for page in range(1, 5):
            got = parse_rows(json.loads(naver_get(f"{NAVER_MI}/prices?category={tgt.get('category', '')}"
                                                  f"&reutersCode={urllib.parse.quote(code, safe='')}&page={page}&pageSize=60")))
            if not got:
                break
            rows.update(got)
    if not rows:
        raise RuntimeError("일봉 없음")
    full = rows
    if isinstance(tgt.get("bars"), dict):   # 대시보드 봉차트용
        if kind in ("world_index", "us_stock"):   # 위 자료는 다섯 달쯤이라 차트에는 두 해치를 따로 받아요
            try:
                end = now().date()
                part = "index" if kind == "world_index" else "item"
                full = parse_rows(json.loads(naver_get(
                    f"{NAVER_CHART}/foreign/{part}/{urllib.parse.quote(tgt.get('rcode') or code, safe='')}/day?startDateTime="
                    f"{end - timedelta(days=int(CHART_DAYS * 1.5)):%Y%m%d}0000&endDateTime={end + timedelta(days=1):%Y%m%d}2359"))) or rows
            except Exception:  # noqa: BLE001 - 짧은 자료라도 써요
                full = rows
        tgt["bars"]["d"] = [[x, _cz(v[4]) or _cz(v[0]), _cz(v[1]), _cz(v[2]), _cz(v[0]), v[3]] + ([v[5]] if v[5] is not None else [])
                            for x, v in sorted(full.items())[-CHART_DAYS:]]
    s = daily_summary(rows)
    if len(full) > len(rows):               # 짧은 자료(다섯 달)로는 1년 최고·최저를 알 수 없어서 긴 자료로 바꿔 넣어요
        yr = [full[x] for x in sorted(full)[-252:]]
        s["hi52"], s["lo52"] = max(v[1] for v in yr), min(v[2] for v in yr)
    return s


def _cz(v):
    """5030.0 → 5030 (파일 크기 줄이기)"""
    return int(v) if v is not None and float(v) == int(v) else v


def _local_epoch(dg, kind, code):
    """네이버 현지 시각(yyyymmddhhmm) → epoch. 국내 +9, 중국·홍콩 +8, 미국은 서머타임까지"""
    t = datetime(int(dg[:4]), int(dg[4:6]), int(dg[6:8]), int(dg[8:10]), int(dg[10:12]), tzinfo=timezone.utc)
    off = 9 if kind in ("kr_stock", "kr_index") else 8 if is_cn(code) else -4 if _us_dst(t.date()) else -5
    return int(t.timestamp()) - off * 3600


def minute_bars(obj, kind="kr_stock", code=""):
    """네이버 1분 시세 → [[epoch, 시가, 고가, 저가, 종가, 거래량]]. 대시보드(docs/chart.js 의 naverMins)와 같은 규칙이에요.
    시가·고가·저가가 없거나 '그날의 고가·저가'로 오면 종가로 만들고, 거래량이 하루 누적이면 1분치로 바꿔요."""
    rows = obj if isinstance(obj, list) else (obj.get("priceInfos") or [])
    got = {}
    for r in rows:
        dg = _digits(r.get("localDateTime") or r.get("localDate"))
        c = _n(r.get("currentPrice")) or _n(r.get("closePrice"))
        if len(dg) >= 12 and c:
            t = _local_epoch(dg, kind, code)
            got.setdefault(t, [t, _n(r.get("openPrice")), _n(r.get("highPrice")), _n(r.get("lowPrice")), c,
                               _n(r.get("accumulatedTradingVolume")) or 0])
    bars, out, day = [got[t] for t in sorted(got)], [], []
    for b in bars + [None]:
        if b is not None and (not day or b[0] - day[-1][0] <= 4 * 3600):
            day.append(b)
            continue
        n, vs = len(day), [x[5] for x in day]
        if n >= 6 and sum(y >= x for x, y in zip(vs, vs[1:])) >= (n - 1) * 0.97 and vs[-1] > vs[0]:
            for i in range(n - 1, 0, -1):
                day[i][5] = max(0, vs[i] - vs[i - 1])
        wide = sum(y[2] is not None and x[2] is not None and None not in (x[3], y[3]) and y[2] >= x[2] and y[3] <= x[3]
                   for x, y in zip(day, day[1:]))
        day_hl, prev = n >= 6 and wide >= (n - 1) * 0.97, None
        for x in day:
            c = x[4]
            o = x[1] if x[1] and not day_hl else prev if prev is not None else c
            h, lo = (x[2] if x[2] and not day_hl else c), (x[3] if x[3] and not day_hl else c)
            out.append([x[0], _cz(o), _cz(max(h, o, c)), _cz(min(lo, o, c)), _cz(c), int(x[5])])
            prev = c
        day = [b] if b is not None else []
    return out


def regular_kr(bars):
    """국내 1분봉에서 정규장(09:00~15:30)만. 네이버는 15:40부터 시간외 거래도 섞어 줘요. 15:31~39 마감 값은 15:30 봉에 합쳐요"""
    out = []
    for x in bars:
        m = (x[0] + 9 * 3600) % 86400 // 60
        if 540 <= m <= 930:
            out.append(list(x))
        elif 930 < m < 940 and out and x[0] - out[-1][0] < 1800:
            y = out[-1]
            y[2], y[3], y[4], y[5] = max(y[2], x[2]), min(y[3], x[3]), x[4], y[5] + x[5]
    return out


def last_session(bars):
    """마지막으로 열린 장의 봉만 (휴장일·주말이면 직전 장)"""
    i = len(bars) - 1
    while i > 0 and bars[i][0] - bars[i - 1][0] <= 4 * 3600:
        i -= 1
    return bars[max(0, i):]


def fetch_minutes(tgt):
    """당일(휴장일이면 직전 장) 1분 시세 → [(epoch, 가격)]"""
    part = "index" if tgt["kind"] in ("kr_index", "world_index") else "item"
    if tgt["kind"] in ("kr_stock", "kr_index"):   # 하루씩 받아요. 아직 장 전이거나 휴장일이면 그 전날로
        bars = []
        for back in range(10):
            day = now().date() - timedelta(days=back)
            if day.weekday() >= 5:
                continue
            bars = regular_kr(minute_bars(json.loads(naver_get(
                f"{NAVER_CHART}/domestic/{part}/{tgt['code']}/minute?startDateTime={day:%Y%m%d}0000&endDateTime={day:%Y%m%d}2359"))))
            if bars:
                break
        if not bars:
            bars = regular_kr(minute_bars(json.loads(naver_get(f"{NAVER_CHART}/domestic/{part}/{tgt['code']}/minute?count=500"))))
    else:
        url = f"{NAVER_CHART}/foreign/{part}/{urllib.parse.quote(tgt.get('rcode') or tgt['code'], safe='')}?periodType=day"
        bars = minute_bars(json.loads(naver_get(url)), tgt["kind"], tgt["code"])
    if bars and isinstance(tgt.get("bars"), dict):
        m = last_session(bars)
        tgt["bars"]["m"] = [[(m[0][0] if i == 0 else x[0] - m[i - 1][0]) // 60] + x[1:] for i, x in enumerate(m)]
    return [(x[0], x[4]) for x in bars]


def _us_dst(d):
    """미국 서머타임: 3월 둘째 일요일 ~ 11월 첫째 일요일"""
    if d.month in (4, 5, 6, 7, 8, 9, 10):
        return True
    if d.month == 3:
        second_sun = 8 + (6 - date(d.year, 3, 8).weekday()) % 7
        return d.day >= second_sun
    if d.month == 11:
        first_sun = 1 + (6 - date(d.year, 11, 1).weekday()) % 7
        return d.day < first_sun
    return False


# 중국·홍콩: 네이버 코드 꼬리표 .HK(홍콩) .SS(상하이) .SZ(선전), 지수는 아래 목록
CN_INDEX = {".SSEC", ".SZSC", ".SZI", ".CSI300", ".HSI", ".HSCE", ".HSTECH", ".STAR50"}
HK_INDEX = {".HSI", ".HSCE", ".HSTECH"}
_CN_CODE = re.compile(r"\.(HK|SS|SZ)$")


def is_cn(code):
    code = str(code or "")
    return code in CN_INDEX or bool(_CN_CODE.search(code))


def mkt_of(kind, code=""):
    """kr / us / cn"""
    if kind in ("kr_stock", "kr_index"):
        return "kr"
    if kind in ("us_stock", "world_index"):
        return "cn" if is_cn(code) else "us"
    return ""


def cur_of(kind, code=""):
    if kind == "kr_stock":
        return "KRW"
    if is_cn(code):
        return "HKD" if str(code).endswith(".HK") else "CNY"
    return "USD"


KR_LATE_OPEN = {date(2027, 1, 4)}      # 새해 첫 거래일은 10시에 열어요 (끝나는 시각은 15:30 그대로)


def session_window(kind, ts, code=""):
    """지금 진행 중이거나 가장 최근의 정규장 [시작, 끝] (epoch). 공휴일은 따지지 않아요.
    중국 본토 09:30~15:00, 홍콩 09:30~16:00 (현지, 한국보다 1시간 늦어요 · 점심 휴장 포함)"""
    if kind in ("kr_stock", "kr_index"):
        off, hm, length = 9 * 3600, (9, 0), 6.5 * 3600
    elif kind in ("world_index", "us_stock") and is_cn(code):
        hk = str(code).endswith(".HK") or code in HK_INDEX
        off, hm, length = 8 * 3600, (9, 30), (6.5 if hk else 5.5) * 3600
    elif kind in ("world_index", "us_stock"):
        utc = datetime.fromtimestamp(ts, timezone.utc)
        off = (-4 if _us_dst((utc - timedelta(hours=5)).date()) else -5) * 3600
        hm, length = (9, 30), 6.5 * 3600
    else:
        return None
    local = datetime.fromtimestamp(ts + off, timezone.utc)
    for back in range(0, 7):
        d = (local - timedelta(days=back)).date()
        if d.weekday() >= 5:
            continue
        start = int(datetime(d.year, d.month, d.day, hm[0], hm[1], tzinfo=timezone.utc).timestamp()) - off
        late = 3600 if kind in ("kr_stock", "kr_index") and d in KR_LATE_OPEN else 0
        if start + late <= ts:
            return [start + late, int(start + length)]
    return None


def last_traded_window(kind, ts, code, q):
    """session_window 는 공휴일을 몰라요. 장이 시작한 지 30분이 넘었는데 마지막 체결이 그 전이면, 실제로 거래된 직전 장을 돌려줘요."""
    ses, t = session_window(kind, ts, code), (q or {}).get("time")
    if ses and t and t < ses[0] - 60 and ts > ses[0] + 1800:
        return session_window(kind, t, code) or ses
    return ses


def _thin_idx(n, keep):
    """0..n-1 중 keep 개 안팎을 고르되 처음과 마지막은 꼭 포함."""
    if n <= keep:
        return list(range(n))
    step = (n - 1) / (keep - 1)
    return sorted({round(i * step) for i in range(keep)})


def _kst_day(epoch):
    return int(datetime.fromtimestamp(epoch, KST).strftime("%Y%m%d"))


def merged_closes(h, q):
    """일봉 종가에 오늘 시세를 붙이거나(새 날) 바꿔 끼운(같은 날) 날짜·종가 목록."""
    days, closes = list(h.get("d", [])), list(h.get("c", []))
    if q and q.get("price") is not None and q.get("time"):
        us_day = q.get("kind") in ("world_index", "us_stock") and not is_cn(q.get("code"))
        today = _kst_day(q["time"] - 14 * 3600) if us_day else _kst_day(q["time"])
        if days and days[-1] == today:
            closes[-1] = q["price"]
        elif not days or today > days[-1]:
            days.append(today)
            closes.append(q["price"])
    return days, closes


def _sma(xs, n):
    return round(sum(xs[-n:]) / n, 4) if len(xs) >= n else None


def _ema(xs, n):
    k, e, out = 2 / (n + 1), None, []
    for x in xs:
        e = x if e is None else x * k + e * (1 - k)
        out.append(e)
    return out


def _rsi(xs, n=14):
    if len(xs) <= n:
        return None
    d = [b - a for a, b in zip(xs, xs[1:])]
    ag = sum(max(x, 0) for x in d[:n]) / n
    al = sum(max(-x, 0) for x in d[:n]) / n
    for x in d[n:]:
        ag = (ag * (n - 1) + max(x, 0)) / n
        al = (al * (n - 1) + max(-x, 0)) / n
    if al == 0:
        return 100.0 if ag > 0 else 50.0
    return round(100 - 100 / (1 + ag / al), 1)


def indicators(closes):
    """이동평균·RSI·MACD 와 이를 묶은 흐름 점수(-100~100). 매매 권유가 아니라 지표 요약이에요."""
    if len(closes) < 2:
        return {}
    price = closes[-1]
    out = {"ma5": _sma(closes, 5), "ma20": _sma(closes, 20), "ma60": _sma(closes, 60),
           "rsi": _rsi(closes)}
    if len(closes) >= 35:
        line = [a - b for a, b in zip(_ema(closes, 12), _ema(closes, 26))]
        sig = _ema(line, 9)
        out.update(macd=round(line[-1], 4), macd_sig=round(sig[-1], 4), macd_hist=round(line[-1] - sig[-1], 4))
    parts, tags = [], []
    ma5, ma20, ma60, rsi, hist = out["ma5"], out["ma20"], out["ma60"], out["rsi"], out.get("macd_hist")
    if ma20:
        parts.append(1 if price >= ma20 else -1)
        tags.append("20일선 위" if price >= ma20 else "20일선 아래")
    if ma20 and ma60:
        parts.append(1 if ma20 >= ma60 else -1)
    if ma5 and ma20 and ma60:
        if ma5 > ma20 > ma60:
            tags.append("정배열")
        elif ma5 < ma20 < ma60:
            tags.append("역배열")
    if hist is not None:
        parts.append(1 if hist > 0 else -1)
        tags.append("MACD 상승 흐름" if hist > 0 else "MACD 하락 흐름")
    if rsi is not None:
        parts.append(max(-1.0, min(1.0, (rsi - 50) / 20)))
        if rsi >= 70:
            tags.append("RSI 과열권")
        elif rsi <= 30:
            tags.append("RSI 침체권")
    if parts:
        out["score"] = int(round(sum(parts) / 4 * 100))
    out["tags"] = tags
    return out


def fetch_news(query, limit=8, when="7d"):
    """Google 뉴스 RSS (한국어) → [{id, title, source, url, time}] 최신순"""
    url = NEWS_RSS + "?" + urllib.parse.urlencode({"q": f"{query} when:{when}", "hl": "ko", "gl": "KR", "ceid": "KR:ko"})
    root = ET.fromstring(naver_get(url))
    out = []
    for it in root.iter("item"):
        title = (it.findtext("title") or "").strip()
        src_el = it.find("source")
        source = (src_el.text or "").strip() if src_el is not None else ""
        if source and title.endswith(" - " + source):
            title = title[: -len(source) - 3].strip()
        link = (it.findtext("link") or "").strip()
        try:
            when = int(email.utils.parsedate_to_datetime(it.findtext("pubDate") or "").timestamp())
        except (TypeError, ValueError, IndexError):
            when = None
        if title and link:
            out.append({"id": hashlib.sha1(link.encode()).hexdigest()[:12], "title": title, "source": source,
                        "url": link, "time": when})
    out.sort(key=lambda x: x["time"] or 0, reverse=True)
    return out[:limit]


# '제재 해제', '소송 승소'처럼 악재 낱말 뒤에 풀렸다는 말이 오면 악재로 보지 않아요
_UNBAD = re.compile(r"(제재|소송|조사|규제|거래정지|압수수색|입찰제한|입찰 제한|영업정지)\s*(이|가|을|를|도)?\s*"
                    r"(중단|해제|철회|종료|면제|취소|기각|승소|무혐의|벗어|풀려|풀리|풀어|끝|일단락|효력 정지|집행정지)"
                    r"|(제재|소송|조사|규제|하락|악재|우려|약세)\s*(에도|에도 불구|속에도|딛고|이겨)")


def _unbad(title):
    return _UNBAD.sub(" ", str(title or ""))


def gnews_blocked(cache, ts):
    return ts < (cache.get("gnews") or {}).get("until", 0)


def gnews_note(cache, ts, err):
    """구글 뉴스가 요청 제한(429/503)으로 막으면 15분 → 30분 → 1시간 쉬어요. 되면 다시 15분부터."""
    g = cache.setdefault("gnews", {})
    if err is None:
        if g.get("wait"):
            g.clear()
        return False
    if getattr(err, "code", 0) in (429, 503) or "unusual traffic" in str(err).lower():
        wait = min(3600, int(g.get("wait", 450)) * 2)
        g.update(until=ts + wait, wait=wait, at=int(ts))
        log(f"구글 뉴스 요청 제한 → {wait // 60}분 쉬었다가 다시 받아요")
        return True
    return False


# 공장·신제품·상장이 미뤄진 소식 ('샤힌 상업 가동 9월로 연기'). '지연 해소'는 빼요
_DELAY = re.compile(r"(가동|양산|출시|착공|준공|완공|개통|납품|인도|상장|증설|임상|개발)[^,…]{0,12}(연기(?![금자처력])|지연|미뤄|미룬|늦춰)(?![가-힣\s]{0,4}(해소|없|막))")


def news_level(title, mk):
    title = _unbad(title)
    if _DELAY.search(title):
        return "danger"
    if any(k in title for k in mk.get("news_bad") or DEFAULT_NEWS_BAD):
        return "danger"
    if any(k in title for k in mk.get("news_good") or DEFAULT_NEWS_GOOD):
        return "good"
    return "info"


# 디스코드 알림은 대시보드 분류보다 엄격하게: '상승/하락' 같은 흔한 말 대신 강한 표현이나 5% 이상 움직임만
NEWS_ALERT_GOOD = ["급등", "신고가", "최고가", "호실적", "어닝 서프라이즈", "깜짝 실적", "흑자 전환", "흑자전환",
                   "목표가 상향", "목표주가 상향", "수주", "공급계약", "계약 체결", "자사주 매입", "자사주 소각",
                   "배당 인상", "상한가"]
NEWS_ALERT_BAD = ["급락", "폭락", "신저가", "하한가", "어닝 쇼크", "적자 전환", "적자전환", "목표가 하향",
                  "목표주가 하향", "소송", "리콜", "제재", "벌금", "압수수색", "횡령", "배임", "거래정지",
                  "상장폐지", "유상증자", "감원", "해고", "사임", "배당 삭감"]
_PCT = re.compile(r"(\d{1,3}(?:\.\d+)?)\s*%")
_ASCII_TICKER = re.compile(r"^[A-Z0-9&]{1,5}$")


def news_alert_level(title, mk):
    """알림을 보낼 만한 제목이면 danger/good, 아니면 None"""
    title = _unbad(title)
    if any(k in title for k in mk.get("news_alert_bad") or NEWS_ALERT_BAD):
        return "danger"
    if any(k in title for k in mk.get("news_alert_good") or NEWS_ALERT_GOOD):
        return "good"
    lim = float(mk.get("news_alert_pct", 5))
    if any(float(x) >= lim for x in _PCT.findall(title)):
        if any(k in title for k in ("하락", "내림", "약세", "빠져", "↓")):
            return "danger"
        if any(k in title for k in ("상승", "오름", "강세", "뛰", "↑")):
            return "good"
    return None


def news_aliases(c):
    name = str(c.get("name") or "")
    out = [name, re.sub(r"\(.*?\)", "", name)]
    if c.get("type") == "us":
        base = str(c.get("stock_code", "")).split(".")[0]
        out.append(base)
        for code, ko, en in US_STOCKS:
            if code.split(".")[0] == base:
                out += ko + en
    if c.get("type") == "cn":
        for code, ko, en in CN_STOCKS:
            if code == c.get("stock_code"):
                out += ko + en
    out += [str(a) for a in c.get("alias", [])]
    return [a.strip() for a in out if len(a.replace(" ", "")) >= 2]


def news_mentions(title, aliases, exclude=()):
    """제목에 종목 이름(또는 별칭·티커)이 들어 있나. exclude 단어는 먼저 지우고 봐요 (예: 카카오뱅크)."""
    t = title
    for x in exclude:
        t = t.replace(x, " ")
    flat = t.replace(" ", "").lower()
    for a in aliases:
        if _ASCII_TICKER.match(a):
            if re.search(r"(?<![A-Za-z0-9])" + re.escape(a) + r"(?![A-Za-z0-9])", t):
                return True
        elif a.replace(" ", "").lower() in flat:
            return True
    return False


def embed_news_group(corp, held, level, items):
    head = items[0]
    e = embed_news(dict(head, corp=corp, held=held, level=level))
    if len(items) > 1:
        more = "\n".join(f"· [{_trim(x['title'], 90)}]({x['url']})" for x in items[1:4])
        e["description"] = f"비슷한 소식 {len(items) - 1}건 더\n{more}"
    return e


def news_query(c):
    if c.get("news"):
        return c["news"]
    return f"{c.get('name')} 주가" if c.get("type") in ("us", "cn") else str(c.get("name"))


def embed_news(it):
    held = it.get("held", True)
    return {
        "title": _trim(f"{EMOJI[it['level']]} [{it['corp']} · {held_word(held)}] {it['title']}", 256),
        "url": it["url"], "color": COLOR[it["level"]],
        "fields": [{"name": "출처", "value": _trim(it.get("source") or "-", 100), "inline": True}],
        "footer": {"text": "종목 뉴스 · 제목 키워드로 분류"},
    }


def market_targets(cfg):
    out = []
    for ix in cfg.get("market", {}).get("indices", []):
        out.append({"kind": ix.get("kind", "world_index"), "code": ix.get("code") or ix["symbol"], "name": ix["name"],
                    "group": ix.get("group", ""), "category": ix.get("category", "")})
    for c in cfg.get("dart", {}).get("companies", []):
        kind = "us_stock" if c.get("type") in ("us", "cn") else "kr_stock"
        out.append({"kind": kind, "code": c["stock_code"], "name": c.get("name"), "held": is_held(c),
                    "type": c.get("type", "stock"), "exchange": c.get("exchange", ""), "news_q": news_query(c),
                    "aliases": news_aliases(c), "news_exclude": list(c.get("news_exclude", []))})
    return out


def _rounder(e):
    """원화 종목은 정수, 그 밖에는 소수 둘째(10 미만은 셋째) 자리까지."""
    nd = 0 if e.get("currency") == "KRW" else (2 if abs(e.get("price") or 0) >= 10 else 3)

    def r(v):
        if v is None:
            return None
        v = round(v, nd)
        return int(v) if nd == 0 else v
    return r


def _clip(v, lo, hi):
    return max(lo, min(hi, v))


def _money(v, cur):
    if v is None:
        return "-"
    if cur == "USD":
        return f"${v:,.2f}"
    if cur == "HKD":
        return f"HK${v:,.2f}"
    if cur == "CNY":
        return f"{v:,.2f}위안"
    return f"{v:,.0f}" if cur == "KRW" or abs(v) >= 1000 else f"{v:,.2f}"


# ---------------------------------------------------------------- 투자 심리·거래량·차트 (과거 시험을 통과한 신호만 점수에)
# 시험: 국내는 한국거래소 전 종목 시세(2026-03~12, 하루 거래대금 20억 원 이상 하루 평균 671개 · 채점한 날 123일),
#       미국은 S&P 500 급 505개(2013~2018). 신호가 나온 날 종가 기준 5거래일 뒤 수익률을 같은 날 전체 종목 평균과 비교했어요.
# - 국내: 정배열·20일선 위·MACD 상승·거래량 실린 상승·신고가 돌파는 오히려 시장보다 뒤처졌고, '사람이 몰린 정도'가 가장 잘 맞았어요.
# - 미국: 많이 빠진 종목의 반등만 조금 보였고 나머지는 효과가 없어서 점수에 넣지 않아요. 중국·홍콩과 ETF 는 시험하지 못했어요.
# 대시보드(docs/index.html 의 chartRead·sentFactors)도 같은 기준이에요. 바꾸면 둘 다 바꿔요.
# 이름표: (점수, 제목, 5일 뒤 시장 대비 평균 %, 시장을 이긴 비율 %)
SENT_KR = {"hot3": (-12, "심리 과열", -1.9, 43), "hot2": (-8, "심리 과열", -1.3, 45), "hot1": (-3, "심리 뜨거움", -0.7, 46),
           "cold": (6, "심리 바닥권", 0.9, 51), "turn3": (-20, "거래 과열", -2.9, 35), "turn2": (-12, "거래 과열", -1.4, 39),
           "turn1": (-5, "거래 늘어남", -0.4, 44), "surge": (-6, "급등 캔들", -2.6, 39), "brk": (-5, "돌파 추격 주의", -1.7, 43),
           "gapup": (-4, "높게 시작", -0.4, 45), "dist": (4, "매물 소화", 0.8, 55)}
SENT_US = {"deep": (6, "많이 빠진 뒤", 1.5, 56)}


def _q_day(q, kind, code):
    if not q or q.get("price") is None or not q.get("time"):
        return None
    us_day = kind in ("world_index", "us_stock") and not is_cn(code)
    return _kst_day(q["time"] - 14 * 3600) if us_day else _kst_day(q["time"])


def _unit(x, a, b):
    return _clip((x - a) / (b - a), 0.0, 1.0)


def _mean(xs):
    return sum(xs) / len(xs) if xs else None


def chart_read(h, q, kind, code):
    """일봉(시가·고가·저가·종가·거래량)과 지금 시세 → 심리 온도·회전율·거래량 흐름. 자료가 모자라면 그 값만 비워요."""
    vs = list((h or {}).get("v") or [])
    if len(vs) < 26:
        return {}
    days, closes = merged_closes(h, dict(q or {}, kind=kind, code=code))
    p = closes[-1]
    today = _q_day(q, kind, code)
    if len(days) > len(h["d"]):
        vs.append(q.get("vol") or 0)
    elif today == days[-1] and q.get("vol"):
        vs[-1] = q["vol"]
    live = (q or {}).get("status") == "OPEN"      # 장중이면 오늘 거래량은 아직 일부라, 어제까지의 닷새와 견줘 큰 쪽을 써요
    m5 = _mean(vs[-5:])
    if live:
        m5 = max(m5, _mean(vs[-6:-1]))
    base, v20 = _mean(vs[-25:-5]), _mean(vs[-21:-1])
    out = {"vr": vs[-1] / v20 if v20 else None, "v5": m5 / base if base else None}
    ma20, rsi = _sma(closes, 20), _rsi(closes)
    if len(closes) >= 60 and ma20 and rsi is not None and base:
        near = closes[-120:]
        lo, hi = min(near), max(near)
        out["dis"], out["p5"], out["p20"] = p / ma20 - 1, p / closes[-6] - 1, p / closes[-21] - 1
        out["t"] = int(round(100 * (0.25 * _unit(rsi, 25, 75) + 0.30 * _unit(out["dis"], -0.15, 0.15) + 0.20 * _unit(out["p5"], -0.12, 0.12)
                                    + 0.15 * _unit(out["v5"], 0.5, 2.0) + 0.10 * ((p - lo) / (hi - lo) if hi > lo else 0.5)) + 1e-9))
    mcap = (q or {}).get("mcap")
    if mcap and p and mcap / p > 1000:
        out["turn"] = m5 / (mcap / p) * 100       # 최근 닷새 하루 평균 거래량 ÷ 전체 주식 수 (%)
    if len(closes) >= 22:
        out["brk"] = p > max(closes[-21:-1])
        up = sum(v for v, a, b in zip(vs[-20:], closes[-20:], closes[-21:-1]) if a > b)
        dn = sum(v for v, a, b in zip(vs[-20:], closes[-20:], closes[-21:-1]) if a < b)
        out["ob"] = (up - dn) / (up + dn) if up + dn else 0.0
    if kind == "kr_stock" and len(closes) >= 3 and today == days[-1] and (q or {}).get("open") and closes[-2] and closes[-3]:
        out["gap"], out["r1"] = q["open"] / closes[-2] - 1, closes[-2] / closes[-3] - 1      # 오늘 얼마나 높게 시작했나 · 어제 등락
    fr = [x for x in (h.get("f") or []) if x is not None]
    if len(fr) >= 6 and kind == "kr_stock" and any(fr):
        out["fr"], out["fr5"] = fr[-1], round(fr[-1] - fr[-6], 2)
    return out


def flow_f5(rows, q):
    """최근 닷새 외국인 순매수 ÷ 전체 주식 수 (%). 자료가 닷새가 안 되면 None"""
    ds, shares = sorted(rows or {})[-5:], ((q or {}).get("mcap") or 0) / ((q or {}).get("price") or 1)
    v = [rows[d][1] for d in ds]
    return round(sum(v) / shares * 100, 2) if len(v) == 5 and None not in v and shares > 1000 else None


def fr_move(c):
    """외국인 보유율의 닷새 변화. 실제로 사고판 방향과 어긋나면(보유율이 늦게 올라온 때) None"""
    a, b = (c or {}).get("fr5"), (c or {}).get("ff5")
    return None if a is None or (b is not None and a * b < 0) else a


def jumped(c):
    """높게 시작했나: 어제보다 5% 넘게, 또는 어제도 5% 넘게 오르고 오늘 2% 넘게 높게 시작.
    2014~2026년 국내 과열 아닌 종목 25,861건: 62%가 시작한 값보다 내려서 끝났고, 13년 모두 같은 날 다른 종목보다 뒤처졌어요"""
    g = (c or {}).get("gap")
    return g is not None and (g >= 0.05 or (g >= 0.02 and (c.get("r1") or 0) >= 0.05))


def jump_text(c):
    return f"전날보다 {c['gap'] * 100:+.1f}% 높게 시작했어요" + (f"(전날도 {c['r1'] * 100:+.1f}%)" if c["gap"] < 0.05 else "") + "."


def sent_factors(c, kind, code, etf, pct):
    """chart_read 결과 → 점수에 넣는 신호 [(이름표, 점수, 제목, 설명)]"""
    out = []

    def add(tab, k, text):
        pts, t, ex, win = tab[k]
        out.append((k, pts, t, f"{text} 과거 5일 뒤 시장보다 평균 {ex:+.1f}%, 이긴 경우 {win}%."))
    if not c or etf:
        return out
    t, turn = c.get("t"), c.get("turn")
    if kind == "kr_stock":
        if t is not None and t >= 70:
            add(SENT_KR, "hot3" if t >= 90 else "hot2" if t >= 80 else "hot1", f"투자 심리 {t}°. 상승과 거래량이 한꺼번에 몰렸어요.")
        elif t is not None and t <= 10:
            add(SENT_KR, "cold", f"투자 심리 {t}°. 많이 빠지고 관심도 식었어요.")
        if turn is not None and turn >= 3:
            add(SENT_KR, "turn3" if turn >= 10 else "turn2" if turn >= 5 else "turn1",
                f"닷새 동안 하루 평균 전체 주식의 {turn:.1f}%가 거래됐어요. 짧게 사고파는 사람이 많아요.")
        if pct is not None and pct >= 10 and (c.get("vr") or 0) >= 3:
            add(SENT_KR, "surge", f"하루 새 {pct:+.1f}%, 거래량 평소의 {c['vr']:.1f}배예요.")
        elif c.get("brk") and (c.get("vr") or 0) >= 1.5:
            add(SENT_KR, "brk", f"거래량 {c['vr']:.1f}배로 20일 최고가를 넘었어요. 이때 따라 사면 불리했어요.")
        if jumped(c):
            add(SENT_KR, "gapup", jump_text(c))
        if c.get("ob") is not None and c["ob"] <= -0.35:
            add(SENT_KR, "dist", "20일 거래가 내린 날에 몰려 있어요. 팔 사람은 많이 판 모양이에요.")
    elif not is_cn(code) and "dis" in c and (c["dis"] <= -0.15 or c["p20"] <= -0.25):
        add(SENT_US, "deep", f"20일 평균보다 {c['dis'] * 100:+.0f}%, 한 달 전보다 {c['p20'] * 100:+.0f}%예요.")
    return out


def too_hot(e, sc):
    """따라 사기엔 이미 많이 몰린 상태인가 → 이유 문장 (아니면 None)"""
    pct, rsi, c = e.get("pct"), (e.get("ind") or {}).get("rsi"), e.get("ch") or {}
    if pct is not None and pct >= float(sc.get("chase_pct", 12)):
        return f"급하게 오름: 하루 새 {pct:+.1f}%예요. 따라 사면 되돌림에 물리기 쉬워요."
    if e.get("kind") == "kr_stock" and e.get("type") != "etf":
        if (c.get("turn") or 0) >= 5:
            return "거래가 지나치게 몰려 있어요."
        if (c.get("t") or 0) >= 80:
            return "투자 심리가 과열이에요."
    if rsi is not None and rsi >= float(sc.get("chase_rsi", 75)):
        return f"급하게 오름: RSI {rsi:.0f}로 단기 과열 구간이에요."
    return None


def outlook(e, closes, kind, ctx):
    """1~5일 단기 전망: 과거 시험을 통과한 심리·거래량 신호에 최근 이틀 뉴스·공시를 더한 규칙 기반 추정.
    추세 지표(정배열·MACD 등)와 시장 분위기는 시험에서 앞날을 맞히지 못해 점수에 넣지 않아요."""
    code, F, ids = e.get("code"), [], []

    def add(pts, t, why):
        pts = int(round(pts))
        if pts:
            F.append({"p": pts, "t": t, "why": why})
    c = e.get("ch") or {}
    for k, pts, t, why in sent_factors(c, kind, code, e.get("type") == "etf", e.get("pct")):
        add(pts, t, why)
        ids.append(k)
    wx = e.get("wx") or {}
    if wx.get("p"):
        add(wx["p"], wx["t"], wx["why"])
        ids.append("war+" if wx["p"] > 0 else "war-")
    since = time.time() - 48 * 3600
    nws = [ev_settle(x.get("title"), x.get("level"), False) for x in ctx.get("news", {}).get(code, []) if (x.get("time") or 0) >= since]
    nws = [x for x in nws if x[0] != "D"]
    good = sum(1 for x in nws if x[1] == "good")
    bad = sum(1 for x in nws if x[1] == "danger")
    if good != bad:
        add(_clip((good - bad) * 6, -18, 18), "뉴스 분위기", f"최근 이틀 사건 보도 {len(nws)}건 중 호재 {good} · 악재 {bad}건이에요 (시세만 옮긴 기사는 뺐어요).")
    dz = [x for x in ctx.get("dart", {}).get(code, []) if x.get("level") == "danger"]
    gd = [x for x in ctx.get("dart", {}).get(code, []) if x.get("level") == "good"]
    if dz:
        add(-min(24, 12 * len(dz)), "악재 공시", f"최근 이틀 악재 공시 {len(dz)}건: " + _trim(dz[0].get("title", ""), 40))
    if gd:
        add(min(16, 8 * len(gd)), "호재 공시", f"최근 이틀 호재 공시 {len(gd)}건: " + _trim(gd[0].get("title", ""), 40))
    total = int(_clip(sum(f["p"] for f in F), -100, 100))
    label = ("상승 우세" if total >= 20 else "약한 상승" if total >= 8 else
             "하락 우세" if total <= -20 else "약한 하락" if total <= -8 else "중립")
    d = "up" if total >= 8 else "down" if total <= -8 else "flat"
    same = sum(1 for f in F if (f["p"] > 0) == (total > 0)) if total else 0
    F.sort(key=lambda f: -abs(f["p"]))
    # 채점용 꼬리표: 점수에 넣은 신호와, 아직 시험 중인 외국인 지분 변화
    if abs(fr_move(c) or 0) >= 0.3:
        ids.append("fr+" if c["fr5"] > 0 else "fr-")
    return {"score": total, "label": label, "dir": d, "agree": [same, len(F)], "factors": F, "ids": ids}


# ---------------------------------------------------------------- 장기 전망 (1년 안팎). 1~5일 전망과 재료가 달라요
# 국내 2014~2025년 매달, 상장폐지된 회사까지 넣어 '1년 뒤 같은 날 시장보다 나았나'로 시험했어요. 조건: [점수, 이름, 시장 대비 %, 이긴 비율 %]
# 정배열·6개월 상승률 같은 추세는 1년 뒤를 맞히지 못해 쓰지 않아요. 대시보드(longOf)도 같은 표예요 (바꾸면 둘 다 바꿔요)
LONG_KR = {"sd1": (8, "주가가 잔잔함", 2.7, 59), "sd2": (4, "주가 움직임 보통", 4.0, 53), "sd4": (-20, "주가가 크게 출렁임", -13.2, 34),
           "tn1": (8, "손바뀜 적음", 4.2, 58), "tn3": (-8, "손바뀜 많음", -2.8, 43), "tn4": (-20, "손바뀜 아주 많음", -12.4, 34),
           "dh1": (4, "1년 고점에서 가까움", 2.4, 53), "dh3": (-6, "1년 고점에서 많이 내림", -3.7, 45), "dh4": (-14, "1년 고점에서 반 넘게 내림", -12.6, 37),
           "mc4": (8, "규모가 큰 회사", 5.0, 62), "mc3": (5, "규모가 있는 회사", 2.4, 55), "mc1": (-6, "규모가 작은 회사", -3.8, 45)}
LONG_BAD = -25            # 장기 전망 '부정적'. 진입 검토로 올리지 않아요
LONG_DAYS = 90            # 장기 소식은 석 달 동안 봐요 (단기 소식은 이틀)
LONG_WHY = {"공급계약": "매출이 여러 분기에 걸쳐 잡혀요", "수주": "매출이 여러 분기에 걸쳐 잡혀요", "자사주 소각": "주식 수가 줄어 한 주의 몫이 커져요", "흑자 전환": "돈을 버는 회사로 바뀌었다는 뜻이에요",
            "실적": "이익이 이어서 늘고 있다는 뜻이에요", "배당": "해마다 주주에게 돌려주는 돈이 늘어요", "승인·임상": "새 매출이 생길 길이 열려요", "사업 진척": "만들 수 있는 양이나 팔 기술이 늘어요",
            "투자": "몇 년 뒤 매출을 위한 지출이라, 당장은 비용이 먼저 나가요", "지분·인수": "사업 규모나 구조가 바뀌어요", "규제 완화": "사업 환경이 오래 달라져요", "정책": "사업 환경이 오래 달라져요",
            "유상증자": "주식 수가 늘어 한 주의 몫이 줄어요. 과거 주식이 20% 넘게 늘어난 회사는 1년 뒤 시장보다 평균 10.6% 뒤처졌어요", "사채 발행": "나중에 주식으로 바뀌면 한 주의 몫이 줄어요",
            "횡령·수사": "회사 숫자를 믿기 어려워져요", "거래정지·상폐": "주식을 팔지 못하게 될 수 있어요", "계약 해지": "잡혀 있던 매출이 사라져요", "실적 악화": "버는 힘이 약해졌다는 뜻이에요",
            "적자": "버는 힘이 약해졌다는 뜻이에요", "규제": "사업 환경이 오래 달라져요", "제재": "영업을 못 하는 동안 매출이 비어요"}
_SPAN_BIG = re.compile(r"장기 ?(공급|계약)|\d+ ?년(간|치| 동안)|대규모|초대형|역대 ?최대|사상 ?최대|창사 ?이래")
_SPAN_RUN = re.compile(r"(분기|년|해) ?연속|연속 ?(흑자|성장|증가)|사상 ?최대|역대 ?최대|최대 ?(실적|매출|영업이익)|(가이던스|전망치)[^,…]{0,8}(상향|올려|높여)|턴어라운드")
_SPAN_POL = re.compile(r"국책|보조금|세액 ?공제|세제 ?(혜택|지원)|육성|정부[^,…]{0,10}(지원|투자|예산)")


def ev_span(title, level, dart=False, ratio=None):
    """소식 하나의 수명 → 'long'(몇 달 넘게 실적·주식 수·사업에 남는 일) | 'short'(며칠 안에 가격에 반영되는 일) | ''(좋고 나쁨이 없는 소식)"""
    if level not in ("good", "danger"):
        return ""
    t = title or ""
    w = ev_word(t)
    if not dart and ev_grade(t) in ("C", "D"):               # 기대·테마 기사와 시세 기사는 단기
        return "short"
    if not dart and _EV_MOVE.search(t) and w in ("", "실적", "흑자 전환", "승인·임상", "규제 완화", "투자", "배당", "실적 악화", "적자", "규제"):
        return "short"                                       # 'OO 흑자 전환에 급등' 처럼 시세 기사에 이유로만 적힌 일은 이 회사의 일인지 알 수 없어요
    if level == "danger":
        return "long" if w in ("유상증자", "사채 발행", "횡령·수사", "거래정지·상폐", "계약 해지", "실적 악화", "적자", "규제") or (w == "제재" and "영업정지" in t) else "short"
    if w in ("공급계약", "수주"):      # 큰 계약만 장기: 의무 공시(매출의 2.5~10% 넘는 계약)거나, 매출의 5% 이상이거나, 제목에 크기·기간이 적힌 것
        if ratio is not None:
            return "long" if ratio >= 5 else "short"
        return "long" if (dart and "자율공시" not in t) or _SPAN_BIG.search(t) else "short"
    if w in ("자사주 소각", "흑자 전환", "규제 완화", "투자"):
        return "long"
    if w == "실적":
        return "long" if _SPAN_RUN.search(t) else "short"
    if w == "배당":
        return "long" if re.search(r"확대|인상|증액|늘려|늘린|상향|주주 ?환원", t) else "short"
    if w == "승인·임상":
        return "long" if re.search(r"품목|시판|신약|치료제|백신|(승인|허가) ?(획득|취득|완료)|성공|통과", t) else "short"
    if w == "사업 진척":
        return "long" if re.search(r"기술이전|기술수출|양산|준공|증설|공장", t) else "short"
    if w == "지분·인수":
        return "long" if re.search(r"인수|합병|M&A", t) else "short"
    return "long" if _SPAN_POL.search(t) else "short"


def ev_long_word(title):
    return ev_word(title) or ("정책" if _SPAN_POL.search(title or "") else "")


def long_events(cache, targets, news, dart_items, fin, ts):
    """내 종목의 장기 소식을 석 달 동안 기억해요 → {코드: [[시각, 이름, 좋음·나쁨, 제목, 공시인가], …]} (최근 것부터)"""
    mem = cache.setdefault("lev", {})
    kinds = {t["code"]: t["kind"] for t in targets if t["kind"] in ("kr_stock", "us_stock") and t.get("type") != "etf"}
    rows = []
    for x in dart_items or []:
        try:
            at = datetime.fromisoformat(x.get("first_seen") or "").timestamp()
        except ValueError:
            continue
        rows.append((x.get("stock_code"), at, x.get("title") or "", x.get("level"), True))
    for code, items in (news or {}).items():
        for x in items:
            lv = ev_settle(x.get("title"), x.get("level"), False)[1]
            rows.append((code, x.get("time") or 0, x.get("title") or "", lv, False))
    near = {}
    for code, at, title, lv, dart in rows:
        if code not in kinds or ts - at > LONG_DAYS * 86400:
            continue
        if code not in near:
            near[code] = deal_near([(a, t, d) for c, a, t, _, d in rows if c == code], fin_lookup(fin, kinds[code], code) if kinds[code] == "kr_stock" else None)
        if ev_span(title, lv, dart, near[code](at, title, dart)) != "long":
            continue
        w, old = ev_long_word(title), mem.setdefault(code, [])
        same = next((o for o in old if o[3] == title or (o[1] == w and o[2] == lv and abs(o[0] - at) < 14 * 86400)), None)      # 같은 일은 한 번만
        if same is None:
            old.append([int(at), w, lv, _trim(title, 90), int(dart)])
        elif dart and not same[4]:
            same[3], same[4] = _trim(title, 90), 1            # 보도로 먼저 알았으면 공시로 바꿔 적어요
    for code in list(mem):
        mem[code] = sorted((o for o in mem[code] if ts - o[0] <= LONG_DAYS * 86400), key=lambda o: -o[0])[:12]
        if code not in kinds or not mem[code]:
            del mem[code]
    return mem


def story_events(stories, row, ts):
    """발굴 종목의 소식 묶음에서 장기 소식만 (모양은 long_events 와 같아요)"""
    out, near = [], deal_near([(s.get("time") or ts, s.get("title"), s.get("dart")) for s in stories or []], row)
    for s in stories or []:
        w = ev_long_word(s.get("title"))
        if s.get("gr") != "D" and ev_span(s.get("title"), s.get("level"), s.get("dart"), near(s.get("time") or ts, s.get("title"), s.get("dart"))) == "long" and not any(o[1] == w and o[2] == s["level"] for o in out):
            out.append([int(s.get("time") or ts), w, s["level"], _trim(s.get("title"), 90), int(bool(s.get("dart")))])
    return out


def long_fin(e):
    """재무로 보는 장기 점수 [(점수, 이름, 설명)]. 2024·2025년 실적으로 두 번 시험한 기준 (괄호 안은 1년 뒤 시장을 이긴 비율)"""
    f, r, us = fin_of(e), e.get("fin"), e.get("currency") == "USD"
    if not f:
        return []
    out, mc, T = [], e.get("mc"), "국내 시험에서" if us else "시험에서"
    cap = mc / (1e6 if us else 1e8) if mc else None
    q, cop, crev = r[15], r[17], r[16]
    A = (crev, cop, r[19], r[20]) if q and (cop is not None or crev is not None) else (r[1], r[2], r[4], r[5])
    ey = r[2] / cap * 100 if cap and r[2] is not None else None
    if f["per"] is not None and f["per"] <= 10 or ey is not None and ey >= 10:
        out.append((8, "이익에 비해 싼 편", (f"시가총액이 1년 순이익의 {f['per']:.1f}배예요(PER)." if f["per"] is not None and f["per"] <= 10 else f"시가총액이 1년 영업이익의 {100 / ey:.1f}배예요.") + f" {T} 이긴 경우 56~76%."))
    if f["per"] is not None and f["per"] >= 50 and out:          # 영업이익은 넉넉한데 순이익이 적은 회사: 두 점수를 한 줄로
        out = [(2, "영업이익은 넉넉, 순이익은 적음", f"시가총액이 1년 영업이익의 {100 / ey:.1f}배, 순이익의 {f['per']:.0f}배예요. 이자나 손실 처리로 순이익이 줄었는지 확인하세요.")]
    elif f["per"] is not None and f["per"] >= 50:
        out.append((-6, "이익에 비해 비싼 편", f"시가총액이 1년 순이익의 {f['per']:.0f}배예요(PER). {T} 이긴 경우 40~42%."))
    names = {x[1] for x in f["items"]}
    if "순손실" in names:
        out.append((-6, "순손실", next(x[3] for x in f["items"] if x[1] == "순손실") + f" {T} 이긴 경우 32~46%."))
    if A[1] is not None and A[1] <= 0 and A[3] is not None:
        out.append((-6, "영업 적자 전환" if A[3] > 0 else "영업 적자가 이어짐", f"{f['when']} 영업손실이 {fin_money(-A[1], us)}예요. {T} 이긴 경우 38~40%.".replace("원예요", "원이에요")))
    if f["gr"] is not None and f["gr"] <= -10:
        out.append((-4, "매출 감소", f"{f['when']} 매출이 1년 전보다 {f['gr']:+.0f}%예요. {T} 이긴 경우 36~45%."))
    if A[1] is not None and A[3] is not None and A[3] > 0 and A[1] / A[3] - 1 >= 0.10:
        out.append((3, "영업이익 증가", f"{f['when']} 영업이익이 1년 전보다 {(A[1] / A[3] - 1) * 100:+.0f}%예요. {T} 이긴 경우 52~55%."))
    if f["opm"] is not None and f["opm"] >= 10:
        out.append((4, "이익률 높음", f"매출 100 중 {f['opm']:.0f}이 영업이익으로 남아요. {T} 이긴 경우 55~59%."))
    return out


def long_label(s):
    return "긍정적" if s >= 20 else "약간 긍정적" if s >= 10 else "부정적" if s <= LONG_BAD else "약간 부정적" if s <= -10 else "중립"


def outlook_long(e, h, closes, evs, ts):
    """장기 전망 → {s: 점수, l: 이름, f: [[점수, 이름, 설명]], sd, v60, ev}. ETF·중국 주식은 시험하지 못해 판단하지 않아요(None)."""
    if e.get("type") == "etf" or is_cn(e.get("code")) or e.get("kind") not in ("kr_stock", "us_stock"):
        return None
    p, kr, F = e.get("price"), e["kind"] == "kr_stock", []
    out = {"v60": h.get("v60")}
    if not p or len(closes) < 61:
        return dict(out, s=None, l="기록 부족", f=[])
    if not kr and not e.get("fin"):          # 미국은 재무가 가장 중요한 재료라, 없으면 점수를 내지 않아요
        return dict(out, s=None, l="재무 자료 없음", f=[])

    def add(k, text):
        pts, t, ex, win = LONG_KR[k]
        F.append([pts, t, f"{text} 과거 이런 종목은 1년 뒤 시장보다 평균 {ex:+.1f}%, 이긴 경우 {win}%."])
    near = closes[-121:]
    rs = [b / a - 1 for a, b in zip(near, near[1:]) if a and a > 0]
    m = sum(rs) / len(rs)
    sd = out["sd"] = round(math.sqrt(sum((x - m) ** 2 for x in rs) / (len(rs) - 1)), 5)
    dh = p / e["hi52"] - 1 if e.get("hi52") else 0
    if kr:
        if sd < 0.035 or sd >= 0.045:
            add("sd1" if sd < 0.025 else "sd2" if sd < 0.035 else "sd4", f"하루에 보통 ±{sd * 100:.1f}%씩 움직여요(최근 여섯 달).")
        n = e["mc"] / p if e.get("mc") else None
        tn = h["v60"] / n * 100 if n and n > 1000 and h.get("v60") is not None else None
        if tn is not None and (tn < 1 or tn >= 2):
            add("tn1" if tn < 1 else "tn3" if tn < 4 else "tn4", f"석 달 동안 하루 평균 전체 주식의 {tn:.1f}%가 거래됐어요." if tn >= 0.1 else f"석 달 동안 하루 평균 전체 주식의 {tn:.2f}%가 거래됐어요.")
        if dh >= -0.25 or dh < -0.40:
            add("dh1" if dh >= -0.25 else "dh3" if dh >= -0.55 else "dh4", f"최근 1년 최고가보다 {-dh * 100:.0f}% 낮아요." if dh < -0.005 else "최근 1년 최고가 바로 아래예요.")
        mc = e.get("mc")
        if mc and (mc < 3e11 or mc >= 1e12):
            add("mc1" if mc < 3e11 else "mc3" if mc < 5e12 else "mc4", f"시가총액이 {fin_money(mc / 1e8, False)}이에요.")
    elif dh < -0.40:
        F.append([-14 if dh < -0.55 else -6, "1년 고점에서 반 넘게 내림" if dh < -0.55 else "1년 고점에서 많이 내림",
                  f"최근 1년 최고가보다 {-dh * 100:.0f}% 낮아요. 미국 대형주 시험에서 40% 넘게 내린 종목이 1년 뒤 시장을 이긴 경우는 35~39%였어요."])
    F += [list(x) for x in long_fin(e)]
    ev = [o for o in evs or [] if ts - o[0] <= LONG_DAYS * 86400][:6]
    gp = sum(7 if o[4] else 5 for o in ev if o[2] == "good")
    bp = sum(12 if o[1] in ("횡령·수사", "거래정지·상폐") else 8 if o[4] or o[1] in ("유상증자", "사채 발행") else 5 for o in ev if o[2] == "danger")
    for pts, lv, nm in ((min(12, gp), "good", "장기 호재"), (-min(18, bp), "danger", "장기 악재")):
        if pts:
            xs = [o for o in ev if o[2] == lv]
            why = LONG_WHY.get(xs[0][1])
            F.append([pts, nm, f"석 달 안에 {len(xs)}건: " + " · ".join(dict.fromkeys((o[1] or ("좋은 소식" if lv == "good" else "걱정되는 소식")) + (" 공시" if o[4] else " 보도") for o in xs)) + "." + (f" {why}." if why else "")])
    F.sort(key=lambda x: -abs(x[0]))
    s = int(_clip(sum(x[0] for x in F), -100, 100))
    out.update(s=s, l=long_label(s), f=F, ev=ev)
    return out


def long_line(lg):
    """카드에 넣을 한 줄: '장기 전망 긍정적(+24): 손바뀜 적음 · 규모가 큰 회사'"""
    xs = [x[1] for x in lg["f"] if (x[0] > 0) == (lg["s"] > 0)][:3]
    return f"장기 전망 {lg['l']}({lg['s']:+d}): " + " · ".join(xs) + "."


def outlook_ctx(indices, news, dart_items, fin=None):
    def avg(codes):
        v = [x["pct"] for x in indices if x.get("symbol") in codes and x.get("pct") is not None]
        return sum(v) / len(v) if v else None
    since = datetime.now(KST) - timedelta(hours=48)
    dart = {}
    for x in dart_items or []:
        try:
            seen = datetime.fromisoformat(x.get("first_seen") or "")
        except ValueError:
            continue
        if seen >= since:
            dart.setdefault(x.get("stock_code"), []).append(x)
    return {"kr": avg(("KOSPI", "KOSDAQ")), "us": avg((".INX", ".IXIC")), "cn": avg((".SSEC", ".HSI")), "news": news, "dart": dart, "fin": fin or {}, "lev": {}}


OL_VER = 2          # 전망 계산을 바꾸면 올려요 (예전 방식의 기록과 섞이지 않게)
OL_DAYS = 5         # 며칠 뒤에 채점하나 (거래일)
OL_INDEX = {"kr": "kr_index:KOSPI", "us": "world_index:.INX", "cn": "world_index:.SSEC"}


def track_outlooks(cache, stocks, targets, ts):
    """장 마감 뒤 그날의 전망을 기록하고, 5거래일 뒤 '시장보다 나았는지'로 맞았는지 채점해요. 신호별 기록도 남겨요."""
    log = cache.setdefault("olog", [])
    if any(r.get("v") != OL_VER for r in log):
        log[:] = [r for r in log if r.get("v") == OL_VER]
    kinds = {t["code"]: t["kind"] for t in targets}
    kinds.update({e["code"]: e["kind"] for e in stocks if e.get("code") and e.get("kind")})
    have = {(r["c"], r["d"]) for r in log}
    for e in stocks:
        ol, code = e.get("outlook"), e.get("code")
        if not ol or e.get("missing") or code not in kinds:
            continue
        ses = session_window(kinds[code], ts, code)
        if not ses or ts < ses[1] + 600:
            continue
        d = _kst_day(ses[0])
        if (code, d) not in have:
            log.append({"c": code, "d": d, "s": ol["score"], "f": ol.get("ids") or [], "v": OL_VER, "k": kinds[code]})
            have.add((code, d))

    def ret(key, kind, code, d):
        h = cache.get("h", {}).get(key)
        if not h:
            return None
        days, closes = merged_closes(h, dict(cache.get("q", {}).get(key) or {}, kind=kind, code=code))
        if d not in days:
            return None
        i = days.index(d)
        return closes[i + OL_DAYS] / closes[i] - 1 if i + OL_DAYS < len(days) and closes[i] else None
    for r in log:
        if "r" in r:
            continue
        a = ret(r["k"] + ":" + r["c"], r["k"], r["c"], r["d"])
        ik = OL_INDEX["kr" if r["k"] == "kr_stock" else "cn" if is_cn(r["c"]) else "us"]
        b = ret(ik, ik.split(":")[0], ik.split(":")[1], r["d"])
        if a is not None and b is not None:
            r["r"] = round(a - b, 4)
    old = _kst_day(ts - 45 * 86400)
    log[:] = [r for r in log if "r" in r or r["d"] >= old][-6000:]     # 목록에서 뺀 종목은 45일 뒤 지워요
    stats, per, sig = {"all": [0, 0]}, {}, {}
    for r in reversed(log):
        if "r" not in r:
            continue
        for k in r.get("f") or []:
            g = sig.setdefault(k, [0, 0.0, 0])          # 몇 번 · 시장 대비 수익률 합(%) · 시장을 이긴 횟수
            g[0] += 1
            g[1] = round(g[1] + r["r"] * 100, 2)
            g[2] += int(r["r"] > 0)
        if abs(r["s"]) < 8:
            continue
        hit = int((r["s"] > 0) == (r["r"] > 0))
        a = per.setdefault(r["c"], [0, 0])
        if a[1] < 60:
            a[0] += hit
            a[1] += 1
        if stats["all"][1] < 300:
            stats["all"][0] += hit
            stats["all"][1] += 1
    stats.update(per)
    stats["pending"] = sum(1 for r in log if "r" not in r)
    stats["sig"], stats["ver"] = sig, OL_VER
    return stats


def fin_lookup(fin, kind, code):
    """재무 줄 찾기: 국내 우선주(끝자리가 0이 아님)는 보통주 것으로, 미국은 거래소 꼬리표를 떼고"""
    if not fin:
        return None
    if kind == "kr_stock":
        t = fin.get("kr") or {}
        return t.get(code) or t.get(code[:-1] + "0")
    if is_cn(code):
        return None
    t = fin.get("us") or {}
    return t.get(code) or t.get(code.split(".")[0]) or t.get(code.replace(".", "-"))


def market_entry(tgt, cache, ts, ctx=None):
    key = tgt["kind"] + ":" + tgt["code"]
    e = {k: tgt[k] for k in ("name", "group", "held") if tgt.get(k) not in (None, "")}
    e["symbol"] = tgt["code"]
    e["kind"] = tgt["kind"]
    if tgt["kind"] in ("kr_stock", "us_stock"):
        e["code"] = tgt["code"]
        e["type"] = tgt.get("type", "stock")
        e["currency"] = cur_of(tgt["kind"], tgt["code"])
    if tgt["kind"] == "us_stock":  # 네이버에서 실제로 찾은 코드 (대시보드 실시간 중계용)
        e["rc"] = tgt.get("rcode") or cache.get("usmap", {}).get(tgt["code"]) or tgt["code"]
    if tgt.get("category"):
        e["cat"] = tgt["category"]
    q, h = cache.get("q", {}).get(key), cache.get("h", {}).get(key)
    if not q or q.get("price") is None:
        e["missing"] = True
        return e
    for k in ("price", "pct", "vol", "time", "status"):
        e[k] = q.get(k)
    r = _rounder(e)
    for k in ("price", "prev", "chg", "high", "low"):
        e[k] = r(q.get(k))
    e["st"] = q.get("status", "")
    if e.get("pct") is None and tgt["kind"] == "marketindex" and h:
        ds, cl = merged_closes(h, dict(q, kind=tgt["kind"], code=tgt["code"]))
        gap = (datetime.strptime(str(ds[-1]), "%Y%m%d") - datetime.strptime(str(ds[-2]), "%Y%m%d")).days if len(cl) >= 2 else 99
        if gap <= 4 and cl[-2] and e.get("price") is not None:      # 직전 종가가 며칠 묵었으면 '오늘 등락'이라고 하지 않아요
            e["prev"], e["chg"] = cl[-2], round(e["price"] - cl[-2], 4)
            e["pct"] = round((e["price"] / cl[-2] - 1) * 100, 2)
    if q.get("mcap") and tgt["kind"] in ("kr_stock", "us_stock"):
        e["mc"] = q["mcap"]
    if ctx is not None and e.get("type") != "etf":
        row = fin_lookup(ctx.get("fin"), tgt["kind"], tgt["code"])
        if row:
            e["fin"] = row
    if is_cn(tgt["code"]):
        e["delay"] = 0 if q.get("src") == "em" else 15   # 네이버 중국·홍콩 시세는 15분 지연
    ses = last_traded_window(tgt["kind"], ts, tgt["code"], q)
    if ses:
        e["ses"] = ses
    pts = [p for p in (cache.get("i", {}).get(key) or []) if not ses or p[0] >= ses[0] - 600]
    if tgt["kind"] == "marketindex":
        pts = [p for p in pts if p[0] >= pts[-1][0] - 24 * 3600]      # 마지막 값부터 하루 (쉬는 날에도 마지막 흐름이 남아요)
    if len(pts) >= 2:
        idx = _thin_idx(len(pts), 80 if tgt["kind"] in ("kr_stock", "us_stock") else 120)
        e["t0"] = pts[idx[0]][0]
        e["tm"] = [(pts[i][0] - e["t0"]) // 60 for i in idx]
        e["iv"] = [r(pts[i][1]) for i in idx]
    if h:
        days, closes = merged_closes(h, dict(q, kind=tgt["kind"], code=tgt["code"]))
        ind = indicators(closes)
        if ind:
            for k in ("ma5", "ma20", "ma60", "macd", "macd_sig", "macd_hist"):
                if ind.get(k) is not None:
                    ind[k] = r(ind[k]) if k in ("ma5", "ma20", "ma60") else round(ind[k], 3)
            e["ind"] = ind
        hi = [x for x in (h.get("hi52"), q.get("high"), q.get("price")) if x is not None]
        lo = [x for x in (h.get("lo52"), q.get("low"), q.get("price")) if x is not None]
        e["hi52"], e["lo52"], e["vol20"] = r(max(hi)), r(min(lo)), h.get("vol20")
        if ctx is not None and tgt["kind"] in ("kr_stock", "us_stock"):
            e["ch"] = chart_read(h, q, tgt["kind"], tgt["code"])
            if tgt["kind"] == "kr_stock":
                e["ch"]["ff5"] = flow_f5((ctx.get("flow") or {}).get(tgt["code"]), q)
            if tgt["kind"] == "kr_stock" and (ctx.get("wfx") or {}).get(tgt["code"]):
                e["wx"] = ctx["wfx"][tgt["code"]]        # 전쟁·유가처럼 세계 이슈가 이 종목에 미치는 영향
            e["outlook"] = outlook(e, closes, tgt["kind"], ctx)
            e["ch"] = {k: (v if isinstance(v, (bool, int)) else round(v, 4)) for k, v in e["ch"].items() if v is not None}
            e["lv"] = price_levels(h, closes)
            lg = outlook_long(e, h, closes, (ctx.get("lev") or {}).get(tgt["code"]), ts)
            if lg:
                e["lg"] = lg
        cut = max(0, len(days) - 63)
        sel = list(range(0, cut, 3)) + list(range(cut, len(days)))
        if sel:
            d0 = datetime.strptime(str(days[sel[0]]), "%Y%m%d")
            e["d0"] = days[sel[0]]
            e["dd"] = [(datetime.strptime(str(days[i]), "%Y%m%d") - d0).days for i in sel]
            e["dv"] = [r(closes[i]) for i in sel]
    return e

# ---------------------------------------------------------------- 뉴스 묶기 (같은 소식은 한 건으로)
# 여러 매체가 같은 보도자료를 거의 같은 제목으로 내요. 제목의 글자 조각·핵심 단어·금액이 겹치면 한 묶음으로 보고
# 대표 기사 1건 + "같은 소식 N곳"으로만 보여주고 알려요.
_NEWS_TAG = re.compile(r"\[[^\]]{0,20}\]|【[^】]*】|<[^>]{0,20}>|\((?:종합|속보|단독|특징주|상보|영상|포토|사진|인사)[^)]{0,10}\)")
_KNUM = re.compile(r"(\d+)\s*천\s*(\d+)?\s*(억|만)")
_NWORD = re.compile(r"[0-9A-Za-z가-힣&]+")
_NUNIT = re.compile(r"^(\d[\d.]*)(조|억|만|달러|원|%)")
_NEWS_NOISE = re.compile(r"^\s*[\[【(]\s*(포토|사진|영상|인사|프로필|부고|동정|게시판|화보|헤드라인|오늘의 운세|광고)\s*[\]】)]")
_EN_STOP = set("is in its now the a an of to and for on at by up down with as it be are was has have why what how this "
               "that from after will still just new stock stocks shares inc corp co ltd s".split())
_NPART = re.compile(r"(으로|에서|에게|까지|부터|보다|처럼|이다|했다|한다|된다|에도|에는|으며|이며|와의|과의|들의|에선|서|들|은|는|이|가|을|를|의|에|와|과|도|로|만)$")


def _knum(mt):
    return f"{int(mt.group(1)) * 1000 + int(mt.group(2) or 0)}{mt.group(3)}"


def news_norm(title):
    return _KNUM.sub(_knum, _NEWS_TAG.sub(" ", str(title or "")).replace(",", ""))


def _drop_words(drop):
    out = set()
    for d in drop or ():
        for w in _NWORD.findall(str(d)):
            if len(w) >= 2:
                out.add(w.lower())
    return out


def news_tokens(title, drop=()):
    """제목의 핵심 단어 집합 (조사 떼고, '2천337억' → '2337억', '181조원' → '181조')"""
    toks = set()
    for w in _NWORD.findall(news_norm(title)):
        mt = _NUNIT.match(w)
        if mt:
            toks.add(mt.group(1) + ("" if mt.group(2) == "원" else mt.group(2)))
            continue
        if w[0].isdigit():
            continue
        if len(w) > 2:
            w = _NPART.sub("", w)
        if len(w) >= 2:
            toks.add(w.lower())
    return toks - _drop_words(drop)


def _money_toks(toks):
    return {t for t in toks if re.match(r"^\d[\d.]*(조|억|만|달러)$", t)}


def _bigrams(title, drop=()):
    t = news_norm(title).lower()
    for d in sorted(_drop_words(drop), key=len, reverse=True):
        t = t.replace(d, " ")
    t = re.sub(r"[^0-9a-z가-힣]", "", t)
    return {t[i:i + 2] for i in range(len(t) - 1)}


def news_idf(titles):
    """여러 제목에 흔히 나오는 단어('주가', '투자')는 가볍게, 드문 단어('테일러', '2337억')는 무겁게"""
    df = {}
    titles = list(titles)
    for t in titles:
        for w in news_tokens(t):
            df[w] = df.get(w, 0) + 1
    n = len(titles) + 1
    out = {w: max(0.2, math.log(n / (c + 0.5))) for w, c in df.items()}
    out["\0n"] = n  # 기사 수 (드문 단어 기준용)
    return out


def news_feat(title, drop=()):
    """비교용으로 미리 계산: (정리된 제목, 글자 조각, 핵심 단어)"""
    return news_norm(title).strip(), _bigrams(title, drop), news_tokens(title, drop)


def _rare_cut(idf):
    """'드문 단어' 기준: 기사가 많을수록 더 드물어야 해요 (전체의 2% 이하, 최소 5건 이하)"""
    n = (idf or {}).get("\0n", 150)
    return math.log(n / (max(5.0, 0.02 * n) + 0.5))


def news_same_f(fa, fb, idf=None):
    """두 기사가 같은 소식인가 (제목만 보고 판단). fa, fb 는 news_feat 결과"""
    if fa[0] == fb[0]:
        return True
    ba, bb = fa[1], fb[1]
    if not ba or not bb:
        return False
    jac = len(ba & bb) / len(ba | bb)
    if jac >= 0.55:
        return True
    wa, wb = fa[2], fb[2]
    na, nb = _money_toks(wa), _money_toks(wb)
    if na and nb and not (na & nb) and jac < 0.75:
        return False  # 금액이 다르면 다른 계약·다른 소식
    if not wa or not wb:
        return False
    idf = idf or {}

    def w(s):
        return sum(idf.get(x, 1.0) for x in s)
    over = w(wa & wb) / max(1e-9, min(w(wa), w(wb)))
    if na & nb and over >= 0.3:
        return True
    if over >= 0.5 and len(wa & wb) >= 2:
        return True
    # 같은 사건을 다르게 쓴 제목: 드문 핵심 단어가 2개 넘게 겹치면 (예: '반토막·고점', '브로드컴·엔비디아')
    cut = _rare_cut(idf)
    rare = [x for x in wa & wb if idf.get(x, 1.0) >= cut and x not in _EN_STOP and not (x.isascii() and len(x) <= 2)]
    return over >= 0.3 and len(rare) >= 2


def news_same(a, b, idf=None, drop=()):
    return news_same_f(news_feat(a.get("title", ""), drop), news_feat(b.get("title", ""), drop), idf)


def news_noise(title):
    """사진·인사·부고 같은 기사는 투자 소식이 아니라서 빼요"""
    return bool(_NEWS_NOISE.match(str(title or "")))


def cluster_news(items, idf=None, drop=(), window=3 * 86400):
    """기사 목록 → 소식 묶음 목록. 각 묶음은 시간순(처음 나온 기사가 앞).
    드문 단어로 비교할 후보 묶음만 추려서 기사가 많아도(수백 건) 휴대폰에서 빨리 끝나요."""
    idf = idf or {}
    groups, feats, post = [], [], {}
    for it in sorted(items, key=lambda x: x.get("time") or 0):
        f = news_feat(it.get("title", ""), drop)
        keys = f[2] if len(f[2]) <= 6 else sorted(f[2], key=lambda w: -idf.get(w, 1.0))[:6]
        cand = set()
        for k in keys:
            cand |= post.get(k, set())
        hit = None
        tt = it.get("time") or 0
        for gi in sorted(cand, reverse=True):
            g = groups[gi]
            if abs(tt - (g[-1].get("time") or 0)) > window:
                continue
            fg = feats[gi]
            if news_same_f(f, fg[0], idf) or (len(fg) > 1 and sum(news_same_f(f, fb, idf) for fb in fg[-6:]) >= 2):
                hit = gi
                break
        if hit is None:
            groups.append([it])
            feats.append([f])
            hit = len(groups) - 1
        else:
            groups[hit].append(it)
            feats[hit].append(f)
        for k in f[2]:
            post.setdefault(k, set()).add(hit)
    return groups


def story_item(group):
    """묶음 → 대표 기사 1건 (처음 보도한 기사) + 같은 소식 수와 다른 매체 링크"""
    head = dict(group[0])
    lv = [x.get("level") for x in group if x.get("level") in ("danger", "good")]
    if lv:
        head["level"] = max(set(lv), key=lv.count)
    srcs = []
    for x in group:
        s = x.get("source") or ""
        if s and s not in srcs:
            srcs.append(s)
    head["n"] = len(group)
    head["nsrc"] = max(1, len(srcs))
    head["last"] = max((x.get("time") or 0) for x in group) or head.get("time")
    head["first_seen"] = min((x.get("first_seen") or 0) for x in group) or head.get("first_seen")
    if len(group) > 1:
        head["also"] = [{"source": x.get("source", ""), "url": x.get("url", "")} for x in group[1:5]]
    return head


# ---------------------------------------------------------------- 종목 발굴 (경제 뉴스 → 아직 안 산 종목)
# 국내: DART 상장사 전체 이름표(일주일에 한 번 내려받아요) / 미국: 뉴스에 자주 나오는 종목 이름표
# (네이버 코드, 한글 이름들, 영문 이름들). 나스닥은 .O, 뉴욕은 티커만 (틀리면 봇이 꼬리표를 바꿔 찾아요)
US_STOCKS = [
    ("NVDA.O", ["엔비디아"], ["Nvidia", "NVIDIA"]), ("AAPL.O", ["애플"], ["Apple"]),
    ("MSFT.O", ["마이크로소프트", "MS"], ["Microsoft"]), ("AMZN.O", ["아마존"], ["Amazon"]),
    ("GOOGL.O", ["알파벳", "구글"], ["Alphabet", "Google"]), ("META.O", ["메타", "메타플랫폼스"], ["Meta Platforms"]),
    ("TSLA.O", ["테슬라"], ["Tesla"]), ("AVGO.O", ["브로드컴"], ["Broadcom"]), ("AMD.O", ["AMD"], ["AMD"]),
    ("NFLX.O", ["넷플릭스"], ["Netflix"]), ("INTC.O", ["인텔"], ["Intel"]), ("QCOM.O", ["퀄컴"], ["Qualcomm"]),
    ("MU.O", ["마이크론"], ["Micron"]), ("ADBE.O", ["어도비"], ["Adobe"]), ("CSCO.O", ["시스코"], ["Cisco"]),
    ("PEP.O", ["펩시코"], ["PepsiCo"]), ("COST.O", ["코스트코"], ["Costco"]), ("PYPL.O", ["페이팔"], ["PayPal"]),
    ("PLTR.O", ["팔란티어"], ["Palantir"]), ("ARM.O", ["암홀딩스", "ARM"], ["Arm Holdings"]),
    ("ASML.O", ["ASML"], ["ASML"]), ("SMCI.O", ["슈퍼마이크로", "슈퍼마이크로컴퓨터"], ["Super Micro"]),
    ("MRVL.O", ["마벨", "마벨테크놀로지"], ["Marvell"]), ("AMAT.O", ["어플라이드머티어리얼즈", "어플라이드 머티리얼즈"], ["Applied Materials"]),
    ("LRCX.O", ["램리서치"], ["Lam Research"]), ("TXN.O", ["텍사스인스트루먼트"], ["Texas Instruments"]),
    ("SBUX.O", ["스타벅스"], ["Starbucks"]), ("ABNB.O", ["에어비앤비"], ["Airbnb"]), ("COIN.O", ["코인베이스"], ["Coinbase"]),
    ("MSTR.O", ["스트래티지", "마이크로스트래티지"], ["MicroStrategy"]), ("HOOD.O", ["로빈후드"], ["Robinhood"]),
    ("RIVN.O", ["리비안"], ["Rivian"]), ("LCID.O", ["루시드"], ["Lucid"]), ("PDD.O", ["핀둬둬", "PDD"], ["PDD Holdings"]),
    ("MRNA.O", ["모더나"], ["Moderna"]), ("GILD.O", ["길리어드"], ["Gilead"]), ("AMGN.O", ["암젠"], ["Amgen"]),
    ("ISRG.O", ["인튜이티브서지컬", "인튜이티브 서지컬"], ["Intuitive Surgical"]), ("CRWD.O", ["크라우드스트라이크"], ["CrowdStrike"]),
    ("PANW.O", ["팔로알토", "팔로알토네트웍스"], ["Palo Alto Networks"]), ("CEG.O", ["컨스텔레이션에너지", "컨스텔레이션"], ["Constellation Energy"]),
    ("APP.O", ["앱러빈"], ["AppLovin"]), ("RGTI.O", ["리게티", "리게티컴퓨팅"], ["Rigetti"]), ("SOFI.O", ["소파이"], ["SoFi"]),
    ("RKLB.O", ["로켓랩"], ["Rocket Lab"]), ("ASTS.O", ["AST스페이스모바일", "AST 스페이스모바일"], ["AST SpaceMobile"]),
    ("LUNR.O", ["인튜이티브머신스"], ["Intuitive Machines"]), ("DASH.O", ["도어대시"], ["DoorDash"]),
    ("ORCL", ["오라클"], ["Oracle"]), ("CRM", ["세일즈포스"], ["Salesforce"]), ("IBM", ["IBM"], ["IBM"]),
    ("JPM", ["JP모건", "제이피모건"], ["JPMorgan"]), ("BAC", ["뱅크오브아메리카", "BofA"], ["Bank of America"]),
    ("WFC", ["웰스파고"], ["Wells Fargo"]), ("GS", ["골드만삭스"], ["Goldman Sachs"]), ("MS", ["모건스탠리"], ["Morgan Stanley"]),
    ("C", ["씨티그룹"], ["Citigroup"]), ("V", ["비자카드"], ["Visa"]), ("MA", ["마스터카드"], ["Mastercard"]),
    ("JNJ", ["존슨앤드존슨", "존슨앤존슨"], ["Johnson & Johnson"]), ("PG", ["프록터앤드갬블", "P&G"], ["Procter & Gamble"]),
    ("KO", ["코카콜라"], ["Coca-Cola"]), ("PFE", ["화이자"], ["Pfizer"]), ("MRK", ["머크"], ["Merck"]),
    ("LLY", ["일라이릴리", "일라이 릴리"], ["Eli Lilly"]), ("ABBV", ["애브비"], ["AbbVie"]), ("NVO", ["노보노디스크"], ["Novo Nordisk"]),
    ("UNH", ["유나이티드헬스"], ["UnitedHealth"]), ("WMT", ["월마트"], ["Walmart"]), ("XOM", ["엑손모빌"], ["Exxon"]),
    ("CVX", ["셰브론"], ["Chevron"]), ("BA", ["보잉"], ["Boeing"]), ("CAT", ["캐터필러"], ["Caterpillar"]),
    ("GE", ["GE에어로스페이스"], ["GE Aerospace"]), ("DIS", ["디즈니"], ["Disney"]), ("NKE", ["나이키"], ["Nike"]),
    ("MCD", ["맥도날드"], ["McDonald's"]), ("HD", ["홈디포"], ["Home Depot"]), ("UBER", ["우버"], ["Uber"]),
    ("SNOW", ["스노우플레이크"], ["Snowflake"]), ("SHOP", ["쇼피파이"], ["Shopify"]), ("TSM", ["TSMC"], ["TSMC"]),
    ("BABA", ["알리바바"], ["Alibaba"]), ("NIO", ["니오"], ["NIO"]), ("RDDT", ["레딧"], ["Reddit"]),
    ("SPOT", ["스포티파이"], ["Spotify"]), ("NET", ["클라우드플레어"], ["Cloudflare"]), ("OKLO", ["오클로"], ["Oklo"]),
    ("VST", ["비스트라"], ["Vistra"]), ("LMT", ["록히드마틴"], ["Lockheed Martin"]), ("RTX", ["RTX", "레이시온"], ["Raytheon"]),
    ("NOC", ["노스롭그루먼"], ["Northrop Grumman"]), ("IONQ", ["아이온큐"], ["IonQ"]), ("QBTS", ["디웨이브", "D-Wave"], ["D-Wave"]),
]
# 중국·홍콩 상장 주요 종목 (네이버 코드, 한글 이름들, 영문 이름들). 미국에 ADR로 많이 사는 알리바바·니오·핀둬둬는 미국 쪽에 있어요
CN_STOCKS = [
    ("0700.HK", ["텐센트"], ["Tencent"]), ("1810.HK", ["샤오미"], ["Xiaomi"]), ("1211.HK", ["BYD", "비야디"], ["BYD"]),
    ("300750.SZ", ["CATL", "닝더스다이"], ["CATL"]), ("3690.HK", ["메이투안"], ["Meituan"]),
    ("600519.SS", ["마오타이", "구이저우마오타이", "귀주모태주"], ["Moutai"]), ("0981.HK", ["SMIC", "중신궈지"], ["SMIC"]),
    ("1347.HK", ["화훙반도체"], ["Hua Hong"]), ("9888.HK", ["바이두"], ["Baidu"]),
    ("9618.HK", ["징둥닷컴", "징동닷컴", "징둥", "JD닷컴"], ["JD.com"]), ("2015.HK", ["리오토", "리샹"], ["Li Auto"]),
    ("9868.HK", ["샤오펑"], ["XPeng"]), ("0175.HK", ["지리자동차", "지리차", "길리자동차"], ["Geely"]),
    ("0992.HK", ["레노버"], ["Lenovo"]), ("9999.HK", ["넷이즈"], ["NetEase"]), ("1024.HK", ["콰이쇼우"], ["Kuaishou"]),
    ("9626.HK", ["빌리빌리"], ["Bilibili"]), ("2020.HK", ["안타스포츠"], ["Anta Sports"]), ("9992.HK", ["팝마트"], ["Pop Mart"]),
    ("9961.HK", ["트립닷컴"], ["Trip.com"]), ("0388.HK", ["홍콩거래소"], ["HKEX"]), ("2318.HK", ["핑안보험", "중국평안"], ["Ping An"]),
    ("1398.HK", ["공상은행", "중국공상은행"], ["ICBC"]), ("0941.HK", ["차이나모바일"], ["China Mobile"]),
    ("0883.HK", ["CNOOC", "중국해양석유"], ["CNOOC"]), ("0857.HK", ["페트로차이나"], ["PetroChina"]),
    ("688256.SS", ["캠브리콘", "캄브리콘"], ["Cambricon"]), ("002415.SZ", ["하이크비전"], ["Hikvision"]),
    ("000333.SZ", ["메이디그룹"], ["Midea"]), ("6690.HK", ["하이얼"], ["Haier"]), ("2899.HK", ["쯔진광업", "자금광업"], ["Zijin Mining"]),
    ("2382.HK", ["서니옵티컬"], ["Sunny Optical"]), ("0020.HK", ["센스타임"], ["SenseTime"]), ("9880.HK", ["유비테크"], ["UBTech"]),
    ("600276.SS", ["헝루이의약", "항서의약"], ["Hengrui"]), ("0285.HK", ["비야디전자", "BYD일렉트로닉"], ["BYD Electronic"]),
]
# 뉴스에서 흔히 쓰는 줄임말·옛 이름 → 국내 종목코드
KR_ALIASES = {
    "네이버": "035420", "NAVER": "035420", "한전": "015760", "한국전력": "015760", "KT": "030200", "KT&G": "033780",
    "SK텔레콤": "017670", "SKT": "017670", "HLB": "028300", "포스코홀딩스": "005490", "POSCO홀딩스": "005490",
    "삼성바이오로직스": "207940", "삼성바이오": "207940", "LG엔솔": "373220", "LG에너지솔루션": "373220",
    "하이닉스": "000660", "SK하이닉스": "000660", "현대차": "005380", "현대자동차": "005380",
    "한화에어로": "012450", "LIG넥스원": "079550", "KAI": "047810", "한국항공우주": "047810",
    "엔씨소프트": "036570", "엔씨": "036570", "에쓰오일": "010950", "에스오일": "010950", "S-OIL": "010950", "SK이노": "096770",
    "티웨이항공": "091810", "LIG D&A": "079550", "가스공사": "036460", "두산에너빌": "034020",
}
# 상장사 이름이지만 기사에서 보통 말(대상·동서·전방…)로 쓰이거나 증권사 이름(분석 출처)이라 발굴에서 빼요
KR_STOP = set("""대상 동서 전방 한국 서울 국보 대원 진도 선진 미래 우리 신한 동방 세방 고려 삼화 경방 대성 태양 일신 한일
남성 영화 국제 부국 화신 성안 백광 덕성 성보 삼영 사조 방림 대유 신원 에이스 제일 대동 동양 삼일 서원 한성 조선 대한 중앙
신성 한양 한창 금강 대창 동원 삼양 하나 유니 코리아 에코 디지털 흥국 SK LG GS LS CJ DB HL HD 한화 두산 현대 삼성 롯데
효성 코스모 오리온 대웅 세원 우진 진원 화승 경동 대륙 신라 한신 동아 대교 원익 이건 일진 가온 바른 휴림 상상인""".split())
_HANGUL = re.compile(r"[가-힣]")
_PARTS = ("으로", "에서", "에게", "까지", "부터", "보다", "처럼", "주가", "주식", "株", "측", "이", "가", "은", "는", "을",
          "를", "의", "에", "와", "과", "도", "로", "만")
_PARTS2 = ("은", "는", "이", "가", "을", "를", "의", "와", "과", "도")  # 두 글자 이름은 이 조사만
_SEG = re.compile(r"…|\.\.\.|···|ㆍㆍㆍ|[,;|]|\s[-–]\s")


class NameIndex:
    """제목에서 종목 이름 찾기: 가장 긴 이름 우선, 단어 경계와 조사를 확인해요."""

    def __init__(self, entries):
        self.by2 = {}
        for name, code, mkt in entries:
            key = name[:2].lower()
            self.by2.setdefault(key, []).append((name.lower(), name, code, mkt))
        for v in self.by2.values():
            v.sort(key=lambda x: -len(x[0]))

    def find(self, title):
        low, out, i = title.lower(), [], 0
        while i < len(low) - 1:
            hit = None
            for nl, name, code, mkt in self.by2.get(low[i:i + 2], ()):
                if low.startswith(nl, i) and self._ok(title, i, i + len(nl), name):
                    hit = (i, i + len(nl), name, code, mkt)
                    break
            if hit:
                out.append(hit)
                i = hit[1]
            else:
                i += 1
        return out

    @staticmethod
    def _ok(title, s, e, name):
        before = title[s - 1] if s > 0 else " "
        if _HANGUL.match(before) or (before.isascii() and before.isalnum()):
            return False
        after = title[e:e + 3]
        if not after:
            return True
        a0 = after[0]
        if a0.isascii() and a0.isalnum():
            return False
        if not (_HANGUL.match(a0) or a0 in "株측"):
            return True
        parts = _PARTS2 if (len(name) <= 2 and _HANGUL.match(name)) else _PARTS
        return any(after.startswith(p) for p in parts)


def kr_names_from_corpcode(raw):
    """DART corpCode.xml(zip) → ({종목코드: 회사명}, {종목코드: DART 고유번호}) (상장사만)"""
    zf = zipfile.ZipFile(io.BytesIO(raw))
    out, corps = {}, {}
    with zf.open(zf.namelist()[0]) as fp:
        for _, el in ET.iterparse(fp):
            if el.tag != "list":
                continue
            sc = (el.findtext("stock_code") or "").strip()
            if len(sc) == 6 and sc.isalnum():
                out[sc] = (el.findtext("corp_name") or "").strip()
                corps[sc] = (el.findtext("corp_code") or "").strip()
            el.clear()
    return out, corps


def build_name_index(kr_names, exclude_codes=()):
    ex = set(exclude_codes)
    entries = []
    for code, name in (kr_names or {}).items():
        if code in ex or not name or name in KR_STOP or "증권" in name or "스팩" in name or len(name) < 2:
            continue
        entries.append((name, code, "kr"))
    for name, code in KR_ALIASES.items():
        if code not in ex and (not kr_names or code in kr_names):
            entries.append((name, code, "kr"))
    for code, ko, en in US_STOCKS:
        base = code.split(".")[0]
        if code in ex or base in ex:
            continue
        for n in ko + en:
            entries.append((n, code, "us"))
    for code, ko, en in CN_STOCKS:
        if code in ex:
            continue
        for n in ko + en:
            entries.append((n, code, "cn"))
    return NameIndex(entries)


def _lv(text, mk):
    strong = news_alert_level(text, mk)
    return strong or news_level(text, mk), bool(strong)


def seg_level(title, s, mk, names_at=()):
    """여러 종목이 나오는 제목은 그 종목이 있는 토막의 분위기로 (예: 'A 하락, B 상승').
    토막에 분위기 말이 없으면: 종목이 하나뿐인 제목은 제목 전체로, 아니면 바로 뒤 토막(다른 종목이 없을 때)으로."""
    segs, pos = [], 0
    for part in _SEG.split(title):
        idx = title.find(part, pos)
        if idx < 0:
            continue
        segs.append((idx, idx + len(part), part))
        pos = idx + len(part)
    i = next((k for k, (a, b, _) in enumerate(segs) if a <= s < b), None)
    if i is None:
        return _lv(title, mk)
    got = _lv(segs[i][2], mk)
    if got[0] != "info":
        return got
    if len(names_at) <= 1:
        return _lv(title, mk)
    if i + 1 < len(segs) and not any(segs[i + 1][0] <= p < segs[i + 1][1] for p in names_at):
        nxt = _lv(segs[i + 1][2], mk)
        if nxt[0] != "info":
            return nxt
    return got


DISC_POINTS = {("good", True): 3.0, ("good", False): 2.0, ("info", False): 0.4,
               ("danger", False): -2.0, ("danger", True): -3.0}


def score_stories(stories, index, mk, ts, exclude=()):
    """소식 묶음들 → 종목별 뉴스 점수와 근거. 많이 보도될수록(매체 수) 무겁게, 오래될수록 가볍게.
    묶음의 대표 제목에 나오거나, 묶음 안 기사 두 건 넘게 나온 종목만 그 소식의 주인공으로 봐요."""
    out = {}
    for st in stories:
        group = st["items"]
        head = st["head"]
        mentions = {}
        for code, name, mkt, lv, strong in st.get("codes") or ():
            mentions[code] = {"name": name, "mkt": mkt, "lv": [(lv, strong)], "its": [head], "head": True}
        for i, it in enumerate(group if not st.get("codes") else ()):
            hits = index.find(it["title"])
            at = [h[0] for h in hits]
            seen = set()
            for s, e, name, code, mkt in hits:
                if code in exclude or code in seen:
                    continue
                seen.add(code)
                lv, strong = seg_level(it["title"], s, mk, at)
                mm = mentions.setdefault(code, {"name": name, "mkt": mkt, "lv": [], "its": [], "head": False})
                mm["lv"].append((lv, strong))
                mm["its"].append(it)
                if it.get("title") == head.get("title"):
                    mm["head"] = True
        mentions = {c: mm for c, mm in mentions.items() if mm["head"] or len(mm["its"]) >= 2}
        if not mentions:
            continue
        crowd = len(mentions)
        age = ts - (head.get("last") or head.get("time") or ts)
        rec = 1.0 if age <= 6 * 3600 else 0.7 if age <= 24 * 3600 else 0.4
        share = 1.0 if crowd <= 2 else 0.6 if crowd <= 4 else 0.35
        for code, mm in mentions.items():
            if st.get("dart"):
                nsrc, buzz = 1, 1.5
            else:
                nsrc = head.get("nsrc", 1) if mm["head"] else len({x.get("source") or x.get("id") for x in mm["its"]})
                buzz = 1 + 0.5 * math.log2(max(1, nsrc))
            lvs = mm["lv"]
            strong = [x for x in lvs if x[1]]
            pick = max(set(strong or lvs), key=(strong or lvs).count)
            pts = DISC_POINTS.get(pick, 0.4)
            cand = ([head] if mm["head"] else []) + [x for x in mm["its"] if x is not head]
            show = min(cand, key=lambda x: ev_grade(x.get("title"), st.get("dart")))     # 묶음 안에서 사건이 적힌 제목을 앞에
            gr, lv0, sg0, k = ev_settle(show.get("title"), pick[0], pick[1], st.get("dart"))
            pick, pts = (lv0, sg0), DISC_POINTS.get((lv0, sg0), 0.4) * k
            o = out.setdefault(code, {"code": code, "name": mm["name"], "mkt": mm["mkt"], "score": 0.0, "stories": []})
            o["score"] += pts * buzz * share * rec
            o["stories"].append({"title": show["title"], "url": show.get("url", ""), "source": show.get("source", ""),
                                 "time": show.get("time"), "n": nsrc, "level": pick[0], "strong": pick[1],
                                 "dart": bool(st.get("dart")), "gr": gr, "pts": round(pts * buzz * share * rec, 2)})
    for o in out.values():
        o["score"] = round(o["score"], 2)
        o["stories"].sort(key=lambda x: -abs(x["pts"]))
    return out


def _fmt_pct(v):
    return f"{v:+.1f}%" if v is not None else "-"


# ---------------------------------------------------------------- 중국 주요 뉴스
# 중국 관련 제목인지: '선전·상해·위안'은 다른 뜻(선전하다·상해 혐의·위안부)이 많아 빼고, 中 은 '中 증시'처럼 쓰일 때만
_CN_HINT = re.compile(r"중국|美中|미중|韓中|한중|中國|(?:^|[·,'\"‘“(\[])中(?=\s?[가-힣A-Za-z0-9])|"
                      r"\s中\s?(?=증시|경제|정부|당국|인민|수출|수입|관세|반도체|기업|외교|국방|매체|공산당|부양|소비|부동산|위안|"
                      r"상무부|외교부|국가|전기차|배터리|AI|희토류|제재|정책|경기|성장|GDP|물가|무역|시장|투자|은행|금리|증권|전인대|군|"
                      r"정상|주석|총리|시진핑|단체|관광|업체|빅테크|테크)|시진핑|習|베이징|상하이|홍콩|항셍|"
                      r"위안화|인민은행|인민銀|전인대|양회|한한령|China|Chinese|Beijing|Shanghai|Hong Kong|Xi Jinping|PBOC|\byuan\b",
                      re.I)
CN_TOPICS = [
    ("정책", 3, ["부양", "금리 인하", "금리인하", "지준율", "지급준비율", "유동성", "전인대", "양회", "정치국", "경제공작회의",
               "3중전회", "국무원", "인민은행", "인민銀", "특별국채", "재정", "소비 진작", "내수", "부동산 대책", "LPR", "보조금"]),
    ("미중", 3, ["관세", "수출 통제", "수출통제", "수출 규제", "희토류", "제재", "블랙리스트", "엔티티", "화웨이", "대만",
               "무역 협상", "무역협상", "무역 합의", "무역합의", "무역전쟁", "무역 전쟁", "정상회담", "트럼프", "시진핑", "習",
               "패권", "견제", "디커플링", "공급망", "美中", "미중"]),
    ("시장", 2, ["증시", "항셍", "상하이종합", "상해종합", "위안화", "급락", "폭락", "급등", "랠리", "최고치", "최저",
               "외국인", "자금 유출", "자금 유입"]),
    ("경제지표", 2, ["GDP", "성장률", "수출 증가", "수출 감소", "수출액", "수출입", "무역흑자", "PMI", "물가", "CPI", "PPI",
                 "디플레", "부동산", "소매판매", "산업생산", "실업률", "헝다", "비구이위안"]),
    ("한국 영향", 3, ["한국", "국내", "코스피", "韓", "수혜", "반사이익", "타격", "삼성", "하이닉스", "현대차", "LG", "포스코",
                  "화장품", "면세", "관광", "유커", "배터리", "2차전지", "철강", "석유화학", "조선", "디스플레이", "한한령", "K-"]),
]


_CN_GENERIC = {"중국", "中", "中國", "미중", "美中", "한중", "韓中", "증시", "경제", "시장", "주가", "상승", "하락", "급등", "급락",
               "전망", "우려", "기대", "정부", "발표", "강세", "약세", "한국", "국내", "미국", "美", "위안화", "뉴스", "속보", "종합"}


_CN_NAMES = re.compile("|".join(re.escape(n) for _, ko, _ in CN_STOCKS for n in ko if len(n) >= 3 or n.isascii())
                       + r"|알리바바|핀둬둬|화웨이|딥시크|DeepSeek|Huawei|Alibaba|Tencent|Xiaomi")


def is_china_news(title):
    t = str(title or "")
    return bool(_CN_HINT.search(t) or _CN_NAMES.search(t))


# 중국 뉴스가 한국 증시에 좋은지 나쁜지 (규칙, 위에서부터 처음 맞는 것). 대시보드(docs/index.html 의 CN_IMPACT)도 같은 표를 써요
CN_IMPACT = [
    (("수출 통제", "수출통제", "수출 규제", "수출규제", "통제 강화", "규제 강화", "규제법", "통제법", "봉쇄", "블랙리스트", "엔티티", "제재",
      "MATCH", "매치법", "반도체 규제", "규제 우려"), ("반도체", "칩", "AI", "장비", "HBM", "엔비디아"),
     -1, "반도체 부담(단기)",
     "미국이 중국 반도체를 더 죄면 삼성전자·SK하이닉스의 중국 공장 장비 반입과 중국 매출이 불확실해져 단기 부담이에요. "
     "중국 경쟁사를 묶어 둔다는 점에서 길게는 한국에 반사이익이라는 시각도 있어요.",
     ("통제 완화", "통제 해제", "통제 유예", "규제 완화", "규제 해제", "규제 유예", "규제 풀")),
    (("통제 완화", "통제 해제", "통제 유예", "규제 완화", "규제 해제", "규제 유예", "규제 풀"), ("반도체", "칩", "AI", "장비", "HBM", "엔비디아"), 1, "반도체 규제 완화",
     "대중국 반도체 규제가 풀리면 삼성전자·SK하이닉스의 중국 공장과 중국 매출 불확실성이 줄어요."),
    (("희토류",), ("통제", "제한", "금지", "중단", "무기화"), -1, "공급망 부담",
     "중국이 희토류 수출을 죄면 배터리·자동차·방산 부품 공급에 부담이에요."),
    (("관세",), ("인하", "유예", "철회", "면제", "완화"), 1, "관세 완화",
     "관세가 낮아지면 수출 비중이 큰 한국 증시에 좋은 신호예요.", ("인하 압박", "유예 종료", "유예 끝")),
    (("무역", "협상", "정상회담", "갈등"), ("합의", "타결", "휴전", "완화", "해빙", "진전"), 1, "미중 긴장 완화",
     "미중 갈등이 누그러지면 수출주와 한국 증시에 좋은 신호예요."),
    (("관세", "무역전쟁", "무역 전쟁"), ("인상", "부과", "폭탄", "보복", "맞불", "확대", "격화"), -1, "관세 부담",
     "관세가 오르면 수출 비중이 큰 한국 증시에 부담이에요."),
    (("대만", "남중국해"), ("군사", "훈련", "긴장", "포위", "무력"), -1, "지정학 불안",
     "대만 해협 긴장은 반도체 공급망과 투자 심리에 부담이에요."),
    (("동결", "주저", "보류", "미뤄", "미룬", "연기", "신중"), ("금리", "부양", "LPR", "지준율", "인하"), -1, "부양 지연",
     "중국이 금리를 묶어 두거나 부양을 미루면 중국 수요 회복이 늦어져 중국 관련 국내주(화학·철강·화장품)에 부담이에요."),
    (("단체관광", "한한령", "유커", "무비자"), ("",), 1, "중국 관광 수혜",
     "중국 관광객이 늘면 화장품·면세·카지노·여행주에 좋은 신호예요."),
    (("부양", "금리 인하", "금리인하", "지준율", "지급준비율", "유동성 공급", "특별국채", "소비 진작", "내수 진작", "보조금"), ("",), 1, "중국 경기 부양",
     "중국이 경기를 띄우면 중국 수요가 큰 화학·철강·화장품·자동차 부품에 좋은 신호예요.",
     ("동결", "주저", "보류", "미뤄", "미룬", "연기", "지연", "신중")),
    (("디플레", "경기 둔화", "성장률 둔화", "부동산 위기", "디폴트", "경기 침체", "수출 감소", "소비 부진", "내수 부진", "경기 부진", "경제 부진"), ("",), -1, "중국 경기 부진",
     "중국 경기가 약하면 중국에 많이 파는 한국 기업 실적에 부담이에요."),
]


def _rule_hit(rule, t):
    a, b = rule[0], rule[1]
    unless = rule[5] if len(rule) > 5 else ()
    return any(x in t for x in a) and any(x in t for x in b) and not any(x in t for x in unless)


def china_impact(text):
    """→ {"dir": -1|0|1, "label", "why"} (제목만 볼 때)"""
    t = str(text or "")
    for rule in CN_IMPACT:
        if _rule_hit(rule, t):
            return {"dir": rule[2], "label": rule[3], "why": rule[4]}
    return {"dir": 0, "label": "방향 뚜렷하지 않음", "why": "한국 증시에 좋을지 나쁠지 제목만으로는 뚜렷하지 않아요."}


# ---------------------------------------------------------------- 기사 첫머리 읽기 (제목만으로는 부족해서)
# 네이버 증권 뉴스는 기사마다 본문 첫 문장들(140~200자)을 같이 줘요. 키 없이 받을 수 있어요.
# 중국 소식과 같은 기사를 찾아 첫머리까지 읽고, '한국·삼성·코스피…'가 나오는 문장에서 좋다/걱정이다 표현을 세요.
NV_NEWS_MAIN = "https://m.stock.naver.com/front-api/news/category?category=mainnews&page={p}&pageSize=20"
NV_NEWS_WORLD = "https://api.stock.naver.com/news/worldNews?pageSize=20&page={p}"
NV_NEWS_STOCK = "https://api.stock.naver.com/news/stock/{code}?pageSize=20&page=1"
NV_NEWS_WSTOCK = "https://api.stock.naver.com/news/worldStock/{code}?pageSize=20&page=1"
LEAD_STOCKS = ("005930", "000660")   # 반도체·미중 소식이 가장 많이 붙는 종목
_TAG_RE = re.compile(r"<[^>]+>")


def _nv_time(v):
    dg = _digits(v)
    if len(dg) < 12:
        return None
    return int(datetime(int(dg[:4]), int(dg[4:6]), int(dg[6:8]), int(dg[8:10]), int(dg[10:12]),
                        int(dg[12:14] or 0) if len(dg) >= 14 else 0, tzinfo=KST).timestamp())


def _clean(t):
    return " ".join(htmllib.unescape(_TAG_RE.sub(" ", str(t or ""))).split())


def parse_naver_news(obj):
    """네이버 증권 뉴스 응답(주요뉴스·해외증시·종목 뉴스, 묶음 포함) → [{title, body, office, time, url}]"""
    out = []

    def walk(o, depth=0):
        if depth > 4 or o is None:
            return
        if isinstance(o, dict):
            if o.get("title") or o.get("tit"):
                title = _clean(o.get("titleFull") or o.get("title") or o.get("tit"))
                body = _clean(o.get("body") or o.get("subcontent"))
                if title:
                    oid, aid = o.get("officeId"), o.get("articleId")
                    out.append({"title": title, "body": body, "office": _clean(o.get("officeName") or o.get("ohnm")),
                                "time": _nv_time(o.get("datetime") or o.get("dt")),
                                "url": f"https://n.news.naver.com/mnews/article/{oid}/{aid}" if oid and aid else ""})
                return
            for k in ("result", "items", "list", "newsList"):
                if k in o:
                    walk(o[k], depth + 1)
        elif isinstance(o, list):
            for x in o:
                walk(x, depth + 1)
    walk(obj)
    return out


_KR_SUBJ = ("한국", "국내", "韓", "삼성", "SK하이닉스", "하이닉스", "삼전닉스", "코스피", "코스닥", "우리 기업", "국내 기업",
            "반도체 수출", "K-", "현대차", "LG")
_POS_CUE = ("긍정적", "호재", "수혜", "반사이익", "기회", "개선", "회복", "탄력", "훈풍", "숨통", "기대감", "반등", "최악은 지나", "저점",
            "눈여겨볼", "유리")
_NEG_CUE = ("부정적", "악재", "타격", "불똥", "우려", "부담", "불확실", "차질", "제동", "위축", "둔화", "리스크", "경고", "직격탄",
            "먹구름", "비상", "긴장", "불리")
# '우려 해소', '부담 완화', '타격은 제한적' 처럼 걱정 표현이 풀렸다는 말은 좋은 쪽으로 (또는 빼요)
_CUE_FLIP = re.compile(r"(우려|부담|불확실성?|리스크|긴장|악재)[가-힣\s]{0,10}?(해소|완화|덜|줄어|걷히|진정|지나|끝)")
_CUE_MUTE = re.compile(r"(영향|타격|충격|부담)[가-힣\s]{0,4}?(제한적|크지 않|미미|적을)"
                       r"|((우려|둔화|부담|약세|악재|리스크|긴장|불확실성?)\s*){1,3}(에도|속에도|불구)")
# '회복이 늦어질', '개선은 어려울' 처럼 좋은 말이 막혔다는 말은 걱정 쪽으로
_CUE_BLOCK = re.compile(r"(회복|개선|반등|수혜|기대감?)[가-힣\s]{0,6}?(늦어|지연|더딜|어려|불투명|제한|꺾)")
_SENT = re.compile(r"(?<=[.!?…])\s+|(?<=다\.)|\n")


def kr_cues(texts, heads=()):
    """한국 관련 문장의 좋다/걱정이다 표현 → (좋은 쪽 낱말들, 걱정 낱말들, 점수).
    본문 문장은 한국·삼성·코스피… 가 나올 때만 1점씩, 제목은 그런 말이 없어도 0.5점씩 세요."""
    pos, neg, score = [], [], 0.0
    for t, is_head in [(x, True) for x in heads] + [(x, False) for x in texts]:
        for sent in _SENT.split(str(t or "")):
            kr = any(k in sent for k in _KR_SUBJ)
            if not kr and not is_head:
                continue
            w = 1.0 if kr else 0.5
            for m_ in _CUE_FLIP.finditer(sent):
                pos.append(m_.group(1) + " " + m_.group(2))
                score += w
            for m_ in _CUE_BLOCK.finditer(sent):
                neg.append(m_.group(1) + " " + m_.group(2))
                score -= w
            sent = _CUE_BLOCK.sub(" ", _CUE_MUTE.sub(" ", _CUE_FLIP.sub(" ", sent)))
            p_ = [c for c in _POS_CUE if c in sent]
            n_ = [c for c in _NEG_CUE if c in sent]
            pos += p_
            neg += n_
            score += w * (len(p_) - len(n_))
    return pos, neg, score


def china_read(titles, leads):
    """중국 소식 해석 v2: 제목들 + 기사 첫머리(leads). 주제 규칙(CN_IMPACT)과 기사가 한국에 대해 쓴 표현을 함께 봐요.
    → {"dir", "label", "why", "conf"(높음/보통/낮음/엇갈림), "read"(읽은 첫머리 수), "cues", "src", "v": 2}"""
    themes = []
    for rule in CN_IMPACT:      # 화면에 보이는 대표 제목이 가장 무겁게. 낱말은 한 제목·한 기사 안에 같이 있을 때만 (여러 제목을 이어 붙이면 없는 뜻이 생겨요)
        w = (1.5 if titles and _rule_hit(rule, titles[0]) else 1.0 if any(_rule_hit(rule, x) for x in titles[1:])
             else 0.6 if any(_rule_hit(rule, x["title"] + " " + x["body"]) for x in leads) else 0)
        if w:
            themes.append((rule[2] * w, rule[3], rule[4]))
    themes.sort(key=lambda x: -abs(x[0]))
    th = themes[0] if themes else None
    mixed_theme = bool(th and any(x[0] * th[0] < 0 and abs(x[0]) >= 0.6 for x in themes[1:]))
    pos, neg, krs = kr_cues([x["title"] + ". " + x["body"] for x in leads], heads=list(titles[:4]))
    kr = _clip(krs, -3, 3)
    final = (th[0] if th else 0) + 0.5 * kr
    mixed = mixed_theme or (th and kr and th[0] * kr < 0 and abs(kr) >= 1) or (not th and pos and neg and abs(kr) < 2)
    d = (1 if final > 0 else -1) if abs(final) >= 0.5 else 0
    conf = "엇갈림" if mixed else "높음" if abs(final) >= 1.5 else "보통" if abs(final) >= 0.8 else "낮음"
    if th:
        label, why = th[1], th[2]
    elif d:
        label = "기사: 한국에 " + ("긍정" if d > 0 else "부담")
        why = "기사가 한국 쪽에 대해 " + ("좋게 보는" if d > 0 else "걱정하는") + " 표현을 써요."
    else:
        label, why = "방향 뚜렷하지 않음", "한국 증시에 좋을지 나쁠지 뚜렷하지 않아요."
    if th and d * th[0] < 0:      # 주제는 부담인데 기사 말투는 반대: 어느 쪽이라고 말하지 않아요
        d, mixed, conf = 0, True, "엇갈림"
    if mixed:
        label += " · 시각 엇갈림"
    ev = []
    if leads:
        ev.append(f"기사 첫머리 {len(leads)}건까지 읽었어요")
    if pos or neg:
        ev.append("한국 관련 문장에 " + " · ".join(
            ([f"좋게 보는 말 {', '.join(dict.fromkeys(pos))}"] if pos else []) +
            ([f"걱정하는 말 {', '.join(dict.fromkeys(neg).keys())}"] if neg else [])))
    if mixed:
        ev.append("좋게 보는 시각과 걱정하는 시각이 함께 있어요")
    return {"dir": d, "label": label, "why": why + (" (" + " · ".join(ev) + ")" if ev else ""), "conf": conf,
            "read": len(leads), "cues": {"pos": list(dict.fromkeys(pos))[:4], "neg": list(dict.fromkeys(neg))[:4]},
            "src": [{"office": x["office"], "url": x["url"]} for x in leads[:3]], "v": 2}


_KEY_NORM = [(re.compile(r"수출\s?통제|수출\s?규제|통제\s?강화|규제\s?강화|통제법|규제법|매치법|봉쇄"), "수출통제"),
             (re.compile(r"AI\s?칩|AI\s?반도체|인공지능\s?반도체|첨단\s?반도체|AI칩"), "AI반도체"),
             (re.compile(r"삼전닉스|삼성·SK|삼전·하닉|삼성전자와 SK하이닉스|삼성과 SK"), "삼성SK"),
             (re.compile(r"대출우대금리|LPR"), "LPR")]


def _key_tokens(text):
    t = str(text or "")
    keys = {k for rx, k in _KEY_NORM if rx.search(t)}
    return keys | (news_tokens(t) - _CN_GENERIC)


def _theme_of(text):
    for rule in CN_IMPACT:
        if _rule_hit(rule, text):
            return rule[3]
    return None


def match_leads(titles, lead_feats, idf, limit=4):
    """소식과 같은 내용의 기사(첫머리)를 찾아요. 세 가지 중 하나면 같은 기사로 봐요:
    ① 제목이 비슷함 ② 같은 주제(예: 반도체 통제)이면서 핵심 낱말이 하나 넘게 겹침 ③ 핵심 낱말이 둘 넘게, 짧은 쪽의 30% 넘게 겹침"""
    fs = [news_feat(t) for t in titles[:8]]
    st_keys = set().union(*[_key_tokens(t) for t in titles[:8]]) if titles else set()
    st_theme = _theme_of(" ".join(titles[:8]))
    strong, weak = [], []   # 제목이 비슷하거나 같은 주제인 기사를 먼저, 낱말만 겹치는 기사는 자리가 남을 때만
    for row in lead_feats:
        lf, it = row[0], row[1]
        lk, lth = (row[2], row[3]) if len(row) > 3 else (_key_tokens(it["title"] + " " + it.get("body", "")[:120]),
                                                          _theme_of(it["title"] + " " + it.get("body", "")))
        same = st_keys & lk
        if any(news_same_f(f, lf, idf) for f in fs) or (st_theme and lth == st_theme and len(same) >= 2):
            strong.append(it)
            if len(strong) >= limit:
                break
        elif len(same) >= 3 and len(same) >= 0.3 * min(len(st_keys), len(lk)):
            weak.append(it)
    return (strong + weak)[:limit]


def china_rank(stories, index, ts, show=8, name_of=None, held_names=(), leads=()):
    """묶인 소식 중 중국 관련만 골라 중요도 순으로. 같은 사건을 다르게 쓴 묶음은 한 번 더 합치고,
    중요도 = 보도 매체 수 + 주제(정책·미중·시장·지표·한국 영향) + 나온 종목 수, 오래될수록 깎아요.
    한 곳만 보도했고 주제도 약하면 빼요."""
    cands = []
    for st in stories:
        h, items = st["head"], st["items"]
        cn_n = sum(1 for it in items[:8] if is_china_news(it.get("title")))
        # 대표 제목이 중국 이야기이거나, 묶인 기사 절반 넘게가 중국 이야기일 때만 (한 건만 중국을 언급한 묶음은 빼요)
        if not (is_china_news(h.get("title")) or (cn_n >= 2 and cn_n >= 0.5 * min(8, len(items)))):
            continue
        last = h.get("last") or h.get("time") or 0
        if not last or ts - last > 30 * 3600:
            continue
        cands.append({"h": h, "items": list(items), "n": int(h.get("nsrc", 1) or 1), "last": last, "more": 0,
                      "tok": news_tokens(h.get("title", "")) - _CN_GENERIC})
    cands.sort(key=lambda c: (-c["n"], -c["last"]))
    groups = []
    # 핵심 단어 2개 이상, 짧은 쪽의 1/3 이상 겹치고 18시간 안이면 같은 사건으로 봐요
    for c in cands:
        for g in groups:
            same = c["tok"] & g["tok"]
            if len(same) >= 2 and len(same) >= min(len(c["tok"]), len(g["tok"])) / 3 and abs(c["last"] - g["last"]) <= 18 * 3600:
                g["n"] += c["n"]
                g["more"] += 1
                g["items"] += c["items"]
                g["last"] = max(g["last"], c["last"])
                break
        else:
            groups.append(c)
    out = []
    lead_list = sorted(leads or [], key=lambda x: -(x.get("time") or 0))
    idf_all = news_idf([it.get("title", "") for g in groups for it in g["items"][:8]] + [x["title"] for x in lead_list]) if lead_list else None
    # (글자 조각, 기사, 핵심 낱말, 주제) 를 한 번만 계산해 둬요 (기사 묶음 자체는 저장되니 건드리지 않아요)
    lead_feats = [(news_feat(x["title"]), x, _key_tokens(x["title"] + " " + x.get("body", "")[:120]),
                   _theme_of(x["title"] + " " + x.get("body", ""))) for x in lead_list]
    for g in groups:
        h = g["h"]
        text = " ".join(it.get("title", "") for it in [h] + g["items"][:8])
        tags, topical = [], 0
        for tag, w, words in CN_TOPICS:
            if any(x in text for x in words):
                tags.append(tag)
                topical += w
        if g["n"] < 2 and topical < 5:
            continue
        found, codes = [], []
        for it in g["items"][:8]:
            for _, _, nm, code, mkt in index.find(it.get("title", "")):
                nm = name_of(code, mkt, nm) if name_of else nm
                if nm not in found:
                    found.append(nm)
                    codes.append([code, mkt])
        titles = [h.get("title", "")] + [it.get("title", "") for it in g["items"][:8] if it.get("title") != h.get("title")]
        lds = match_leads(titles, lead_feats, idf_all) if lead_feats else []
        age = (ts - g["last"]) / 3600
        imp = 2 * min(g["n"], 8) + topical + min(3, len(found)) + (1 if h.get("level") in ("good", "danger") else 0)
        out.append({"title": h.get("title", ""), "url": h.get("url", ""), "source": h.get("source", ""), "time": g["last"],
                    "n": g["n"], "more": g["more"], "level": h.get("level", "info"), "tags": tags, "names": found[:4],
                    "impact": china_read(titles, lds), "codes": codes[:4],
                    "held": [nm for nm in found if nm in held_names], "imp": round(imp / (1 + age / 10), 1)})
    out.sort(key=lambda x: -x["imp"])
    return out[:show]


# ---------------------------------------------------------------- 세계 이슈 (전쟁·공습처럼 갑자기 터지는 지정학 사건)
# 이미 받아 둔 경제 뉴스·중국 뉴스·네이버 증권 기사 제목에서 '어디서(지역) + 무슨 일(공습·교전·휴전…)'을 읽어요. 따로 요청을 늘리지 않아요.
# 서로 다른 매체 3곳 이상이 24시간 안에 다뤄야 이슈로 보고, 오래 이어진 일은 가볍게 봐요. 화면은 여기서 고른 이슈(market.json 의 now.world)를 그대로 보여줘요.
# 대만·남중국해는 중국 뉴스의 '지정학 불안'(CN_IMPACT)에서 보기 때문에 여기서는 빼요 (두 번 세지 않게).
_W_EDGE = r"(?:^|(?<=[\s,·'\"‘“\[(…]))"
WORLD_PLACES = [(k, nm, re.compile(rx, re.I)) for k, nm, rx in (
    ("쿠바", "쿠바", r"쿠바|[아하]바나(?=[\s항·,'’”\"]|$)|\bCuba|\bHavana"),
    ("베네수엘라", "베네수엘라", r"베네수엘라|카라카스|\bVenezuela"),
    ("중동", "이란", r"(?<![가-힣])이란(?!성|\s?(?:말|것|게|무엇|이름))|테헤란|호르무즈|\bIran"),
    ("중동", "이스라엘", r"이스라엘|가자지구|하마스|헤즈볼라|레바논|\bIsrael|\bGaza"),
    ("중동", "예멘·홍해", r"홍해|후티|예멘"),
    ("중동", "중동", r"중동|시리아|이라크|사우디|카타르|바레인|쿠웨이트|\bUAE\b|아랍에미리트"),
    ("러우", "우크라이나", r"우크라|키이우|러·우|러우(?=\s)|\bUkrain"),
    ("러우", "러시아", r"러시아|모스크바|크렘린|푸틴|" + _W_EDGE + r"러(?=[\s,·])|\bRussia"),
    ("북한", "북한", r"북한|평양|김정은|" + _W_EDGE + r"北(?=[\s,·가-힣])|\bNorth Korea"),
    ("인도·파키스탄", "인도·파키스탄", r"파키스탄|카슈미르"),
    ("나토", "나토", r"나토(?=[\s,·]|$)|폴란드|발트\s?3국|\bNATO\b"),
    ("그린란드", "그린란드", r"그린란드"), ("파나마", "파나마", r"파나마"), ("콜롬비아", "콜롬비아", r"콜롬비아"), ("멕시코", "멕시코", r"멕시코"),
)]
WORLD_ACTS = [(nm, re.compile(rx, re.I)) for nm, rx in (      # 앞에 있을수록 구체적인 말
    ("침공", r"침공|지상군\s?투입|상륙\s?작전"),
    ("공습", r"공습|폭격|(?:정밀|선제|공중)\s?타격|air\s?strike"),
    ("미사일·드론 공격", r"(?:미사일|드론|로켓)[을를로으]{0,2}\s?(?:공격|발사|타격|세례)"),
    ("교전", r"교전(?!국)|포격|(?:무력|군사적?)\s?충돌|격추|피격|총격전"),
    ("봉쇄", r"(?:해상|해협|항구|호르무즈)\s?(?:해협\s?)?봉쇄"),
    ("공격", r"군사\s?(?:작전|행동|개입)|공격(?!수|적|진|력|형|축구|투자|경영|영업|용|성)|타격(?=\s?(?:작전|임박|개시|감행|명령|승인))"),
    ("전쟁", r"전쟁|전면전|확전|참전|선전포고"),
)]
_W_CALM = re.compile(r"휴전|종전\s?(?:협상|합의|선언|논의|기대|협정|안\b|임박|회담|협의)|정전\s?(?:협정|합의|협상)|평화\s?(?:협정|협상|합의|회담)|철군|긴장\s?완화")
_W_CALMOFF = re.compile(r"(?:휴전|종전|정전|평화)[가-힣\s]{0,8}?(?:깨|파기|위반|거부|무산|결렬|불발|난항|좌초|일축|불투명)|협상[가-힣\s]{0,4}?(?:결렬|무산|중단)")
# 아직 벌어지지 않은 일: '공습 경고', '공격 가능성', '전쟁 우려'처럼 사건 말 바로 뒤에 올 때만
_W_MAYBE = re.compile(r"^[\s'\"”’)]{0,2}(?:을|를|의|이|가|도|할|하면|당하면)?\s?(?:(?:재개|확대|개시|감행)[을를도]?\s?)?(?:심각하게\s?)?(?:가능|경고|위협|임박|검토|고려|고심|저울질|만지작|초읽기|준비|우려|계획|대비|시사|시나리오|예고|땐|시\s|불사|엄포|채비|훈련|공포|긴장|리스크|위기)")
# 진짜 전쟁이 아닌 말은 지우고 읽어요
_W_META = re.compile(r"(?:무역|관세|통상|가격|반도체|칩|기술|특허|환율|화폐|통화|인재|AI|에이아이|자원|희토류|쩐의|보조금|요금|배달|점유율|플랫폼|상속|경영권|여론|정보|문화|역사|입법|법정|입시|금리|패권|광고|유통|할인|배터리|총성\s?없는)\s?전쟁|"
                     r"전쟁\s?(?:기념|고아|영웅|유공|추모)|한국전쟁|6[·.]25|베트남\s?전쟁|걸프\s?전쟁|미사일\s?위기")
_W_NOISE = re.compile(r"해킹|해커|사이버|게임|영화|드라마|다큐|예능|월드컵|축구|야구|배구|올림픽|주년|참전\s?용사|유해\s?발굴|\d\s?대\s?\d|K-?방산\s?전시|공매도|행동주의")
WORLD_NAME = {"러우": "러시아·우크라이나"}


def world_read(title):
    """제목 하나 → {"key"(지역), "name", "kind"(무슨 일), "dir"(-1 긴장·1 완화), "maybe"(아직 가능성), "mild"} 또는 None"""
    raw = str(title or "")
    t = _W_META.sub(" ", raw)
    if _W_NOISE.search(raw):
        return None
    places = [(m_.start(), m_.end(), k, nm) for k, nm, rx in WORLD_PLACES for m_ in rx.finditer(t)]
    if not places:
        return None
    act = next(((nm, m_) for nm, rx in WORLD_ACTS for m_ in [rx.search(t)] if m_), None)
    off, calm = _W_CALMOFF.search(t), _W_CALM.search(t)
    if calm and not off and (not act or calm.start() > act[1].start()):     # '공습 멈추고 휴전 합의' → 완화, '휴전 하루 만에 공습' → 긴장
        kind, m_, d = "휴전 움직임", calm, 1
    elif act:
        kind, m_, d = act[0], act[1], -1
    elif off:
        kind, m_, d = "휴전 난항", off, -1
    else:
        return None
    before = [x for x in places if x[1] <= m_.end()]     # 사건 말 바로 앞의 지역 ('러시아, 쿠바 공습 규탄' → 쿠바)
    pl = max(before, key=lambda x: x[1]) if before else min(places, key=lambda x: x[0])
    return {"key": pl[2], "name": pl[3], "kind": kind, "dir": d,
            "maybe": bool(d < 0 and _W_MAYBE.search(t[m_.end():m_.end() + 12])),
            "mild": pl[2] == "북한" and kind == "미사일·드론 공격" and "발사" in m_.group(0)}


def world_rank(arts, ts, mem, show=3):
    """기사들 → 지금 시장이 신경 쓸 세계 이슈 (큰 것부터). mem 은 이슈가 언제 시작됐는지 기억하는 칸이에요.
    점수: 다룬 매체 3곳 0.6 · 5곳 0.9 · 10곳 1.2 → 시작 24시간 뒤엔 60%, 사흘 뒤엔 30% → 아직 가능성이면 절반."""
    rows, seen = {}, set()
    for a in arts:
        tm = a.get("time") or a.get("first_seen") or a.get("seen")
        if not tm or not -3600 <= ts - tm <= 36 * 3600:
            continue
        r = world_read(a.get("title"))
        if not r:
            continue
        src = (a.get("source") or a.get("office") or "").strip() or a["title"][:20]
        k = (r["key"], src, re.sub(r"\W", "", a["title"])[:24])
        if k not in seen:
            seen.add(k)
            rows.setdefault(r["key"], []).append((tm, src, a, r))
    out = []
    for key, rs in rows.items():
        day = [x for x in rs if ts - x[0] <= 24 * 3600]
        n = len({x[1] for x in day})
        if n < 3:
            continue
        good = {x[1] for x in day if x[3]["dir"] > 0}
        bad = {x[1] for x in day if x[3]["dir"] < 0}
        d = 1 if len(good) > len(bad) else -1
        # 언제 시작됐나: 처음 잡힌 때부터 세되, 잠잠하던 일이 갑자기 커지면(최근 12시간 매체 수가 그 전의 2.5배) 새 일로 봐요.
        # '공습 검토' 같은 가능성 기사는 빼고 실제로 벌어진 보도만 견줘서, 말로만 있던 일이 실제 공격이 되면 그때부터 다시 세요
        hit = [x for x in rs if x[3]["dir"] == d and not x[3]["maybe"]]
        near = {x[1] for x in hit if ts - x[0] <= 12 * 3600}
        old = {x[1] for x in hit if ts - x[0] > 12 * 3600}
        st = mem.setdefault(key, {"since": min(x[0] for x in rs)})
        turned = st.get("d") not in (None, d) and len(near) >= 3        # 공격 ↔ 휴전으로 방향이 바뀜
        if turned or (len(near) >= 6 and len(near) >= 2.5 * max(1, len(old)) and ts - st["since"] > 12 * 3600):
            st["since"] = min(x[0] for x in hit if ts - x[0] <= 12 * 3600)
        st["last"], st["d"] = int(ts), d
        side = [x for x in day if x[3]["dir"] == d]
        real = [x for x in side if not x[3]["maybe"]]
        maybe = d < 0 and len(real) < 0.4 * len(side)
        pool = side if maybe or not real else real

        def top(vals):
            vals = list(vals)
            return max(dict.fromkeys(vals), key=vals.count)
        name = WORLD_NAME.get(key) or top(x[3]["name"] for x in pool)
        mild = all(x[3]["mild"] for x in pool)       # 북한 미사일 발사: 자주 있는 일이라 절반만
        kind = top(x[3]["kind"] for x in pool)
        # 대표 기사: 다른 제목들과 낱말이 가장 많이 겹치는 것 (이름과 사건이 제목에 다 들어 있는 것을 먼저)
        toks = [news_tokens(x[2]["title"]) for x in pool]
        cnt = {}
        for tk in toks:
            for w in tk:
                cnt[w] = cnt.get(w, 0) + 1
        best = max(range(len(pool)), key=lambda i: ((pool[i][3]["kind"] == kind and not pool[i][3]["maybe"]) or maybe,
                                                    sum(min(cnt[w], 12) for w in toks[i]) / (4 + len(toks[i])), pool[i][0]))
        h = pool[best][2]
        age = ts - st["since"]
        p = (1.2 if n >= 10 else 0.9 if n >= 5 else 0.6) * (1 if age <= 24 * 3600 else 0.6 if age <= 72 * 3600 else 0.3)
        p *= (0.7 if d > 0 else 1) * (0.5 if maybe else 1) * (0.5 if mild else 1)
        if min(len(good), len(bad)) > 0.6 * max(len(good), len(bad)):
            p *= 0.6         # 공격과 휴전 소식이 섞여 있어요
        out.append({"key": key, "label": f"{name} {'미사일 발사' if mild else kind}" + (" 우려" if maybe else ""), "dir": d, "p": round(d * p, 2), "n": n,
                    "kind": kind, "mild": mild, "maybe": maybe, "since": int(st["since"]), "title": h["title"], "url": h.get("url", ""),
                    "source": h.get("source") or h.get("office") or "", "time": int(pool[best][0])})
    for k in [k for k, v in mem.items() if ts - v.get("last", ts) > 72 * 3600]:
        del mem[k]
    out.sort(key=lambda x: (-abs(x["p"]), -x["n"]))
    return out[:show]


# ---- 세계 이슈 → 종목 점수. 과거 공습·침공이 시작된 14번과 휴전·종전 합의 5번에, 그 종목이 시장(시가총액 가중)보다 나았는지 봤어요.
# 공격: 2017-04 시리아 · 2018-04 시리아 · 2019-09 사우디 정유시설 · 2020-01 솔레이마니 · 2022-02 우크라이나 · 2023-10 하마스 · 2024-04 이란/이스라엘(2번)
#       · 2024-10 이란 · 2025-06 이란(2번) · 2026-01 베네수엘라 · 2026-03 이란 전쟁 · 2026-07 공습 재개
# 완화: 2020-01 · 2025-06 · 2025-10 · 2026-04 · 2026-06
# 오르는 쪽은 첫 거래일 시작 값에 거의 다 반영되고 그 뒤로는 이득이 없었어요. 그래서 국내 장이 열리기 전에만 점수를 주고, 첫 거래일부터는 0점이에요.
# 석유화학·항공·해운은 첫 거래일 뒤 닷새에도 뒤처져서 조금 빼요. 완화는 사례가 5번뿐이라 점수를 작게 잡았어요.
WAR_GROUPS = {   # 묶음: (공격 · 첫 거래일 전 점수, 공격 · 첫 거래일부터, 완화 · 전, 완화 · 부터, 공격 14번 중 첫 거래일에 시장보다 오른 횟수)
    "정유": (8, 0, -3, 0, 14), "석유 유통": (12, 0, -6, -3, 12), "가스": (4, 0, -3, 0, 10), "방산": (10, 0, -6, -4, 11),
    "방산 소형주": (8, 0, -4, 0, 10), "석유화학": (-12, -10, 0, 0, 4), "항공": (-8, -4, 0, 0, 4), "해운": (0, -5, -4, 0, 7)}
WAR_OIL = ("중동", "러우", "베네수엘라")          # 기름값까지 움직이는 지역. 나머지 지역은 방산만, 점수는 절반만 봐요
WAR_DAYS = 5
# 작은 회사들은 한 달 안에 대부분 되돌렸어요: 첫 거래일 종가 → 20거래일 뒤 (시장 대비 평균 %, 14번 중 나은 횟수)
WAR_FADE = {"석유 유통": (-10.1, 3), "방산 소형주": (-3.2, 3)}
# 코드: (묶음, [공격: 횟수, 첫날 평균 %, 이긴 횟수, 전날→닷새 %, 횟수, 첫날 시작 값→닷새 %, 횟수, 첫날 종가→닷새 %, 횟수], [완화: 같은 칸])
WAR_STOCKS = {
    "010950": ("정유", [14, 5.5, 12, 1.9, 7, -1.5, 4, -3.2, 3], [5, -4.3, 1, -6.4, 0, -3.9, 1, -2.0, 2]),               # S-Oil
    "096770": ("정유", [14, 0.8, 8, 3.3, 8, 1.4, 7, 2.7, 8], [5, -4.7, 0, -0.9, 2, 1.2, 2, 3.8, 2]),                    # SK이노베이션
    "078930": ("정유", [14, 2.6, 12, 1.1, 9, -0.4, 7, -1.5, 5], [5, -2.0, 0, -3.4, 2, -1.6, 2, -1.5, 2]),               # GS
    "024060": ("석유 유통", [14, 19.1, 13, 25.2, 12, 11.9, 12, 4.4, 7], [5, -19.7, 0, -24.6, 0, -7.4, 0, -5.7, 0]),       # 흥구석유
    "000440": ("석유 유통", [14, 16.3, 12, 11.9, 11, 3.0, 8, -3.6, 5], [5, -15.8, 0, -17.3, 0, -2.3, 2, -1.7, 2]),        # 중앙에너비스
    "004090": ("석유 유통", [14, 16.9, 11, 13.2, 11, 4.9, 8, -2.8, 5], [5, -15.4, 0, -19.6, 0, -6.1, 1, -4.7, 1]),        # 한국석유
    "014530": ("석유 유통", [14, 9.4, 11, 6.2, 7, 1.2, 7, -2.9, 6], [5, -11.7, 0, -14.8, 0, -5.4, 2, -3.7, 2]),           # 극동유화
    "036460": ("가스", [14, 1.5, 8, 1.6, 7, 0.3, 6, 0.1, 6], [5, -1.9, 1, -3.1, 1, -1.2, 2, -1.2, 2]),                  # 한국가스공사
    "018670": ("가스", [14, 3.7, 10, 1.5, 7, -0.5, 5, -1.8, 5], [5, -5.0, 0, -7.3, 1, -2.7, 1, -2.3, 1]),               # SK가스
    "017940": ("가스", [14, 1.8, 10, 0.6, 9, -0.4, 6, -1.2, 5], [5, -3.5, 0, -6.0, 1, -4.0, 1, -2.4, 1]),               # E1
    "012450": ("방산", [14, 2.5, 9, 4.5, 7, 2.1, 7, 1.8, 7], [5, -5.6, 0, -11.9, 0, -8.3, 1, -6.4, 0]),                 # 한화에어로스페이스
    "272210": ("방산", [11, 4.3, 8, 10.7, 8, 7.6, 6, 6.1, 7], [5, -7.8, 0, -16.6, 0, -11.8, 0, -9.2, 0]),               # 한화시스템
    "079550": ("방산", [14, 5.5, 12, 8.9, 7, 4.8, 7, 3.0, 8], [5, -8.0, 0, -13.9, 0, -8.2, 1, -6.2, 1]),                # LIG디펜스앤에어로스페이스
    "064350": ("방산", [14, 2.4, 11, 2.8, 7, 0.6, 7, 0.5, 7], [5, -4.4, 1, -8.0, 1, -4.7, 1, -3.8, 2]),                 # 현대로템
    "047810": ("방산", [14, 1.9, 11, 2.6, 9, 1.6, 7, 0.7, 7], [5, -3.2, 1, -8.5, 0, -6.4, 0, -5.3, 0]),                 # 한국항공우주
    "103140": ("방산", [14, 4.6, 10, 4.9, 9, 1.3, 6, 0.2, 6], [5, -5.6, 0, -9.9, 1, -5.3, 1, -4.4, 1]),                 # 풍산
    "065450": ("방산 소형주", [14, 9.4, 10, 6.2, 8, 1.9, 7, -2.6, 7], [5, -11.4, 0, -15.0, 0, -4.9, 1, -3.8, 1]),          # 빅텍
    "013810": ("방산 소형주", [14, 7.2, 10, 2.5, 6, -0.8, 5, -4.1, 3], [5, -8.9, 0, -14.2, 0, -6.8, 2, -5.8, 0]),          # 스페코
    "010820": ("방산 소형주", [14, 5.0, 9, 4.6, 8, 0.5, 5, -0.3, 7], [5, -8.0, 1, -5.2, 1, 2.3, 1, 2.6, 1]),               # 퍼스텍
    "005870": ("방산 소형주", [14, 5.1, 8, 3.1, 5, 0.3, 4, -2.3, 4], [5, -8.7, 0, -13.3, 0, -6.8, 2, -4.9, 2]),            # 휴니드
    "024740": ("방산 소형주", [14, 7.4, 11, 7.2, 9, 3.6, 8, -0.2, 6], [5, -10.7, 0, -11.9, 1, -2.7, 1, -1.2, 2]),          # 한일단조
    "011170": ("석유화학", [14, -0.9, 5, -5.3, 2, -5.5, 1, -4.6, 2], [5, -1.6, 1, -4.2, 2, -3.5, 2, -2.5, 2]),            # 롯데케미칼
    "051910": ("석유화학", [14, -1.2, 6, -2.6, 3, -2.4, 3, -1.5, 5], [5, -1.5, 1, 2.1, 3, 2.2, 3, 3.3, 3]),               # LG화학
    "011780": ("석유화학", [14, -0.4, 8, -1.2, 6, -2.4, 5, -0.9, 6], [5, -2.1, 0, -3.1, 2, -1.9, 2, -1.1, 3]),            # 금호석유화학
    "006650": ("석유화학", [14, -1.9, 3, -5.7, 2, -6.1, 0, -4.0, 2], [5, -0.4, 3, -1.0, 3, -1.5, 3, -0.6, 2]),            # 대한유화
    "003490": ("항공", [14, -0.8, 5, -2.4, 4, -1.6, 4, -1.6, 5], [5, 1.0, 3, -1.3, 2, -1.0, 2, -2.2, 1]),               # 대한항공
    "020560": ("항공", [14, -0.3, 6, -2.6, 4, -2.1, 4, -2.3, 2], [5, -2.2, 2, -3.9, 0, -2.9, 1, -1.5, 1]),              # 아시아나항공
    "089590": ("항공", [14, -1.1, 4, -3.3, 1, -2.3, 3, -2.2, 3], [5, -1.3, 2, -5.0, 1, -4.5, 1, -3.6, 0]),              # 제주항공
    "272450": ("항공", [13, -1.3, 4, -2.2, 3, -1.3, 4, -0.8, 5], [5, -0.9, 2, -2.9, 2, -2.8, 1, -2.0, 1]),              # 진에어
    "091810": ("항공", [12, -1.5, 3, -2.8, 3, -1.8, 4, -1.2, 5], [5, -1.0, 3, -3.1, 1, -3.5, 1, -2.1, 1]),              # 트리니티항공
    "011200": ("해운", [14, 2.8, 10, 1.5, 8, -0.5, 7, -1.1, 4], [5, -4.7, 1, -6.5, 0, -4.2, 1, -1.9, 2]),               # HMM
    "028670": ("해운", [14, 2.9, 10, 0.2, 7, -1.3, 6, -2.5, 6], [5, -4.7, 0, -6.9, 0, -4.8, 0, -2.2, 1]),               # 팬오션
    "005880": ("해운", [14, 3.8, 7, -1.0, 4, -3.9, 3, -4.3, 2], [5, -3.9, 0, -3.7, 1, -0.4, 2, 0.1, 2]),                # 대한해운
    "003280": ("해운", [14, 7.2, 7, 2.8, 6, -2.3, 7, -3.7, 6], [5, -11.4, 1, -11.9, 1, -1.3, 4, -0.1, 2]),              # 흥아해운
}
# 유가가 하루에 크게 움직인 다음 거래일 (2014~2026년): 묶음: {기준 %: (며칠, 시장보다 높게 시작 %, 시작한 값보다 내려 끝남 %, 첫날 시장 대비 %)}
OIL_GROUPS = {"정유": {5: (92, 89, 60, 0.9), 3: (267, 79, 54, 0.7), -3: (311, 19, 55, -0.6), -5: (109, 20, 50, -0.8)},
              "석유 유통": {5: (92, 78, 71, 1.4), 3: (267, 72, 60, 1.3), -3: (311, 33, 52, -0.8), -5: (109, 31, 43, -1.2)},
              "항공": {5: (92, 33, 50, -0.3), 3: (267, 35, 51, -0.2), -3: (311, 64, 48, 0.8), -5: (109, 67, 44, 1.0)}}


def world_k(since, kdays):
    """그 일이 터진 뒤 국내 장이 며칠 열렸나 (0 = 아직 안 열림). kdays: 코스피가 거래된 날짜(YYYYMMDD) 목록"""
    n = 0
    for d in kdays[-30:]:
        end = datetime.strptime(str(d), "%Y%m%d").replace(hour=15, minute=30, tzinfo=KST).timestamp()
        n += end > since
    return n


def world_fx(items, kdays, oil=None):
    """세계 이슈 → 종목별 영향 {코드: {"p" 점수, "t" 제목, "why" 근거, "s" 방향, "g" 묶음, "k" 국내 장이 열린 날 수, "lb" 이슈, "oil" 유가 설명}}"""
    out = {}
    for w in items or []:
        w["k"] = k = world_k(w["since"], kdays)
        w["on"] = k == 1 and world_k(now().timestamp(), kdays[-1:]) > 0      # 그 첫 거래일이 아직 안 끝났나
        if w.get("maybe") or w.get("mild") or w.get("kind") == "휴전 난항" or k > WAR_DAYS:
            continue
        att, reg = w["dir"] < 0, w["key"] in WAR_OIL
        scale = (1 if w["n"] >= 10 else 0.7 if w["n"] >= 5 else 0.4) * (1 if reg else 0.5)
        for code, (g, a, c) in WAR_STOCKS.items():
            if not reg and not g.startswith("방산"):
                continue
            G, (n, d1, w1, p5, wp, o5, wo, c5, wc) = WAR_GROUPS[g], a if att else c
            base = G[(0 if att else 2) + (1 if k else 0)]
            p, what = int(round(base * scale)), "공습·침공" if att else "휴전·종전 합의"
            kind = f"{g}예요." if g.endswith("주") else f"{g} 종목이에요."
            num = lambda x, avg: ("한 번도 없었어요" if not x else f"{x}번이었어요") + f"(평균 {avg:+.1f}%)."      # noqa: E731
            if not k:
                if not base:
                    continue
                why = f"{kind} 과거 {what} {n}번 가운데 첫 거래일에 시장보다 오른 것은 " + num(w1, d1) + (
                    f" {'다만 ' if wo * 2 <= n else ''}첫 거래일 시작 값에 산 경우, 닷새 뒤 시장보다 나은 것은 " + num(wo, o5) if base > 0 else
                    " 닷새 뒤까지 시장보다 나은 것은 " + num(wp, p5))
                side = 1 if base > 0 else -1
            else:
                side = 1 if base > 0 else -1 if base < 0 or wc * 2 < n else 0
                if not side:
                    continue
                why = (f"{kind} {'첫 거래일이라 가격에 반영되는 중이에요' if w['on'] else '첫 반응은 이미 나온 뒤예요'}. "
                       f"과거 {what} {n}번 가운데 첫 거래일이 끝난 뒤 닷새 동안 시장보다 나은 것은 ") + num(wc, c5)
            if att and g in WAR_FADE:
                why += f" 첫 거래일 종가에서 한 달(20거래일) 뒤까지 시장보다 나은 것은 14번 가운데 {WAR_FADE[g][1]}번뿐이었어요(평균 {WAR_FADE[g][0]:+.1f}%)."
            if p and not reg:
                why += " 이 지역만 따로 시험하지는 못해서 점수는 절반만 넣었어요."
            elif p and not att:
                why += " 사례가 적어서 점수는 작게 넣었어요."
            old = out.get(code)
            if not old or (abs(p), not k) > (abs(old["p"]), not old["k"]):
                out[code] = {"p": p, "t": f"세계 이슈({w['label']})", "why": why, "s": side, "g": g, "k": k, "lb": w["label"]}
    v = (oil or {}).get("pct")
    if v is not None and abs(v) >= 3 and not world_k(oil.get("t", 0), kdays):       # 국내 장이 아직 겪지 않은 유가 움직임
        key = (5 if abs(v) >= 5 else 3) * (1 if v > 0 else -1)
        for code, (g, _, _) in WAR_STOCKS.items():
            if g not in OIL_GROUPS:
                continue
            n, hi, dn, d1 = OIL_GROUPS[g][key]
            first = f"{hi}%가 시장보다 높게" if hi >= 50 else f"{100 - hi}%가 시장보다 낮게"
            txt = f"유가 {v:+.1f}%: 과거 {abs(key)}% 넘게 {'오른' if v > 0 else '내린'} 다음 거래일 {n}번을 보면 {g}주는 {first} 시작했어요." + (
                f" 그런데 {dn}%는 시작한 값보다 내려서 끝났어요." if hi >= 50 and dn >= 54 else "")
            out.setdefault(code, {"p": 0, "s": 0, "g": g}).update(oil=txt, os=-1 if (hi < 50 or dn >= 54) else 1)
    return out


def _names(xs, n=4):
    return "·".join(xs[:n]) + (f" 외 {len(xs) - n}개" if len(xs) > n else "")


def world_sens(items, fx, held=()):
    """이슈마다 '어느 쪽이 오르기·내리기 쉬운가'와 내 종목을 붙여요 (시장 점검과 디스코드에 같이 써요). held: [(코드, 이름)]"""
    for w in items or []:
        mine = [(nm, fx[c]["p"]) for c, nm in held if c in fx and fx[c].get("lb") == w["label"]]
        w["mup"], w["mdn"] = [n for n, p in mine if p > 0], [n for n, p in mine if p < 0]
        w["up"], w["down"], w["sens"] = [], [], ""
        k = w.get("k", 99)
        if w.get("maybe") or w.get("mild") or w.get("kind") == "휴전 난항" or k > WAR_DAYS:
            continue
        att, reg = w["dir"] < 0, w["key"] in WAR_OIL
        i = (0 if att else 2) + (1 if k else 0)
        gs = [(g, v) for g, v in WAR_GROUPS.items() if (reg or g == "방산") and g != "방산 소형주"]
        w["up"] = [g for g, v in gs if v[i] > 0]
        w["down"] = [g for g, v in gs if v[i] < 0]
        if k:
            s = ("국내 장의 첫 거래일이라 가격에 반영되는 중이에요." if w.get("on") else "국내 장에는 첫 반응이 이미 나온 뒤예요.") + (f" 과거 공습·침공 14번을 보면 그 뒤 닷새는 {_names(w['down'])}이 시장보다 뒤처진 때가 많았어요." if att and reg else "")
        elif att:
            cnt = lambda l: "·".join(f"{g} {WAR_GROUPS[g][4]}번" for g in sorted(l, key=lambda g: -WAR_GROUPS[g][4]))      # noqa: E731
            s = f"과거 공습·침공 14번 가운데 첫 거래일에 시장보다 오른 횟수는 {cnt(w['up'])}" + (f"으로 많았고, {cnt(w['down'])}으로 적었어요." if w["down"] else "이에요.")
        else:
            s = f"과거 휴전·종전 합의 5번은 첫 거래일에 {_names(w['down'])}이 시장보다 내린 때가 많았어요."
        m_ = [f"{_names(w['mup'])} 오르기 쉬운 쪽" if w["mup"] else "", f"{_names(w['mdn'])} 내리기 쉬운 쪽" if w["mdn"] else ""]
        w["sens"] = s + (" 내 종목: " + ", ".join(x for x in m_ if x) + "." if any(m_) else "")
    return items


def world_why(w, ts, react="", held_names=(), eased=False):
    """세계 이슈 하나를 설명하는 글 (화면의 worldWhy 와 같은 말)"""
    s = f"{_trim(w['title'], 60)} ({w['n']}곳 보도). "
    if w["dir"] > 0:
        s += "긴장이 풀리면 위험을 피하던 돈이 돌아오기 쉬워요."
    elif w["maybe"]:
        s += "아직 벌어진 일이 아니라 가능성을 다룬 보도예요. 불안 심리로 이어질 수 있어요."
    else:
        s += "이런 소식에는 주식 같은 위험 자산을 피하는 움직임이 나오기 쉬워요."
    days = int((ts - w["since"]) // 86400)
    if days >= 1:
        s += f" {days + 1}일째 이어지는 일이라 가볍게 봤어요."
    if react:
        s += f" 지금 시장: {react}."
    if eased:
        s += " VIX에도 이미 나타나 있어 점수는 낮춰 셌어요."
    if w.get("sens"):
        s += " " + w["sens"]
    return s


# 미국 지수선물: 미국 장이 닫혀 있는 동안 '오늘 밤 미국 장 분위기'를 미리 보여줘요 (동방재부 공개 시세)
US_FUT = {"103.NQ00Y": "nq", "103.ES00Y": "es", "102.CL00Y": "oil", "101.GC00Y": "gold"}


def us_fut_on(ts):
    """선물을 볼 시간인가: 미국 18:05(새 거래일 시작)부터 다음 날 09:30 개장 전까지. 장 마감 직후 두 시간은 그날 등락이 그대로 남아 있어 두 번 세게 돼서 빼요."""
    utc = datetime.fromtimestamp(ts, timezone.utc)
    et = utc + timedelta(hours=-4 if _us_dst((utc - timedelta(hours=5)).date()) else -5)
    m = et.hour * 60 + et.minute
    return et.weekday() in (6, 0, 1, 2, 3) if m >= 18 * 60 + 5 else (m < 9 * 60 + 30 and et.weekday() <= 4)


def fetch_us_fut(ts):
    """→ {"nq": 나스닥100 %, "es": S&P500 %, "oil": 유가 %, "gold": 금 %, "t": 시각} 또는 None"""
    url = EM_URL + "?" + urllib.parse.urlencode({"fltt": 2, "invt": 2, "secids": ",".join(US_FUT), "fields": "f2,f3,f12,f13,f124"})
    diff = ((json.loads(naver_get(url, referer="https://quote.eastmoney.com/")) or {}).get("data") or {}).get("diff") or []
    out = {}
    for d in (diff.values() if isinstance(diff, dict) else diff):
        k, v = US_FUT.get(f"{d.get('f13')}.{d.get('f12')}"), _n(d.get("f3"))
        if k and v is not None:
            out[k] = v
            if k in ("nq", "es"):
                out["t"] = max(out.get("t", 0), int(_n(d.get("f124")) or 0))
    return out if "nq" in out and "es" in out else None


def fetch_oil():
    """WTI 선물 하루 등락 → {"pct", "price", "t"} 또는 None. 장이 쉬는 날에는 마지막 거래일 값 그대로예요"""
    url = EM_URL + "?" + urllib.parse.urlencode({"fltt": 2, "invt": 2, "secids": "102.CL00Y", "fields": "f2,f3,f12,f13,f124"})
    diff = ((json.loads(naver_get(url, referer="https://quote.eastmoney.com/")) or {}).get("data") or {}).get("diff") or []
    for d in (diff.values() if isinstance(diff, dict) else diff):
        v, p, t = _n(d.get("f3")), _n(d.get("f2")), _n(d.get("f124"))
        if v is not None and p and t:
            return {"pct": v, "price": p, "t": int(t)}
    return None


# ---------------------------------------------------------------- 재무제표 (국내 DART · 미국 SEC)
# 한 회사 = 숫자 22개 (국내는 억 원, 미국은 백만 달러)
# 0 사업연도 · 1~3 매출·영업이익·순이익 · 4~6 그 전해 · 7~9 두 해 전 · 10~13 자산·부채·자본·자본금(가장 최근)
# 14 금융업(1) · 15 올해 어디까지(20263 = 2026년 3분기까지) · 16~18 올해 누적 매출·영업이익·순이익 · 19~21 지난해 같은 기간
# 재무는 1~5일 가격을 맞히는 신호가 아니라 위험한 회사를 거르는 안전장치예요. 대시보드의 finRead 도 같은 기준이에요.
FIN_LEN = 22


def fin_money(v, us):
    if v is None:
        return "-"
    a, sg = abs(v), "-" if v < 0 else ""
    if us:
        return f"{sg}{a / 100:,.1f}억 달러" if a >= 100 else f"{sg}{a:,.0f}백만 달러"
    return f"{sg}{a / 10000:,.1f}조 원" if a >= 10000 else f"{sg}{a:,.0f}억 원"


def _grow(a, b):
    return a / b - 1 if a is not None and b is not None and b > 0 else None


def _ro(money):
    return money + ("로" if money.endswith("달러") else "으로")


def fin_read(r, mcap, us):
    """재무 숫자 → 등급·점수·이유. mcap 은 같은 단위(억 원 · 백만 달러)의 시가총액"""
    if not r or len(r) < FIN_LEN:
        return None
    rev, op, ni, rev1, op1, op2 = r[1], r[2], r[3], r[4], r[5], r[8]
    liab, eq, cap, fco, q = r[11], r[12], r[13], r[14], r[15]
    crev, cop, cni, crev1, cop1, cni1 = r[16:22]
    cum = bool(q) and (cop is not None or crev is not None)
    A = (crev, cop, crev1, cop1) if cum else (rev, op, rev1, op1)
    when = (f"{q // 10}년 {q % 10}분기까지" if q % 10 > 1 else f"{q // 10}년 1분기") if cum else f"{r[0]}년"
    s, items, danger = 0, [], []

    def add(pts, t, short, why):       # 항목: [좋음·나쁨, 이름, 짧은 말, 설명]
        nonlocal s
        s += pts
        items.append(["pos" if pts > 0 else "neg", t, short, why])

    def pct(x):
        return f"{x * 100:+.0f}%"
    g = _grow(A[0], A[2])
    if g is not None and abs(g) >= 0.10:
        add(1 if g > 0 else -1, "매출 증가" if g > 0 else "매출 감소", "매출 " + pct(g), f"{when} 매출이 {_ro(fin_money(A[0], us))} 1년 전보다 {pct(g)}예요.")
    o, o1 = A[1], A[3]
    if o is not None and o1 is not None:
        if o > 0 >= o1:
            add(1, "흑자 전환", "영업 흑자 전환", f"{when} 영업이익이 {_ro(fin_money(o, us))}, 1년 전 적자에서 벗어났어요.")
        elif o <= 0 < o1:
            add(-2, "적자 전환", "영업 적자 전환", f"{when} 영업손실이 {_ro(fin_money(-o, us))}, 1년 전 흑자({fin_money(o1, us)})에서 돌아섰어요.")
        elif o <= 0:
            add(-2, "영업 적자", "영업 적자", f"{when} 영업손실이 {_ro(fin_money(-o, us))}, 1년 전에도 적자였어요.")
        elif o / o1 - 1 >= 0.10:
            add(1, "이익 증가", "영업이익 " + pct(o / o1 - 1), f"{when} 영업이익이 {_ro(fin_money(o, us))} 1년 전보다 {pct(o / o1 - 1)}예요.")
        elif o / o1 - 1 <= -0.20:
            add(-1, "이익 감소", "영업이익 " + pct(o / o1 - 1), f"{when} 영업이익이 {_ro(fin_money(o, us))} 1년 전보다 {pct(o / o1 - 1)}예요.")
    opm = o / A[0] if o is not None and A[0] else None
    if opm is not None and opm >= 0.10:
        add(1, "이익률 높음", f"영업이익률 {opm * 100:.0f}%", f"매출 100 중 {opm * 100:.0f}이 영업이익으로 남아요.")
    ttm = ni
    if ni is not None and cum and cni is not None and cni1 is not None:
        ttm = ni + cni - cni1
    roe = ttm / eq if ttm is not None and eq and eq > 0 else None
    if roe is not None and roe >= 0.10:
        add(1, "자본 효율 좋음", f"ROE {roe * 100:.0f}%", f"자기자본으로 1년에 {roe * 100:.0f}%를 벌고 있어요(ROE).")
    elif ttm is not None and ttm < 0:
        add(-1, "순손실", "순손실", f"최근 1년 순손실이 {fin_money(-ttm, us)}예요.".replace("원예요", "원이에요"))
    streak = op is not None and op1 is not None and op2 is not None and max(op, op1, op2) < 0 and not (cum and cop is not None and cop > 0)
    if streak:
        add(-2, "3년 넘게 적자", "3년 연속 적자", f"{r[0] - 2}년부터 {r[0]}년까지 해마다 영업 적자였어요.")
    dr = liab / eq if liab is not None and eq and eq > 0 else None
    if dr is not None and not fco:
        if dr <= 1.0:
            add(1, "빚 부담 낮음", f"부채비율 {dr * 100:.0f}%", f"부채가 자기자본의 {dr * 100:.0f}%예요(부채비율).")
        elif dr >= 2.0:
            add(-2 if dr >= 4.0 else -1, "빚 부담 매우 큼" if dr >= 4.0 else "빚 부담 큼", f"부채비율 {dr * 100:.0f}%", f"부채가 자기자본의 {dr * 100:.0f}%예요(부채비율).")
    if eq is not None and eq <= 0:
        if us and (op or 0) > 0:
            add(-1, "자본 마이너스", "자본 마이너스", "자기자본이 0보다 작아요. 돈을 버는 회사라 자사주를 많이 사들인 영향일 수 있어요.")
        else:
            danger.append("자본잠식")
            add(-4, "완전 자본잠식", "완전 자본잠식", f"쌓인 손실이 자본을 모두 갉아먹었어요(자본 {fin_money(eq, us)}).")
    elif not us and eq is not None and cap and eq < cap:
        k = (cap - eq) / cap
        if k >= 0.5:
            danger.append("자본잠식")
        add(-4 if k >= 0.5 else -2, "자본잠식", f"자본잠식 {k * 100:.0f}%", f"자본금의 {k * 100:.0f}%가 손실로 사라졌어요.")
    if streak and dr is not None and dr >= 2.0 and not fco:
        danger.append("적자가 이어지는데 빚도 많음")
    per = mcap / ttm if mcap and ttm and ttm > 0 else None
    pbr = mcap / eq if mcap and eq and eq > 0 else None
    grade, pts = (("위험", -20) if danger else ("좋음", 6) if s >= 3 else ("주의", -6) if s <= -2 else ("보통", 0))

    def n(x, k=1):
        return None if x is None else round(x, k)
    return {"g": grade, "p": pts, "s": s, "why": danger, "items": items, "when": when, "per": n(per), "pbr": n(pbr, 2),
            "roe": n(roe * 100 if roe is not None else None), "dr": n(dr * 100 if dr is not None and not fco else None, 0),
            "opm": n(opm * 100 if opm is not None else None), "gr": n(g * 100 if g is not None else None)}


def fin_line(f, k):
    """카드에 넣을 한 줄: '재무 좋음: 2026년 3분기까지 매출 +23% · 영업이익 +79% …'"""
    xs = [x[2] for x in f["items"] if x[0] == k]
    return f"재무 {f['g']}: {f['when']} " + " · ".join(xs)


def fin_of(e):
    """종목 항목(e)에 붙은 재무 숫자와 시가총액으로 등급 계산"""
    us = e.get("currency") == "USD"
    if not e.get("fin") or e.get("currency") not in ("KRW", "USD"):
        return None
    mc = e.get("mc")
    return fin_read(e["fin"], mc / (1e6 if us else 1e8) if mc else None, us)


def _famt(v):
    """'1,234,567' / '-' / '' → 숫자 (원)"""
    s = str(v or "").replace(",", "").strip()
    try:
        return float(s)
    except ValueError:
        return None


_FIN_ACC = {"매출액": "rev", "영업이익": "op", "당기순이익": "ni", "자산총계": "as", "부채총계": "li", "자본총계": "eq", "자본금": "cap",
            "유동자산": "ca", "영업수익": "rev", "수익(매출액)": "rev"}


def parse_dart_fin(rows, by_corp=None):
    """다중회사 주요계정 응답 list → {종목코드: {계정: [당기, 전기, 전전기, 당기누적, 전기누적]}} (연결이 있으면 연결, 없으면 개별)"""
    got = {}
    for x in rows or []:
        code = str(x.get("stock_code") or "").strip() or (by_corp or {}).get(str(x.get("corp_code") or ""), "")
        nm = re.sub(r"\s+", "", str(x.get("account_nm") or ""))
        k = _FIN_ACC.get(nm) or _FIN_ACC.get(re.sub(r"\(손실\)|\(순손실\)", "", nm))
        if len(code) != 6 or not k or (x.get("currency") or "KRW") != "KRW":
            continue
        d = got.setdefault(code, {}).setdefault(x.get("fs_div") or "OFS", {})
        if k not in d:
            d[k] = [_famt(x.get(f)) for f in ("thstrm_amount", "frmtrm_amount", "bfefrmtrm_amount", "thstrm_add_amount", "frmtrm_add_amount")]
    out = {}
    for code, fs in got.items():
        c, o = fs.get("CFS") or {}, fs.get("OFS") or {}
        out[code] = c if "eq" in c and ("op" in c or "ni" in c) else (o or c)
    return out


def _eok(v):
    if v is None:
        return None
    v = v / 1e8
    return round(v, 1) if abs(v) < 100 else int(round(v))


def fin_row(a, year, q, qkey):
    """연간(a)·분기(q) 계정 → 22칸 한 줄"""
    a, q = a or {}, q or {}
    if not a and not q:
        return None
    g = lambda d, k, i: (d.get(k) or [None] * 5)[i]                    # noqa: E731
    r = [year] + [_eok(g(a, k, i)) for i in (0, 1, 2) for k in ("rev", "op", "ni")]
    b = q if g(q, "eq", 0) is not None else a
    r += [_eok(g(b, k, 0)) for k in ("as", "li", "eq", "cap")]
    r.append(0 if (g(a, "ca", 0) is not None or g(q, "ca", 0) is not None) else 1)
    cum = []
    for add, one in ((3, 0), (4, 1)):    # 누적 금액이 있으면 누적, 1분기처럼 비어 있으면 그 분기 금액
        for k in ("rev", "op", "ni"):
            v = g(q, k, add)
            cum.append(_eok(v if v is not None else g(q, k, one) if qkey and qkey % 10 == 1 else None))
    has = any(x is not None for x in cum[:3])
    r.append(qkey if q and has else 0)
    return r + (cum if q and has else [None] * 6)


def fin_reports(d):
    """오늘(d) 기준으로 나와 있어야 할 가장 최근 보고서: 사업보고서 연도, (분기 보고서 연도, 코드, 몇 분기)"""
    md = (d.month, d.day)
    year = d.year - 1 if md >= (4, 1) else d.year - 2
    if md >= (11, 15):
        q = (d.year, "11014", 3)
    elif md >= (8, 15):
        q = (d.year, "11012", 2)
    elif md >= (5, 16):
        q = (d.year, "11013", 1)
    elif md >= (4, 1):
        q = None                                                # 막 나온 사업보고서가 가장 최근
    else:
        q = (d.year - 1, "11014", 3)
    return year, q


SEC_TICKERS = "https://www.sec.gov/files/company_tickers_exchange.json"
SEC_FRAME = "https://data.sec.gov/api/xbrl/frames/us-gaap/{tag}/USD/{per}.json"
SEC_VER = 2        # 읽는 방법을 바꾸면 올려요 (일주일을 기다리지 않고 다시 받게)
SEC_REV = ("Revenues", "RevenueFromContractWithCustomerExcludingAssessedTax")


def sec_get(url, contact):
    """SEC 는 누가 받는지 밝히라고 해요 (User-Agent). 압축으로 받아 데이터를 아껴요."""
    rq = urllib.request.Request(url, headers={"User-Agent": f"InvestRadar {contact}", "Accept-Encoding": "gzip, deflate"})
    with urllib.request.urlopen(rq, timeout=60) as r:
        body = r.read()
        if (r.headers.get("Content-Encoding") or "").lower() == "gzip" or body[:2] == b"\x1f\x8b":
            body = gzip.decompress(body)
    return json.loads(body.decode("utf-8", "replace"))


def sec_plan(d):
    """받을 표 목록 [(항목, 기간)] 과 기준 (연도, 올해 분기 수)"""
    md = (d.month, d.day)
    year = d.year - 1 if md >= (3, 10) else d.year - 2
    qn = 3 if md >= (11, 20) else 2 if md >= (8, 20) else 1 if md >= (5, 20) else 0
    qy = d.year
    if not qn and md < (3, 10):
        qy, qn = d.year - 1, 3
    jobs = []
    for tag in SEC_REV + ("OperatingIncomeLoss", "NetIncomeLoss"):
        jobs += [(tag, f"CY{year}"), (tag, f"CY{year - 1}")]
        jobs += [(tag, f"CY{y}Q{i}") for y in (qy, qy - 1) for i in range(1, qn + 1)]
        if not (3, 10) <= md < (8, 15):          # 6~9월에 결산하는 회사(애플·마이크로소프트·마이크론 등)는 그다음 해 연간 실적이 이미 나와 있어요
            jobs.append((tag, f"CY{year + 1}"))
    jobs.append(("OperatingIncomeLoss", f"CY{year - 2}"))
    inst = f"CY{qy}Q{qn}I" if qn else f"CY{year}Q4I"
    jobs += [(t, inst) for t in ("Assets", "Liabilities", "StockholdersEquity")]
    return jobs, year, qy, qn, inst


def sec_rows(tick, got, year, qy, qn, inst):
    """받은 표들 → {티커: 22칸}. tick: {티커: cik}, got: {(항목, 기간): {cik: 값}}"""
    out = {}
    mm = lambda v: None if v is None else (round(v / 1e6, 1) if abs(v) < 1e8 else int(round(v / 1e6)))   # noqa: E731
    for t, cik in tick.items():
        def v(tag, per):
            return (got.get((tag, per)) or {}).get(cik)

        def cum(tag, y):
            xs = [v(tag, f"CY{y}Q{i}") for i in range(1, qn + 1)]
            return sum(xs) if xs and all(x is not None for x in xs) else None

        def rv(y):                               # 매출 항목 이름이 회사마다 달라요: 그해와 전해가 모두 있는 것부터 (다른 항목끼리 견주지 않게)
            ks = [k for k in SEC_REV if v(k, f"CY{y}") is not None]
            return next((k for k in ks if v(k, f"CY{y - 1}") is not None), ks[0] if ks else SEC_REV[1])
        rev, y0 = rv(year), year
        c = [mm(cum(k, y)) for y in (qy, qy - 1) for k in (rev, "OperatingIncomeLoss", "NetIncomeLoss")]
        has = qy > year and any(x is not None for x in c[:3])
        if not has and v("NetIncomeLoss", f"CY{year + 1}") is not None and (
                v(rv(year + 1), f"CY{year + 1}") is not None or v("OperatingIncomeLoss", f"CY{year + 1}") is not None):
            y0, rev = year + 1, rv(year + 1)     # 올해 분기를 1~3분기로 맞출 수 없는 회사: 가장 최근 연간 실적으로
        r = [y0]
        for y in (y0, y0 - 1, y0 - 2):
            r += [mm(v(rev, f"CY{y}")), mm(v("OperatingIncomeLoss", f"CY{y}")), mm(v("NetIncomeLoss", f"CY{y}"))]
        a, li, eq = v("Assets", inst), v("Liabilities", inst), v("StockholdersEquity", inst)
        if li is None and a is not None and eq is not None:
            li = a - eq
        r += [mm(a), mm(li), mm(eq), None, 1 if r[2] is None else 0]
        r += [qy * 10 + qn if has else 0] + (c if has else [None] * 6)
        if sum(x is not None for x in r[1:14]) >= 4:
            out[t] = r
    return out


# ---------------------------------------------------------------- 근거 확인: 이 소식이 '사건'인가, 그냥 '주가가 움직였다'는 기사인가
# A 공시로 확인 · B 사건이 적힌 보도(계약·실적·소송…) · C 이유만 짧게 적힌 시세 기사("기대에 급등") · D 시세만("7% 상승 마감")
# D 는 가격을 다시 말한 것뿐이라 근거로 치지 않고, C 는 절반만 쳐요. 대시보드(evGrade)도 같은 기준이에요.
EV_WORDS = [
    (r"(가동|양산|출시|착공|준공|완공|개통|납품|인도|상장|증설|임상|개발)[^,…]{0,12}(연기(?![금자처력])|지연|미뤄|미룬|늦춰)(?![가-힣\s]{0,4}(해소|없|막))", "사업 지연"),
    (r"(계약|수주|공급)[^,…]{0,12}(해지|취소|철회|무산|파기)", "계약 해지"), (r"유상증자[^,…]{0,8}(철회|취소)", "유상증자 철회"), (r"승소|무혐의|기각", "소송 해소"),
    (r"규제[^,…]{0,8}(완화|해제|철폐)", "규제 완화"), (r"적자[^,…]{0,8}(축소|탈출)", "적자 축소"),
    (r"유상증자", "유상증자"), (r"전환사채|신주인수권부사채|교환사채", "사채 발행"), (r"횡령|배임|압수수색", "횡령·수사"),
    (r"상장폐지|관리종목|거래정지|매매거래정지", "거래정지·상폐"), (r"리콜", "리콜"), (r"과징금|벌금|제재|영업정지", "제재"), (r"소송|피소", "소송"),
    (r"적자 ?전환|어닝 ?쇼크", "실적 악화"), (r"목표(주)?가[^,…·]{0,14}(하향|↓|내려|낮춰)", "목표가 하향"), (r"감원|해고", "감원"),
    (r"주식소각|자사주 ?소각|자기주식 ?소각", "자사주 소각"), (r"자기주식 ?취득|자사주", "자사주 매입"), (r"무상증자", "무상증자"),
    (r"단일판매|공급(?!망|과잉|부족)|계약", "공급계약"), (r"수주|우선협상", "수주"), (r"목표(주)?가[^,…·]{0,14}(상향|↑|올려|높여)", "목표가 상향"),
    (r"목표(주)?가", "목표가 제시"), (r"흑자 ?전환", "흑자 전환"), (r"적자", "적자"), (r"실적|서프라이즈|영업이익|매출|순이익|흥행 ?수익", "실적"),
    (r"인수|합병|M&A|공개매수|매각|지분", "지분·인수"), (r"승인|허가|임상|품목", "승인·임상"), (r"배당", "배당"), (r"분할", "회사 분할"),
    (r"기술이전|기술수출|특허|양산|개발|출시|준공|증설|공장", "사업 진척"), (r"편입|신용등급", "편입·등급"), (r"투자 ?(확대|유치|결정|계획|집행)", "투자"),
    (r"규제|수출통제|관세", "규제"), (r"사임|최대주주", "경영진·주주 변경")]
_EV_RE = [(re.compile(a), b) for a, b in EV_WORDS]
_EV_MOVE = re.compile(r"급등|상승|강세|상한가|신고가|최고가|반등|껑충|치솟|훨훨|오름|뛰어|뛰었|급락|하락|약세|하한가|신저가|폭락|내림|털썩|휘청|곤두박질|마감|특징주|VI ?발동|[↑↓]|上")
_EV_CAUSE = re.compile(r"(소식|기대|기대감|수혜|호재|악재|우려|여파|전망|영향|효과)(에|로|으로|감에|감으로|까지|…|\.|,|\s|$)")
_EV_AMT = re.compile(r"(\d[\d,.]*)\s*조\s*(?:(\d[\d,]*)\s*억)?\s*원?(?!\s*달러)|(\d[\d,.]*)\s*억\s*원?(?!\s*달러)")


def ev_word(title):
    """제목에 적힌 사건 이름 ('공급계약', '실적' …). 없으면 ''"""
    return next((w for r, w in _EV_RE if r.search(title or "")), "")


def ev_grade(title, dart=False):
    if dart:
        return "A"
    t = title or ""
    w = ev_word(t)
    if w and not (w == "규제" and _EV_MOVE.search(t)):      # '규제에 희토류주 급등' 은 테마 기사라 사건으로 치지 않아요
        return "B"
    if w:
        return "C"
    if _EV_MOVE.search(t):
        return "C" if _EV_CAUSE.search(t) else "D"
    return "B"


_EV_BAD = {"계약 해지", "유상증자", "사채 발행", "횡령·수사", "거래정지·상폐", "리콜", "제재", "소송", "실적 악화", "목표가 하향", "감원", "적자", "사업 지연"}
_EV_GOOD = {"유상증자 철회", "소송 해소", "규제 완화", "적자 축소", "자사주 소각", "자사주 매입", "무상증자", "공급계약", "수주", "목표가 상향", "흑자 전환"}


def ev_settle(title, level, strong, dart=False):
    """소식의 근거 등급을 매기고 무게를 정해요 → (등급, level, strong, 곱할 값).
    시세만 옮긴 기사(D)와 좋고 나쁨이 엇갈리는 제목은 0점, 기대·테마 기사(C)는 절반"""
    gr = ev_grade(title, dart)
    if dart or level == "info":
        return gr, level, strong and level != "info", 1.0
    w = ev_word(title)
    if gr == "D" or (level == "good" and w in _EV_BAD) or (level == "danger" and w in _EV_GOOD):
        return gr, "info", False, 0.0
    if level == "danger" and w == "사업 지연":      # 공장·신제품이 미뤄진 소식: 나쁜 쪽이지만 횡령·해지만큼 크게 보지는 않아요
        return gr, level, False, 0.4
    return (gr, level, False, 0.5) if gr == "C" else (gr, level, strong, 1.0)


def ev_amount(title):
    """제목에 적힌 금액(억 원). 달러 금액이나 없으면 None"""
    m = _EV_AMT.search(title or "")
    if not m:
        return None

    def f(x):
        return float(x.replace(",", "")) if x else 0.0
    try:
        return f(m.group(1)) * 1e4 + f(m.group(2)) if m.group(1) else f(m.group(3))
    except ValueError:
        return None


def deal_ratio(title, row):
    """제목에 적힌 계약 금액 ÷ 지난해 매출 (%). 모르면 None"""
    a = ev_amount(title)
    return a / row[1] * 100 if a and row and row[1] and row[1] > 0 else None


def deal_near(rows, row):
    """[(시각, 제목, 공시인가)] → 공시로 나온 계약의 크기(매출 대비 %)를 사흘 안의 기사 금액에서 찾아 주는 함수. 여러 건이면 가장 큰 것"""
    got = [(at, r) for at, t, d in rows for r in [None if d else deal_ratio(t, row)] if r is not None and ev_word(t) in ("공급계약", "수주")]

    def f(at, title, dart):
        r = deal_ratio(title, row)
        if r is not None or not dart or ev_word(title) not in ("공급계약", "수주"):
            return r
        return max((x for a, x in got if abs(a - at) <= 3 * 86400), default=None)
    return f


def deal_line(stories, e):
    """공급계약·수주 금액이 지난해 매출의 몇 %인지 → (문장, 비율) 또는 None (국내, 재무 자료가 있을 때)"""
    row = e.get("fin")
    if e.get("currency") != "KRW" or not row or not row[1] or row[1] <= 0:
        return None
    best = None
    for s in stories:
        if s.get("level") == "good" and re.search(r"단일판매|공급(?!망|과잉|부족)|계약|수주", s.get("title") or ""):
            a = ev_amount(s["title"])
            if a and 1 <= a <= row[1] * 20 and (best is None or a > best):       # 여러 건이면 가장 큰 계약
                best = a
    if best:
        r = best / row[1] * 100
        size = "실적에 큰 계약이에요" if r >= 10 else "실적에 의미 있는 크기예요" if r >= 5 else "실적에 주는 영향은 작아요"
        return f"계약 규모: {fin_money(best, False)}, {row[0]}년 매출의 {r:.1f}%로 {size}.", r
    return None


def fact_line(s):
    """소식 하나 → '장기 호재 · 공급계약 공시: 제목' / '단기 호재 · 실적 보도 4곳: 제목'"""
    n = s.get("n", 1)
    lab = _fact_name(s) + (f" {n}곳" if n > 1 and not s.get("dart") else "")
    sp = ev_span(s.get("title"), s.get("level"), s.get("dart"), s.get("ratio"))
    if sp:                                                                   # 며칠짜리 소식인지, 몇 달 넘게 가는 소식인지 먼저 적어요
        lab = ("장기 " if sp == "long" else "단기 ") + ("호재" if s.get("level") == "good" else "악재") + " · " + re.sub(r"^(호재|주의) ", "", lab)
    title = re.sub(r"^\s*\[[^\]]{1,12}\]\s*", "", s.get("title") or "")      # '[특징주]' 같은 머리말은 떼요
    if s.get("dart"):
        title = title.split(" · ")[-1]                                       # 공시 제목 앞의 회사 이름도 떼요
    return f"{lab}: {_trim(title, 46)}"


def _fact_name(s):
    w = ev_word(s.get("title"))
    if s.get("dart"):
        return f"{w or ('호재' if s.get('level') == 'good' else '주의')} 공시"
    if s.get("gr") == "C":
        return "기대·테마 기사" if s.get("level") == "good" else "우려 기사"      # 확인된 사건이 아니라 이유만 짧게 적힌 기사
    return f"{w or ('호재' if s.get('level') == 'good' else '주의')} 보도"


def fact_pick(xs, n=2):
    """같은 사건을 두 번 적지 않게 이름이 다른 것만 n개"""
    out, seen = [], set()
    for s in xs:
        k = ev_word(s.get("title")) or s.get("title")
        if k not in seen:
            seen.add(k)
            out.append(s)
    return out[:n]


def fact_word(s):
    n = s.get("n", 1)
    return _fact_name(s).replace("호재", "좋은").replace("주의", "걱정되는") + (f"({n}곳)" if n > 1 and not s.get("dart") else "")


def price_levels(h, closes):
    """가까운 저항·지지: {'up': [가격, 이름], 'dn': [가격, 이름]} (없으면 그 칸은 빠져요)"""
    if len(closes) < 21:
        return {}
    p, L = closes[-1], [(_sma(closes, 20), "20일 평균선")]
    cut = slice(-20, None) if len(closes) > len(h.get("d") or []) else slice(-21, -1)      # 오늘 봉은 빼고 앞의 20거래일
    hs, ls = [x for x in (h.get("h") or [])[cut] if x], [x for x in (h.get("l") or [])[cut] if x]
    if len(hs) >= 15 and len(ls) >= 15:
        L += [(max(hs), "20일 최고가"), (min(ls), "20일 최저가")]
    if len(closes) >= 61:
        L += [(_sma(closes, 60), "60일 평균선"), (max(closes[-61:-1]), "60일 최고 종가"), (min(closes[-61:-1]), "60일 최저 종가")]
    if len(closes) >= 201:
        L += [(max(closes[:-1]), "1년 최고 종가"), (min(closes[:-1]), "1년 최저 종가")]
    up = min(((v, t) for v, t in L if v and v / p - 1 >= 0.005), key=lambda x: x[0], default=None)
    dn = max(((v, t) for v, t in L if v and v / p - 1 <= -0.005), key=lambda x: x[0], default=None)
    out = {}
    if up:
        out["up"] = [round(up[0], 4), up[1]]
    if dn:
        out["dn"] = [round(dn[0], 4), dn[1]]
    return out


def _price(v, cur):
    """문장 속 가격: 35,200원 · $152.91"""
    return _money(round(v) if cur == "KRW" else v, cur) + ("원" if cur == "KRW" else "")


def level_text(e):
    """다시 볼 가격 → ['위 35,200원 (20일 최고가, +4.1%)', '아래 33,100원 (20일 평균선, -2.3%)']"""
    p, lv, out = e.get("price"), e.get("lv") or {}, []
    for k, w in (("up", "위"), ("dn", "아래")):
        if lv.get(k) and p:
            out.append(f"{w} {_price(lv[k][0], e.get('currency'))} ({lv[k][1]}, {(lv[k][0] / p - 1) * 100:+.1f}%)")
    return out


def world_lines(wx):
    """점수는 0이지만 알려 줄 만한 세계 이슈·유가 문장 [(방향, 문장)]"""
    out = []
    if wx.get("s") and not wx.get("p"):
        out.append((wx["s"], f"{wx['t']}: {wx['why']}"))
    if wx.get("oil"):
        out.append((wx["os"], wx["oil"]))
    return out


def classify_pick(e, news, sc):
    """발굴 종목 하나 → 진입 검토(buy) / 지켜보기(watch) / 위험(risk).
    문장은 늘 같은 순서로: 결론(lead) → 확인된 점(pros) → 걸리는 점(cons) → 다시 볼 가격(chk)"""
    ns = news["score"]
    ol = e.get("outlook") or {}
    osc = ol.get("score", 0) if ol else 0
    pct, c, st = e.get("pct"), e.get("ch") or {}, news["stories"]
    pros, cons = [], []
    for s in st:
        s.setdefault("gr", ev_grade(s.get("title"), s.get("dart")))
    near = deal_near([(s.get("time") or time.time(), s.get("title"), s.get("dart")) for s in st], e.get("fin") if e.get("currency") == "KRW" else None)
    for s in st:
        s["ratio"] = near(s.get("time") or time.time(), s.get("title"), s.get("dart"))
    good = [s for s in st if s["level"] == "good" and s["gr"] != "D"]
    bad = [s for s in st if s["level"] == "danger" and s["gr"] != "D"]
    good.sort(key=lambda s: s["gr"])                          # 공시 → 사건 보도 → 기대·테마 기사 순서
    bad.sort(key=lambda s: s["gr"])
    facts = [s for s in good if s["gr"] in ("A", "B")]        # 공시나 사건 보도로 확인된 것
    pros += [fact_line(s) for s in fact_pick(good)]
    cons += [fact_line(s) for s in fact_pick(bad)]
    deal = deal_line(st, e)
    if deal:
        (pros if deal[1] >= 5 else cons).insert(1 if deal[1] >= 5 else 0, deal[0])
    hot = too_hot(e, sc)
    if hot and hot.startswith("급하게"):
        cons.append(hot)
    for f in (ol.get("factors") or []):
        if f["t"] in ("뉴스 분위기", "호재 공시", "악재 공시"):
            continue
        (pros if f["p"] > 0 else cons).append(f"{f['t']}: {f['why']}")
    wx = e.get("wx") or {}
    for side, text in world_lines(wx):
        (pros if side > 0 else cons).append(text)
    fin = fin_of(e)
    if fin and fin["g"] == "좋음":
        pros.append(fin_line(fin, "pos"))
    elif fin and fin["g"] in ("주의", "위험"):
        cons.insert(0 if fin["g"] == "위험" else len(cons), fin_line(fin, "neg"))
    kr = e.get("kind") == "kr_stock" and e.get("type") != "etf"
    calm = kr and not hot and c.get("t") is not None and c["t"] < 70 and (c.get("turn") or 0) < 3
    if calm and ns > 0:
        pros.append(calm_line(c))
    if kr and (c.get("p5") or 0) >= 0.05 and (fr_move(c) or 0) <= -0.5:
        cons.append(f"외국인은 파는 중: 닷새 새 값은 {c['p5'] * 100:+.0f}%인데 외국인 보유율은 {c['fr5']:+.1f}%p예요. 과거 이런 종목이 20거래일 뒤 시장을 이긴 경우는 42%였어요.")
    lg = e.get("lg") or {}
    if lg.get("s") is not None and (lg["s"] >= 20 or lg["s"] <= LONG_BAD):
        (pros if lg["s"] > 0 else cons).append(long_line(lg))
    total = int(round(60 * math.tanh(ns / 12) + 0.6 * _clip(osc, -60, 60) + (fin["p"] if fin else 0)))
    nmin = float(sc.get("news_min", 2.5))
    top = fact_word(facts[0]) if facts else fact_word(good[0]) if good else "좋은 소식"
    rsn = ""
    if ns <= -nmin or (osc <= -20 and ns < 0):
        verdict = "risk"
        lead = (f"{_iga(fact_word(bad[0]))} 있어요. 지금은 피하는 쪽이 나아요." if bad else "걱정되는 소식이 더 많아요. 지금은 피하는 쪽이 나아요.")
    elif ns >= nmin:
        verdict = "watch"
        if hot:
            rsn = "이미 몰림"
            lead = f"{_iga(top)} 있지만 이미 사람이 몰렸어요({hot_word(e, sc)})." + (
                " 과거 이런 종목은 5일 뒤 시장보다 평균 1.6% 뒤처졌어요." if kr else " 따라 사면 되돌림에 물리기 쉬워요.")
        elif kr and jumped(c):
            rsn = "높게 시작"
            lead = f"{_iga(top)} 있지만 {jump_text(c)[:-1]}. 과거 이런 종목은 62%가 시작한 값보다 내려서 끝났어요. 하루 이틀 식는지 먼저 보세요."
        elif fin and fin["g"] == "위험":
            rsn = "재무 위험"
            lead = f"{_iga(top)} 있지만 재무가 위험해요({fin['why'][0]}). 재무부터 확인하세요."
        elif lg.get("s") is not None and lg["s"] <= LONG_BAD:
            rsn = "장기 부정적"
            lead = f"{_iga(top)} 있지만 장기 전망이 부정적이에요({lg['s']:+d})." + (" 과거 이런 종목이 1년 뒤 시장을 이긴 경우는 33%뿐이었어요." if kr else " 오래 들고 가기에는 걸리는 점이 더 많아요.")
        elif (e.get("ind") or {}).get("rsi") is None or (kr and c.get("t") is None):
            rsn = "기록 부족"
            lead = f"{_iga(top)} 있지만 가격 기록이 짧아, 이미 몰린 상태인지 확인하지 못했어요."
        elif pct is not None and pct <= -3:
            rsn = "하루 급락"
            lead = f"{_iga(top)} 있는데도 하루 새 {abs(pct):.1f}% 내렸어요. 내림세가 멈추는지 먼저 보세요."
        elif osc <= -8 and osc - min(0, wx.get("p") or 0) > -8:
            rsn = "세계 이슈"
            lead = f"{_iga(top)} 있지만 {wx['lb']} 소식에 내리기 쉬운 쪽({wx['g']})이에요. 서두를 자리가 아니에요."
        elif osc <= -8:
            rsn = "신호 나쁨"
            lead = f"{_iga(top)} 있지만 심리·거래량 신호가 나빠요. 서두를 자리가 아니에요."
        elif not facts:
            rsn = "근거 부족"
            lead = "기대·테마 기사뿐이에요. 공시나 사건 보도로 확인된 근거가 아직 없어요."
        else:
            verdict = "buy"
            lead = f"{_iga(top)} {'확인됐고' if facts[0].get('dart') else '있고'}, {state_word(e, calm)}"
    else:
        return None
    # 바로 알릴 만큼 강한가: 점수가 크고, 강한 공시가 있거나 여러 매체가 강한 표현으로 보도
    strong = False
    if verdict == "buy" and total >= float(sc.get("instant_buy_score", 38)):
        strong = any(s["strong"] and (s.get("dart") or s["n"] >= 3) for s in facts)
    elif verdict == "risk" and total <= float(sc.get("instant_risk_score", -35)):
        strong = any(s["strong"] and (s.get("dart") or s["n"] >= 2) for s in bad)
    return {"verdict": verdict, "score": total, "lead": lead, "rsn": rsn, "pros": pros[:5], "cons": cons[:5], "chk": level_text(e), "strong": strong}


def _iga(w):
    """받침에 맞춰 이/가 (괄호로 끝나면 괄호 앞 글자 기준)"""
    base = re.sub(r"\([^)]*\)$", "", w).rstrip()
    ch = base[-1:] or "가"
    has = (ord(ch) - 0xAC00) % 28 != 0 if "가" <= ch <= "힣" else False
    return w + ("이" if has else "가")


def calm_line(c):
    return (f"아직 안 몰림: 심리 {c['t']}°" + (f", 하루 거래 {c['turn']:.1f}%" if c.get("turn") is not None else "") +
            "로 과열 기준(80°·5%)보다 낮아요.")


def hot_word(e, sc):
    """무엇이 과열인지 짧게"""
    pct, c, rsi = e.get("pct"), e.get("ch") or {}, (e.get("ind") or {}).get("rsi")
    if pct is not None and pct >= float(sc.get("chase_pct", 12)):
        return f"하루 새 {pct:+.1f}%"
    if e.get("kind") == "kr_stock" and e.get("type") != "etf":
        if (c.get("turn") or 0) >= 5:
            return f"하루 거래 {c['turn']:.1f}%"
        if (c.get("t") or 0) >= 80:
            return f"심리 {c['t']}°"
    return f"RSI {rsi:.0f}" if rsi is not None else ""


def state_word(e, calm):
    """진입 검토 결론의 뒷부분: 지금 얼마나 몰렸나"""
    c = e.get("ch") or {}
    if calm:
        return f"아직 사람이 몰리지 않았어요(심리 {c['t']}°)."
    if e.get("kind") == "kr_stock" and e.get("type") != "etf":
        if (c.get("t") or 0) >= 70:
            return f"심리는 {c['t']}°로 뜨거워지는 중이에요. 급하게 따라 살 자리는 아니에요."
        if (c.get("turn") or 0) >= 3:
            return f"거래가 하루 {c['turn']:.1f}%로 늘고 있어요. 5%를 넘으면 과열로 봐요."
    if c.get("dis") is not None:
        return f"단기 급등은 아니에요(20일 평균보다 {c['dis'] * 100:+.0f}%)."
    return "단기 급등은 아니에요."


# 정리 검토의 근거: 같은 상태였던 종목이 5일 뒤 시장보다 어땠나 (평균 %, 시장을 이긴 비율 %)
SELL_KR = {"trail_hot": (-1.8, 37, "고점에서 밀렸고 거래도 과열인 종목"), "trail": (0.3, 52, "고점에서 8~20% 밀린 종목"),
           "rise_hot": (-1.6, 44, "많이 올라 과열인 종목"), "rise": (-0.1, 50, "많이 올랐지만 과열은 아닌 종목"), "gap": (-1.6, 43, "20일 평균보다 15% 넘게 오른 종목"),
           "stop_hot": (-1.8, 38, "거래가 과열된 채 물린 종목"), "stop": (0.3, 52, "산 값보다 8% 넘게 내린 종목")}
SELL_US = {"trail": (0.1, 50, "고점에서 8~20% 밀린 종목"), "rise": (-0.1, 49, "저점에서 30% 넘게 오른 종목"), "gap": (-0.2, 49, "20일 평균보다 15% 넘게 오른 종목"),
           "stop": (0.1, 52, "산 값보다 8% 넘게 내린 종목")}


def sell_proof(e, kinds, gap):
    """→ (등급 'strong'|'weak'|'none', 문장)"""
    if e.get("type") == "etf" or is_cn(e.get("code")):
        return "none", "이 종류는 과거 시험을 하지 못해 확률로 말하기 어려워요. 아래 가격을 기준으로 판단하세요."
    kr, c = e.get("kind") == "kr_stock", e.get("ch") or {}
    hot = kr and ((c.get("turn") or 0) >= 5 or (c.get("t") or 0) >= 80)
    if kr:
        k = "trail_hot" if "trail" in kinds and (c.get("turn") or 0) >= 5 else "gap" if gap else "trail" if "trail" in kinds else ("stop_hot" if (c.get("turn") or 0) >= 5 else "stop") if "stop" in kinds else "rise_hot" if hot else "rise"
    else:
        k = "gap" if gap else "trail" if "trail" in kinds else "stop" if "stop" in kinds else "rise"
    ex, win, name = (SELL_KR if kr else SELL_US)[k]
    where = "" if kr else "미국 대형주 시험에서 "
    if win <= 45:
        return "strong", f"매도 근거가 뚜렷해요. {where}{name}은 5일 뒤 시장보다 평균 {abs(ex):.1f}% 뒤처졌고, 이긴 경우는 {win}%뿐이었어요."
    return "weak", f"매도 근거가 약해요. {where}{name}은 5일 뒤 시장과 비슷했어요(평균 {ex:+.1f}%, 이긴 경우 {win}%)."


def review_holding(e, comp, closes, sc, ctx_news, ctx_dart):
    """보유 종목 정리 검토. 조건을 넘으면 dict, 아니면 None.
    문장 순서: 근거가 얼마나 확실한가(proof) → 지금 팔면(lead·sell) → 계속 들고 가면(hold_lead·hold) → 다시 볼 가격(chk)"""
    p, cur = e.get("price"), e.get("currency")
    if p is None or len(closes) < 5:
        return None
    ind, ol = e.get("ind") or {}, e.get("outlook") or {}
    buy = comp.get("buy_price")
    buy = float(buy) if isinstance(buy, (int, float)) and buy > 0 else None
    gain = (p / buy - 1) * 100 if buy else None
    look = closes[-int(sc.get("peak_days", 60)):]
    peak = max(look)
    low = min(look)
    peak_ago = len(look) - 1 - max(i for i, v in enumerate(look) if v == peak)  # 고점이 며칠 전인지
    dd = (p / peak - 1) * 100 if peak else 0
    run = (peak / low - 1) * 100 if low else 0
    sell, kinds = [], []

    def add(w, kind, text):
        sell.append({"w": w, "k": kind, "t": text})
        kinds.append(kind)
    tp, trail, stop = float(sc.get("take_profit_pct", 30)), float(sc.get("trail_pct", 8)), float(sc.get("stop_loss_pct", -10))

    def P(v):
        return _price(v, cur)
    if gain is not None and gain >= tp:
        add(3, "profit", f"수익 {gain:+.0f}%: 평단가 {P(buy)} → 지금 {P(p)}. 정해 둔 기준(+{tp:.0f}%)을 넘었어요.")
    elif gain is None and run >= tp and dd > -3:
        add(3, "profit", f"많이 오름: {len(look)}거래일 최저 {P(low)} → 지금 {P(p)} ({(p / low - 1) * 100:+.0f}%). 고점 바로 아래예요.")
    # 막 꺾인 경우만 (최근 20거래일 안의 고점에서 8~20% 하락). 이미 한참 빠진 종목을 매일 알리진 않아요.
    if -trail * 2.5 < dd <= -trail and peak_ago <= 20 and ((gain is not None and gain > 0) or (gain is None and run >= 20)):
        add(3, "trail", f"고점에서 {dd:.1f}%: {'최근 거래일' if not peak_ago else str(peak_ago) + '거래일 전'} {P(peak)} → 지금 {P(p)}.")
    if gain is not None and gain <= stop:
        add(3, "stop", f"손실 {gain:.1f}%: 평단가 {P(buy)} → 지금 {P(p)}. 정해 둔 기준({stop:.0f}%)에 닿았어요.")
    rsi, ma20 = ind.get("rsi"), ind.get("ma20")
    c = e.get("ch") or {}
    kr = e.get("kind") == "kr_stock" and e.get("type") != "etf"
    gap = bool(ma20 and p >= ma20 * (1 + float(sc.get("ma20_gap_pct", 15)) / 100))
    if gap:
        add(1, "hot", f"급하게 오름: 20일 평균 {P(ma20)}보다 {(p / ma20 - 1) * 100:.0f}% 높아요.")
    elif rsi is not None and rsi >= 75:
        add(1, "hot", f"급하게 오름: RSI {rsi:.0f}로 단기 과열 구간이에요.")
    if kr and (c.get("turn") or 0) >= 5:
        add(1, "hot", f"거래 과열: 닷새 동안 하루 평균 전체 주식의 {c['turn']:.1f}%가 거래됐어요 (과열 기준 5%).")
    elif kr and (c.get("t") or 0) >= 80:
        add(1, "hot", f"심리 과열: 투자 심리 {c['t']}°예요 (과열 기준 80°).")
    fin = fin_of(e)
    if fin and fin["g"] == "위험":
        add(1, "fin", fin_line(fin, "neg"))
    code = e.get("code")
    since = time.time() - 48 * 3600
    dz = [x for x in ctx_dart.get(code, []) if x.get("level") == "danger"]
    bz = [x for x in ctx_news.get(code, []) if x.get("level") == "danger" and (x.get("time") or 0) >= since and ev_grade(x.get("title")) == "B"]
    if dz:
        add(2, "bad", fact_line({"title": dz[0].get("title", ""), "dart": True, "level": "danger"}))
    elif bz:
        add(1, "badnews", fact_line({"title": bz[0].get("title", ""), "n": bz[0].get("nsrc", 1), "level": "danger"}))
    # 20일선 아래로 내려온 것은 시험에서 뒤따르는 하락이 없어서, 무게 없이 알려만 드려요
    if ma20 and p < ma20 and ((gain is not None and gain > 0) or dd <= -trail):
        add(1, "break", f"20일 평균 아래: {P(ma20)}보다 {(1 - p / ma20) * 100:.1f}% 낮아요. 이것만으로는 매도 근거가 안 돼요.")
    if ol and ol.get("score", 0) <= -20:
        add(1, "trend", f"단기 전망: '{ol.get('label')}'({ol.get('score')})이에요.")
    wx = e.get("wx") or {}
    if (wx.get("p") or 0) < 0:
        add(1, "world", f"{wx['t']}: {wx['why']}")
    lg = e.get("lg") or {}
    if lg.get("s") is not None and lg["s"] <= LONG_BAD:
        add(1, "long", long_line(lg))
    weight = sum(x["w"] for x in sell)
    primary = {"profit", "trail", "stop", "bad"} & set(kinds)
    if weight < int(sc.get("sell_min", 3)) or not primary:
        return None
    grade, proof = sell_proof(e, kinds, gap)
    if dz:
        grade, proof = "strong", f"{_iga(fact_word({'title': dz[0].get('title', ''), 'dart': True, 'level': 'danger'}))} 나왔어요. 내용을 먼저 확인하세요."
    hold = []
    for f in sorted(ol.get("factors") or [], key=lambda f: -f["p"]):
        if f["p"] > 0 and f["t"] != "뉴스 분위기":
            hold.append(f"{f['t']}: {f['why']}")
    gz = [x for x in ctx_news.get(code, []) if x.get("level") == "good" and (x.get("time") or 0) >= since and ev_grade(x.get("title")) == "B"]
    if gz:
        hold.insert(0, fact_line({"title": gz[0].get("title", ""), "n": gz[0].get("nsrc", 1), "level": "good"}))
    if lg.get("s") is not None and lg["s"] >= 20:
        hold.append(long_line(lg))
    if fin and fin["g"] == "좋음":
        hold.append(fin_line(fin, "pos"))
    if kr and c.get("t") is not None and c["t"] < 70 and (c.get("turn") or 0) < 3 and "hot" not in kinds:
        hold.append(calm_line(c))
    if (fr_move(c) or 0) >= 0.3:
        hold.append(f"외국인 매수: 보유율이 닷새 새 {c['fr5']:+.1f}%p 늘어 {c['fr']:.1f}%예요.")
    hold = hold[:3]
    word = "정리 검토"
    if "stop" in kinds:
        lead = f"지금 팔면 손실을 {gain:.0f}%에서 멈출 수 있어요."
        word = "손절 검토"
    elif "trail" in kinds:
        lead = (f"지금 팔면 남은 수익 {gain:+.0f}%를 지킬 수 있어요." if gain is not None else "지금 팔면 고점에서 더 밀리는 걸 피할 수 있어요.")
    elif "profit" in kinds or "hot" in kinds:
        lead = (f"지금 팔면 수익 {gain:+.0f}%를 챙기고, 다른 사람들의 차익실현에 밀리는 걸 피할 수 있어요." if gain is not None
                else "지금 팔면 다른 사람들의 차익실현 매물이 나오기 전에 정리할 수 있어요.")
    else:
        lead = "지금 팔면 악재가 가격에 더 반영되기 전에 빠질 수 있어요."
    hold_lead = (f"계속 들고 가면 더 오를 수도 있어요. 들고 갈 근거가 {len(hold)}개 있어요." if hold else
                 "계속 들고 갈 뚜렷한 근거는 지금 없어요.")
    return {"code": code, "name": e.get("name"), "kind": e.get("kind"), "currency": cur, "type": e.get("type"), "st": e.get("st"),
            "price": e.get("price"), "pct": e.get("pct"), "buy": buy, "gain": round(gain, 1) if gain is not None else None,
            "peak": peak, "dd": round(dd, 1), "word": word, "lead": lead, "sell": [x["t"] for x in sell],
            "grade": grade, "proof": proof, "chk": level_text(e), "hold_lead": hold_lead, "hold": hold, "weight": weight}


# ---------------------------------------------------------------- 물타기 (평단가보다 내린 보유 종목을 더 살 때인가)
# 시험: 최근 60거래일 평균가에 산 사람이 8% 넘게 물렸다고 보고, 그날 더 샀을 때 20거래일 뒤를 같은 날 시장 평균과 견줬어요.
#   국내 2026-06~12 (하루 거래대금 20억 원 이상), 미국 S&P 500급 505개 2013~2018. 같은 종목은 10거래일 안에 다시 세지 않았어요.
#   국내는 시가총액 3천억 원이 안 되는 회사에서 효과가 확인되지 않아 빼요. 5조 원이 넘는 회사만 봐도 +2.9%, 이긴 비율 62%로 비슷했어요.
#   흔히 말하는 '5일선·20일선을 되찾으면 물타기'는 시장과 차이가 없어서 쓰지 않아요.
# (시장 대비 %, 시장을 이긴 비율 %, 사례 수, 값이 오른 비율 %, 20거래일 안에 10% 넘게 더 빠진 비율 %)
AVG_KR = {"go": (3.8, 63, 1228, 46, 59), "no": (-3.2, 36, 452, 33, 75), "any": (0.7, 52, 5012, 37, 70)}
AVG_US = {"go": (3.1, 63, 123, 65, 31), "any": (0.0, 51, 5881, 61, 17)}
AVG_BAD = {"계약 해지", "유상증자", "사채 발행", "횡령·수사", "거래정지·상폐", "실적 악화"}      # 이런 보도가 있으면 말려요 (목표가 하향 같은 의견 기사는 빼요)
AVG_LOSS, AVG_TURN, AVG_HOT, AVG_RSI, AVG_OB, AVG_DIS, AVG_CAP = -8, 1, 5, 30, -0.35, -0.20, 3e11


def avg_down(e, buy, dart_items=(), news=(), stop=-10):
    """물린 보유 종목의 물타기 판정 → {"v": go|wait|no|none, "lead", "ck": [[됐나, 문장]], "bad": [], "note", "risk"} (물리지 않았으면 None)
    화면(docs/index.html 의 avgDown)과 같은 기준이에요. 바꾸면 둘 다 바꿔요."""
    p, cur = e.get("price"), e.get("currency")
    if not buy or not p or p >= buy:
        return None
    g = (p / buy - 1) * 100
    kr, c, ind = e.get("kind") == "kr_stock", e.get("ch") or {}, e.get("ind") or {}
    out = {"g": round(g, 1), "ck": [], "bad": [], "note": "", "risk": ""}
    if e.get("type") == "etf" or is_cn(e.get("code")):
        return dict(out, v="none", lead=("ETF는" if e.get("type") == "etf" else "중국·홍콩 주식은") +
                    " 과거 자료로 시험하지 못해서 신호를 드리지 않아요. 아래 계산만 참고하세요.")
    T = AVG_KR if kr else AVG_US
    turn, ob, rsi, ma20 = c.get("turn"), c.get("ob"), ind.get("rsi"), ind.get("ma20")
    ts, day = time.time(), 86400
    for x in dart_items or ():
        if x.get("stock_code") != e.get("code") or x.get("level") != "danger":
            continue
        try:
            t = datetime.fromisoformat(x.get("first_seen") or "").timestamp()
        except ValueError:
            continue
        if ts - t <= 14 * day:
            out["bad"].append(fact_line({"title": x.get("title", ""), "dart": True, "level": "danger"}))
            break
    for x in news or ():
        if x.get("level") == "danger" and ts - (x.get("time") or 0) <= 2 * day and ev_word(x.get("title")) in AVG_BAD:
            out["bad"].append(fact_line({"title": x.get("title", ""), "n": x.get("nsrc", 1), "level": "danger"}))
            break
    fin = fin_of(e)
    if fin and fin["g"] == "위험":
        out["bad"].append(fin_line(fin, "neg"))
    hot = kr and (turn or 0) >= AVG_HOT
    if hot:
        out["bad"].append(f"거래 과열: 닷새 동안 하루 평균 전체 주식의 {turn:.1f}%가 거래됐어요 (과열 기준 {AVG_HOT}%).")
    out["ck"].append([g <= AVG_LOSS, f"손실 크기: 평단가보다 {g:.1f}% ({AVG_LOSS}%보다 더 내려야 해요)"])
    if kr:
        mc = e.get("mc")
        if not mc or mc < AVG_CAP:      # 넘으면 굳이 적지 않아요
            out["ck"].append([False, "회사 크기: 시가총액 " + (f"{mc / 1e8:,.0f}억 원" if mc else "자료 없음") + " (3천억 원 이상에서만 효과가 확인됐어요)"])
        out["ck"].append([turn is not None and turn < AVG_TURN, "거래 식음: 하루 거래 " + (f"{turn:.1f}%" if turn is not None else "자료 없음") + f" ({AVG_TURN}%보다 적어야 해요)"])
        sold = f", 내린 날의 거래 {int((1 - ob) * 50 + 0.5)}% (68% 이상)" if ob is not None else ""
        out["ck"].append([(rsi is not None and rsi <= AVG_RSI) or (ob is not None and ob <= AVG_OB),
                          "팔 사람이 많이 팔았나: RSI " + (f"{rsi:.0f}" if rsi is not None else "자료 없음") + f" ({AVG_RSI} 이하)" + sold + (", 둘 중 하나면 돼요" if sold else "")])
    else:
        dis = p / ma20 - 1 if ma20 else None
        out["ck"].append([dis is not None and dis <= AVG_DIS, "많이 빠짐: 20일 평균보다 " + (f"{dis * 100:+.1f}%" if dis is not None else "자료 없음") + f" ({AVG_DIS * 100:.0f}%보다 더 내려야 해요)"])
    where = "국내 종목은" if kr else "미국 대형주는"
    if out["bad"]:
        out["v"] = "no"
        out["lead"] = "지금은 더 사지 않는 편이 나아요. " + (
            f"거래가 과열된 채 물린 {where} 20거래일 뒤 시장보다 평균 {abs(T['no'][0])}% 뒤처졌고, 이긴 경우는 {T['no'][1]}%뿐이었어요." if hot else
            "값이 더 내릴 수 있는 걱정거리가 남아 있어요.")
    elif all(k[0] for k in out["ck"]):
        a = T["go"]
        out["v"] = "go"
        out["lead"] = f"과거에 결과가 나았던 조건이 모두 모였어요. 이럴 때 더 산 {where} 20거래일 뒤 시장보다 평균 {a[0]}% 나았고, 이긴 경우는 {a[1]}%였어요."
        out["risk"] = f"값이 오른 경우는 {a[3]}%였고, 20거래일 안에 10% 넘게 더 빠진 경우도 {a[4]}%였어요. 한 번에 다 사면 위험해요." + ("" if kr else f" 시험한 사례도 {a[2]}번으로 적어요.")
    else:
        a = T["any"]
        out["v"] = "wait"
        out["lead"] = "아직 기다릴 때예요. " + ("손실이 작아서 서두를 이유가 없어요." if g > AVG_LOSS else
                                         f"물렸다는 이유만으로 더 산 {where} 시장과 거의 같았어요(이긴 경우 {a[1]}%).")
    if g <= stop and out["v"] != "no":
        out["note"] = f"손절 기준({stop:.0f}%)도 지났어요. 손절할지 더 살지 하나로 정하고, 더 산다면 새 평단가로 손절 가격을 다시 잡으세요."
    return out


def embed_avg(e, buy, a):
    p, cur = e.get("price"), e.get("currency")
    new = (buy + p) / 2
    lines = [f"**{a['lead']}**", ""] + say_lines([k[1] for k in a["ck"]], 3) + ["", a["risk"]] + ([a["note"]] if a["note"] else [])
    return {"title": _trim(f"⚡ 💧 [{e.get('name')} · 보유] 물타기 검토 · 손실 {a['g']:.0f}%", 256), "color": COLOR["info"],
            "description": _trim("\n".join(lines).strip(), 2000),
            "fields": [{"name": "현재가", "value": f"{_money(p, cur)} ({_fmt_pct(e.get('pct'))})", "inline": True},
                       {"name": "평단가", "value": _money(buy, cur), "inline": True},
                       {"name": "같은 수량을 더 사면", "value": f"평단가 {_price(new, cur)}, 본전까지 {(new / p - 1) * 100:+.1f}%", "inline": False}],
            "kakao": f"💧 {e.get('name')} 물타기 검토 (손실 {a['g']:.0f}%)\n같은 수량을 더 사면 평단가 {_price(new, cur)}",
            "footer": {"text": "과거 시험에서 나온 참고 신호예요 · 더 살지는 직접 정해요 · 같은 종목은 2주에 한 번만 알려요"}}


# ---------------------------------------------------------------- 점검 알림 (장 시작 1시간 뒤)
BRIEF_LABEL = {"kr": "국내", "us": "미국", "cn": "중국"}


def brief_open(mkt, ts):
    """오늘(가장 최근) 정규장 시작 시각"""
    ses = session_window("kr_index" if mkt == "kr" else "world_index", ts)
    return ses[0] if ses else None


def next_brief_at(mkt, ts, after_min):
    """다음 점검 알림 시각 (공휴일은 따지지 않아요)"""
    kind = "kr_index" if mkt == "kr" else "world_index"
    for add_h in range(0, 24 * 8, 6):
        ses = session_window(kind, ts + add_h * 3600)
        if ses and ses[0] + after_min * 60 > ts:
            return ses[0] + after_min * 60
    return None


# ---------------------------------------------------------------- 시장 점검 (30분마다)
# 국내·미국·중국 지수와 환율·VIX·미국 금리를 같이 보고, 시장끼리 주고받는 영향을 규칙으로 짚어요.
# 대시보드(docs/index.html 의 briefModel)도 같은 기준으로 새로고침할 때마다 계산해요. 기준을 바꾸면 둘 다 바꿔요.
BRIEF_MKTS = {"kr": ("kr_index", "KOSPI", "🇰🇷 국내"), "us": ("world_index", ".INX", "🇺🇸 미국"), "cn": ("world_index", ".SSEC", "🇨🇳 중국")}
SEMI_HINT = ("반도체", "하이닉스", "삼성전자", "한미반도체", "엔비디아", "브로드컴", "마이크론", "TSMC", "AMD")


def market_phase(mkt, ix, ts):
    """('open'|'closed'|'pre', 설명, 장 시작 epoch)"""
    kind, code, _ = BRIEF_MKTS[mkt]
    ses = session_window(kind, ts, code)
    e = ix.get(code) or {}
    if ses and ses[0] <= ts <= ses[1] and e.get("st") == "OPEN":
        mins = int((ts - ses[0]) // 60)
        return "open", "장 시작 직후" if mins < 5 else f"장중 {mins}분째" if mins < 60 else "장중", ses[0]
    nxt = session_window(kind, ts + 20 * 3600, code)
    if nxt and ts < nxt[0] <= ts + 20 * 3600:
        return "pre", datetime.fromtimestamp(nxt[0], KST).strftime("%H:%M") + " 개장", nxt[0]
    return "closed", "장 마감", ses[0] if ses else None


def market_brief(idx_entries, now_obj, ts, held_names=(), prev=None):
    """세 시장을 함께 본 점검 요약. tone(좋음/중립/조심), 시장별 한 줄, 함께 볼 점, 할 일, 지난 점검 대비 변화."""
    ix = {e["symbol"]: e for e in idx_entries if not e.get("missing")}

    def pct(sym):
        return (ix.get(sym) or {}).get("pct")

    def avg(*syms):
        v = [pct(x) for x in syms if pct(x) is not None]
        return sum(v) / len(v) if v else None
    ph = {m: market_phase(m, ix, ts) for m in BRIEF_MKTS}
    kr, us, cn = avg("KOSPI", "KOSDAQ"), avg(".INX", ".IXIC"), avg(".SSEC", ".HSI")
    sox, vix, fx, bond = pct(".SOX"), ix.get(".VIX") or {}, ix.get("FX_USDKRW") or {}, pct("US10YT=RR")
    cny = ix.get("FX_CNYKRW") or {}

    def seg(pairs):
        return " · ".join(f"{n} {_fmt_pct(pct(sym))}" for n, sym in pairs if pct(sym) is not None)
    lines, mlines = [], {}
    for m, pairs in (("kr", [("코스피", "KOSPI"), ("코스닥", "KOSDAQ")]),
                     ("us", [("S&P", ".INX"), ("나스닥", ".IXIC"), ("반도체", ".SOX")]),
                     ("cn", [("상해", ".SSEC"), ("항셍", ".HSI")])):
        body = seg(pairs)
        if body:
            mlines[m] = f"{BRIEF_MKTS[m][2]} {ph[m][1]} · {body}"
            lines.append(mlines[m])
    if fx.get("price") is not None:
        mlines["fx"] = (f"💱 달러/원 {fx['price']:,.1f} ({_fmt_pct(fx.get('pct'))})"
                        + (f" · 위안/원 {cny['price']:,.2f}" if cny.get("price") is not None else ""))
        lines.append(mlines["fx"])
    # 분위기 = 이유(요인)들의 점수 합. 열린 시장은 무겁게, 지난 마감 값은 가볍게 봐요 (이미 가격에 반영됐을 수 있어서)
    held_semi = sorted(n for n in held_names if any(h in n for h in SEMI_HINT))
    F = []

    def add(p, t, why):
        p = round(p, 1)
        if abs(p) >= 0.1:
            F.append({"p": p, "t": t, "why": why})
    us_w = session_window("world_index", ts, ".INX")
    us_fresh = ph["us"][0] == "open" or (us_w and 0 <= ts - us_w[1] < 12 * 3600)
    fut = now_obj.get("fut") or {}
    fut = fut if ph["us"][0] != "open" and us_fut_on(ts) and ts - fut.get("t", 0) < 45 * 60 else None
    fv = (fut["nq"] + fut["es"]) / 2 if fut else None
    if fut and "us" in mlines:
        i = lines.index(mlines["us"])
        mlines["us"] = lines[i] = mlines["us"] + f" · 선물 나스닥 {_fmt_pct(fut['nq'])}"
    if kr is not None:
        w = 1.0 if ph["kr"][0] == "open" else 0.5
        add(_clip(kr * w, -3, 3), "국내 증시" + ("" if w == 1 else " (지난 마감)"),
            f"코스피·코스닥 평균 {kr:+.1f}%" + ("" if w == 1 else ". 이미 지난 장 가격이라 가볍게 봐요") + ".")
    if us is not None:
        w = 1.0 if us_fresh else 0.25 if fut else 0.5       # 선물이 움직이고 있으면 지난 마감은 더 가볍게
        add(_clip(us * w, -3, 3), "미국 증시" + (" (장중)" if ph["us"][0] == "open" else " (밤사이 마감)" if w == 1 else " (지난 마감)"),
            f"S&P 500·나스닥 평균 {us:+.1f}%" + (". 다음 국내 장 출발에 영향을 줘요" if ph["us"][0] != "open" and w == 1 else "") + ".")
    if fv is not None:
        nxo = session_window("world_index", ts + 24 * 3600, ".INX")
        add(_clip(fv * 0.8, -2.4, 2.4), "미국 지수선물",
            f"나스닥100 {fut['nq']:+.1f}% · S&P500 {fut['es']:+.1f}%. 다음 미국 장"
            + (f"({datetime.fromtimestamp(nxo[0], KST):%H:%M} 개장)" if nxo else "") + " 분위기를 미리 보여줘요.")
    if sox is not None:
        w = 1.0 if us_fresh else 0.5
        add(_clip(sox * 0.4 * w, -1.5, 1.5), "미국 반도체",
            f"필라델피아 반도체 {sox:+.1f}%. 코스피는 반도체 비중이 커서 이 흐름을 따라가곤 해요"
            + (f" (보유 중: {', '.join(held_semi[:3])})" if held_semi else "") + ".")
    if cn is not None:
        w = 0.5 if ph["cn"][0] == "open" else 0.3
        add(_clip(cn * w, -1.5, 1.5), "중국 증시" + ("" if ph["cn"][0] == "open" else " (지난 마감)"),
            f"상해·항셍 평균 {cn:+.1f}%. 화장품·면세·철강·화학처럼 중국 관련 국내주에 영향을 줘요.")
    fxp = fx.get("pct")
    if fxp is not None:
        add(_clip(-fxp, -1.5, 1.5), "원화 강세" if fxp < 0 else "원화 약세",
            f"달러/원 {fxp:+.1f}%. " + ("외국인이 국내 주식을 사기 좋아져요 (수출주에는 조금 불리)." if fxp < 0 else
                                       "외국인 매도가 늘 수 있어요 (수출주에는 유리)."))
    vp, vpct = vix.get("price"), vix.get("pct")
    pv = 0
    if vp is not None:
        pv = (-1.5 if vp >= 25 else -0.5 if vp >= 20 else 0) + (-1 if (vpct or 0) >= 10 else 0.5 if (vpct or 0) <= -10 else 0)
        add(pv, "변동성(VIX)", f"VIX {vp:.1f}" + (f" ({vpct:+.0f}%)" if vpct is not None else "") +
            (". 시장 불안이 커요" if pv < 0 else ". 불안이 줄고 있어요") + ".")
    if bond is not None and abs(bond) >= 1.5:
        add(-0.5 if bond > 0 else 0.5, "미국 금리", f"미국 10년 금리 {bond:+.1f}%. 금리가 오르면 성장주(기술주)에 부담이에요.")
    # 세계 이슈: 합쳐서 ±1.5 까지. VIX 가 이미 크게 뛰었으면 같은 불안을 두 번 세지 않게 70%만
    world = (now_obj.get("world") or {}).get("items") or []
    wtot = sum(abs(w["p"]) for w in world)
    react = " · ".join(x for x in (f"미국 선물 {_fmt_pct(fv)}" if fv is not None else "", f"VIX {vpct:+.0f}%" if vpct is not None else "",
                                   *(f"{nm} {_fmt_pct(v)}" for nm, v in (("유가", (fut or {}).get("oil", pct("CLcv1"))), ("국제 금", (fut or {}).get("gold", pct("GCcv1")))) if v is not None)) if x)
    for w in world:
        eased = w["dir"] < 0 and pv <= -1
        add(w["p"] * min(1.0, 1.5 / wtot) * (0.7 if eased else 1), "세계 이슈 · " + w["label"],
            world_why(w, ts, react if w is world[0] else "", held_names, eased))
        if F and F[-1]["t"].endswith(w["label"]):
            F[-1]["world"] = True
    china = (now_obj.get("china") or {}).get("stories") or []
    # 중국 뉴스: 방향이 있는 소식 3건까지, 많이 보도된 건(5곳 이상) 1점, 아니면 0.6점. 합이 2점을 넘으면 비율대로 줄여요
    # 같은 주제(예: 반도체 통제 기사 여러 건)는 한 번만 세요. 대표는 가장 많이 보도된 기사
    cn_news, seen_lb = [], {}
    for x in sorted(china, key=lambda x: -x.get("n", 1)):   # 많이 보도된 것부터
        im = x.get("impact") or china_read([x.get("title", "")], [])
        if not im["dir"]:
            continue
        if im["label"] in seen_lb:
            seen_lb[im["label"]] += 1
            continue
        if len(cn_news) < 3:
            seen_lb[im["label"]] = 1
            cw = {"높음": 1.0, "보통": 0.8, "낮음": 0.5, "엇갈림": 0.4}.get(im.get("conf"), 0.7)
            cn_news.append((x, im, im["dir"] * (1.0 if x.get("n", 1) >= 5 else 0.6) * cw))
    tot = sum(abs(v) for _, _, v in cn_news)
    for x, im, v in cn_news:
        more = seen_lb.get(im["label"], 1) - 1
        add(v * min(1.0, 2.0 / tot), "중국 뉴스 · " + im["label"],
            f"{_trim(x['title'], 46)} ({x.get('n', 1)}곳" + (f" · 같은 주제 {more}건 더" if more else "")
            + (f" · 확신 {im['conf']}" if im.get("conf") and im.get("conf") != "엇갈림" else "") + f"). {im['why']}")
    score = sum(f["p"] for f in F)
    F.sort(key=lambda f: -abs(f["p"]))
    notes = []
    for m in ("kr", "us", "cn"):
        if ph[m][0] == "open" and ph[m][2] and ts - ph[m][2] < 3600:
            notes.append(f"{BRIEF_MKTS[m][2][3:]} 장 초반이라 흔들림이 커요. 새로 들어가는 건 "
                         f"{datetime.fromtimestamp(ph[m][2] + 3600, KST):%H:%M} 이후가 덜 흔들려요.")
    tone = "좋음" if score >= 1.5 else "조심" if score <= -1.5 else "중립"
    sell, buy, risk = now_obj.get("sell") or [], now_obj.get("buy") or [], now_obj.get("risk") or []
    open_m = [m for m in BRIEF_MKTS if ph[m][0] == "open"]
    todo = []
    if sell:
        todo.append(f"보유 정리 검토 {len(sell)}개({sell[0]['name']}부터)")
    live_buy = [p for p in buy if p.get("mkt") in open_m]
    if live_buy:
        todo.append(f"진입 검토 {len(live_buy)}개(지금 열린 시장)")
    elif buy:
        todo.append(f"진입 검토 {len(buy)}개(그 시장이 열리면)")
    todo = ("할 일: " + " · ".join(todo)) if todo else "서두를 신호는 없어요. 지켜보면 돼요"
    diff = []
    cur = {"sell": [r["code"] for r in sell], "buy": [p["code"] for p in buy], "risk": [p["code"] for p in risk],
           "ix": {k: pct(k) for k in ("KOSPI", ".INX", ".SSEC") if pct(k) is not None},
           "world": [w["key"] for w in world if abs(w["p"]) >= 0.5]}
    if fv is not None:
        cur["ix"]["FUT"] = round(fv, 2)
    new = {"sell": [], "buy": [], "risk": []}
    if prev:
        names = {r["code"]: r["name"] for r in sell + buy + risk}
        for k, lab in (("sell", "정리 검토"), ("buy", "진입 검토"), ("risk", "위험")):
            new[k] = [c for c in cur[k] if c not in (prev.get(k) or [])]
            gone = [c for c in (prev.get(k) or []) if c not in cur[k]]
            if new[k]:
                diff.append(f"새 {lab}: " + ", ".join(names.get(c, c) for c in new[k][:4]))
            if gone:
                diff.append(f"{lab}에서 빠짐 {len(gone)}개")
        for w in world:
            if w["key"] in cur["world"] and w["key"] not in (prev.get("world") or []):
                diff.insert(0, f"새 세계 이슈: {w['label']}")
        for k, n, gap in (("KOSPI", "코스피", 0.3), (".INX", "S&P", 0.3), (".SSEC", "상해", 0.3), ("FUT", "미국 선물", 0.5)):
            a, b = (prev.get("ix") or {}).get(k), cur["ix"].get(k)
            if a is not None and b is not None and abs(b - a) >= gap:
                diff.append(f"{n} {b - a:+.1f}%p")
    else:
        new = {k: list(cur[k]) for k in ("sell", "buy", "risk")}
    changed = bool(diff)
    if prev and not diff:
        diff.append("큰 변화 없음")
    return {"tone": tone, "score": round(score, 1), "factors": F, "lines": lines, "mlines": mlines, "notes": notes, "todo": todo, "changed": changed,
            "open": open_m, "diff": diff, "new": new, "snap": cur}


def embed_market_brief(b, when, now_obj, dash, prev_at=None, next_at=None):
    icon = {"좋음": "🟢", "조심": "🟠"}.get(b["tone"], "⚪")
    sell, buy, risk = now_obj.get("sell") or [], now_obj.get("buy") or [], now_obj.get("risk") or []
    china = (now_obj.get("china") or {}).get("stories") or []
    d = [f"{icon} **분위기 {b['tone']} ({b['score']:+.1f})** · {b['todo']}", ""] + b["lines"]
    def top3(sign):         # 큰 것 3개. 세계 이슈는 순위가 밀려도 꼭 보여줘요
        fs = [f for f in b.get("factors", []) if f["p"] * sign > 0]
        return fs[:3] + [f for f in fs[3:] if f.get("world")][:1]
    good, bad = top3(1), top3(-1)
    if good or bad:
        d += ["", f"**왜 {b['tone']}인가요?**"]
        d += [f"➕ {f['p']:+.1f} {f['t']} — {f['why']}" for f in good]
        d += [f"➖ {f['p']:+.1f} {f['t']} — {f['why']}" for f in bad]
    if b["notes"]:
        d += [f"⏱ {x}" for x in b["notes"][:3]]

    def names(lst, fn):
        return ", ".join(fn(x) for x in lst[:4]) + (f" 외 {len(lst) - 4}" if len(lst) > 4 else "")
    if sell:
        d += ["", f"**📤 보유 정리 검토 {len(sell)}**: " + names(sell, lambda r: f"{r['name']}"
                                                                 + (f"({r['gain']:+.0f}%)" if r.get("gain") is not None else ""))]
    if buy:
        d += [f"**🟢 진입 검토 {len(buy)}**: " + names(buy, lambda p: f"{p['name']}[{BRIEF_LABEL.get(p.get('mkt'), '')}] {p['score']:+d}")]
    if risk:
        d += [f"**🔴 위험 {len(risk)}**: " + names(risk, lambda p: f"{p['name']}[{BRIEF_LABEL.get(p.get('mkt'), '')}]")]
    if china:
        d += ["", "**🇨🇳 중국 주요 뉴스**"] + [f"· [{_trim(x['title'], 60)}]({x['url']}) ({x.get('n', 1)}곳)" if x.get("url") else
                                         f"· {_trim(x['title'], 60)} ({x.get('n', 1)}곳)" for x in china[:2]]
    if b["diff"]:
        d += ["", (f"**지난 점검({prev_at}) 이후**: " if prev_at else "**지난 점검 이후**: ") + " · ".join(b["diff"])]
    if dash:
        d += ["", f"[대시보드 '지금 볼 것'에서 그래프와 이유 보기]({dash})"]
    short = (f"🧭 시장 점검 {when} · {icon}{b['tone']}\n{b['todo']}\n"
             + "\n".join(x[:46] for x in b["lines"][:3]))
    foot = "국내·미국·중국 중 한 곳이라도 열려 있을 때 · 바뀐 게 있으면 바로, 없으면 30분마다 자세히" + (f" · 다음 확인 {next_at}" if next_at else "") + " · 규칙 기반 참고 신호예요. 판단은 직접 하세요."
    return {"title": f"🧭 시장 점검 · {when}", "color": COLOR["brief"], "description": _trim("\n".join(d), 3800),
            "footer": {"text": foot}, "kakao": _trim(short, 200)}


def embed_brief_compact(b, when, prev_at=None):
    """바뀐 게 없을 때의 짧은 점검 (열린 시장 시세 + 할 일). 카카오톡으로는 보내지 않아요"""
    icon = {"좋음": "🟢", "조심": "🟠"}.get(b["tone"], "⚪")
    rows = [b["mlines"][m] for m in ("kr", "us", "cn") if m in b["open"] and m in b["mlines"]]
    if "fx" in b["mlines"]:
        rows.append(b["mlines"]["fx"])
    desc = "\n".join(rows + [b["todo"]])
    return {"title": f"🧭 {when} · {icon} {b['tone']} · " + (f"{prev_at} 이후 큰 변화 없음" if prev_at else "큰 변화 없음"),
            "color": COLOR["brief"], "description": _trim(desc, 1500), "_quiet": True,
            "footer": {"text": "바뀐 게 있거나 30분이 지나면 자세한 점검이 와요"}}


def next_brief30(ts, every_min=30, open_only=True, mkts=("kr", "us", "cn")):
    """다음 30분 점검 시각 (세 시장 중 한 곳이라도 정규장인 칸만. 공휴일은 따지지 않아요)"""
    step = int(every_min * 60)
    t = (int(ts) // step + 1) * step
    for _ in range(int(4 * 86400 / step)):
        if not open_only or any((lambda w: w and w[0] <= t < w[1])(session_window(BRIEF_MKTS[m][0], t, BRIEF_MKTS[m][1])) for m in mkts):
            return t
        t += step
    return None


def embed_brief_head(mkt, when, mood, counts, dash):
    lab = BRIEF_LABEL[mkt]
    parts = [f"{k} {v}" for k, v in counts if v]
    desc = (mood + "\n" if mood else "") + (" · ".join(parts) if parts else "오늘은 조건을 넘은 종목이 없어요. 그대로 지켜보면 돼요.")
    if dash:
        desc += f"\n[대시보드 '지금 볼 것'에서 한눈에 보기]({dash})"
    short = f"🧭 {lab} 장 점검 {when}" + (f" · {mood}" if mood else "") + "\n" + (" · ".join(parts) if parts else "조건을 넘은 종목 없음")
    return {"title": f"🧭 {lab} 장 점검 · {when}", "color": COLOR["brief"], "description": _trim(desc, 2000),
            "footer": {"text": "장 시작 1시간 뒤 점검 · 규칙 기반 참고 신호예요. 판단은 직접 하세요."}, "kakao": short}


def say_lines(items, n):
    """'라벨: 문장' 목록 → 디스코드 줄 ('· **라벨** 문장')"""
    out = []
    for s in (items or [])[:n]:
        s = str(s)
        i = s.find(": ")
        out.append(f"· **{s[:i]}** {_trim(s[i + 2:], 110)}" if 0 < i <= 20 else f"· {_trim(s, 120)}")
    return out


def _tags_of(items, n):
    return ", ".join(_trim(str(x).split(": ", 1)[0], 18) for x in (items or [])[:n])


SELL_GRADE = {"strong": "매도 근거 뚜렷", "weak": "매도 근거 약함", "none": "시험 자료 없음"}


def embed_sell(r, instant=False):
    cur = r.get("currency")
    gain = f" · 수익 {r['gain']:+.0f}%" if r.get("gain") is not None else ""
    head = ("⚡ " if instant else "") + f"📤 [{r['name']} · 보유] {r['word']}{gain}"
    gr = SELL_GRADE.get(r.get("grade"), "")
    lines = ([f"**{gr}** — {r['proof'].split('. ', 1)[-1]}"] if gr else []) + ["", f"**{r['lead']}**"] + say_lines(r["sell"], 3)
    lines += ["", f"**{r['hold_lead']}**"] + say_lines(r["hold"], 3)
    if r.get("chk"):
        lines += ["", "**다시 볼 가격** " + " · ".join(r["chk"])]
    fields = [{"name": "현재가", "value": f"{_money(r.get('price'), cur)} ({_fmt_pct(r.get('pct'))})", "inline": True}]
    if r.get("buy"):
        fields.append({"name": "평단가", "value": _money(r["buy"], cur), "inline": True})
    kk = (f"📤 {r['name']} {r['word']}{gain}\n{gr}\n팔면: {r['lead'].replace('지금 팔면 ', '')} ({_tags_of(r['sell'], 2)})\n"
          f"들고 가면: " + (f"근거 {len(r['hold'])}개({_tags_of(r['hold'], 3)})" if r["hold"] else "뚜렷한 근거 없음"))
    return {"title": _trim(head, 256), "color": COLOR["sell"], "description": _trim("\n".join(lines).strip(), 2000),
            "fields": fields, "kakao": ("⚡ " if instant else "") + kk,
            "footer": {"text": ("장중에 새로 생긴 신호라 바로 알려요 · " if instant else "") + "팔지 말지는 직접 정해요 · 일부만 정리하는 방법도 있어요"}}


def embed_pick(p, instant=False):
    cur = p.get("currency")
    icon, word, color = {"buy": ("🟢", "진입 검토", COLOR["good"]), "risk": ("🔴", "위험", COLOR["danger"]),
                         "watch": ("👀", "지켜보기", COLOR["info"])}[p["verdict"]]
    title = ("⚡ " if instant else "") + f"{icon} [{p['name']} · {BRIEF_LABEL.get(p.get('mkt'), '')}] {word} · 점수 {p['score']:+d}"
    lines = [f"**{p['lead']}**"]
    if p["verdict"] != "risk" and p.get("pros"):
        lines += ["", "**확인된 점**"] + say_lines(p["pros"], 3)
    if p.get("cons"):
        lines += ["", "**걸리는 점**" if p["verdict"] != "risk" else "**피할 이유**"] + say_lines(p["cons"], 3)
    if p.get("chk"):
        lines += ["", "**다시 볼 가격** " + " · ".join(p["chk"])]
    kk = f"{icon} {p['name']} {word} ({p['score']:+d}) {_money(p.get('price'), cur)} {_fmt_pct(p.get('pct'))}\n"
    if p["verdict"] != "risk":
        kk += "확인: " + (_tags_of(p.get("pros"), 3) or "없음") + ("\n걸림: " + _tags_of(p["cons"], 2) if p.get("cons") else "")
    else:
        kk += "피할 이유: " + _tags_of(p.get("cons"), 3)
    e = {"title": _trim(title, 256), "color": color, "description": _trim("\n".join(lines), 2000),
         "fields": [{"name": "현재가", "value": f"{_money(p.get('price'), cur)} ({_fmt_pct(p.get('pct'))})", "inline": True}],
         "footer": {"text": ("강한 신호라 장중에 바로 알려요 · " if instant else "") + "경제 뉴스·공시에서 찾은 미보유 종목 · 규칙 기반 참고 신호"},
         "kakao": ("⚡ " if instant else "") + kk}
    if p.get("url", "").startswith("http"):
        e["url"] = p["url"]
    return e


# ---------------------------------------------------------------- 상태 관리
def update_status(state, source, ok, message, alerts):
    """소스별 정상/오류 상태 기록. 오래 실패하면 경고, 회복되면 복구 알림. 바뀌었으면 True."""
    st = state.setdefault("status", {}).setdefault(source, {})
    t = now()
    label = LABEL.get(source, source)
    changed = False
    if ok is None:
        if st.get("state") != "off":
            st.clear()
            st["state"] = "off"
            changed = True
        st["message"] = message
    elif ok:
        if st.get("state") != "ok":
            if st.get("warned"):
                alerts.append(system_embed(f"✅ {label} 다시 정상", "확인이 다시 잘 되고 있어요."))
            st.clear()
            st["state"] = "ok"
            changed = True
        if st.get("message") != message:
            changed = True
        st["message"] = message
    else:
        if st.get("state") != "fail":
            st.clear()
            st["state"] = "fail"
            st["since"] = t.isoformat(timespec="minutes")
            changed = True
        st["message"] = message
        since = datetime.fromisoformat(st["since"])
        if not st.get("warned") and t - since >= timedelta(minutes=FAIL_WARN_MINUTES):
            st["warned"] = True
            changed = True
            hint = {
                "g2b": "\n\n키를 막 발급받았다면 몇 시간 기다려 보세요. 계속되면 README의 '문제 해결'을 확인하세요.",
                "github": "\n\nGitHub 토큰이 만료됐거나 권한이 바뀌었을 수 있어요. `radar setup` 으로 토큰을 다시 넣으세요.",
                "dart": "\n\n휴대폰의 인터넷 연결이나 OpenDART 인증키를 확인하세요.",
                "market": "\n\n네이버 증권 응답이 막혔거나 휴대폰 인터넷 문제일 수 있어요. 공시·입찰 알림은 그대로 동작해요.",
            }.get(source, "")
            alerts.append(system_embed(f"⚠️ {label} 실패가 계속되고 있어요", f"{message}{hint}"))
    return changed


def soft_status(state, source, message):
    """잠깐 늦어지는 상태(slow): 화면에만 노란 점으로 보여주고 알림은 보내지 않아요"""
    st = state.setdefault("status", {}).setdefault(source, {})
    changed = st.get("state") != "slow" or st.get("message") != message
    if st.get("state") != "slow":
        st.clear()
        st.update(state="slow", since=now().isoformat(timespec="minutes"))
    st["message"] = message
    return changed


def merge_items(old, new):
    ids = {x["id"] for x in new}
    return new + [x for x in old if x["id"] not in ids]


def schedule_text(s):
    a, b = s["fast_hours"]
    days = "평일 " if s.get("fast_weekdays_only", True) else ""
    def m(sec):
        return f"{sec // 60}분" if sec >= 60 else f"{sec}초"
    text = (f"{days}{a:02d}~{b:02d}시: 공시 {m(s['dart_fast_seconds'])}·입찰 {m(s['g2b_fast_seconds'])}마다 / "
            f"그 외: 공시 {m(s['dart_slow_seconds'])}·입찰 {m(s['g2b_slow_seconds'])}마다")
    k = int(s.get("dart_unheld_every", 1))
    if k > 1:
        text += f" (미보유 종목 공시는 {k}배 간격)"
    return text


# ---------------------------------------------------------------- 본체
class Radar:
    def __init__(self, args):
        self.args = args
        self.cfg = load_json(CONFIG_PATH)
        if self.cfg is None:
            sys.exit("config.json 이 없습니다.")
        err = validate_config(self.cfg)
        if err:
            sys.exit(f"config.json 오류: {err}")
        self.state = load_json(STATE_PATH, {}) or {}
        self.data = load_json(DATA_PATH, {}) or {}
        self.dart_key = os.environ.get("DART_API_KEY", "").strip()
        self.g2b_key = os.environ.get("DATA_GO_KR_KEY", "").strip()
        self.webhook = os.environ.get("DISCORD_WEBHOOK_URL", "").strip()
        token = os.environ.get("GITHUB_TOKEN", "").strip()
        repo = os.environ.get("GITHUB_REPO", "").strip()
        self.gh = GitHub(token, repo) if (token and repo and not args.dry_run) else None
        self.dash = dashboard_url(repo)
        kkey = os.environ.get("KAKAO_REST_KEY", "").strip()
        self.kakao = Kakao(kkey, os.environ.get("KAKAO_CLIENT_SECRET", "").strip()) if (kkey and not args.dry_run) else None
        self.next = {"dart": 0.0, "g2b": 0.0, "cfg": 0.0, "market": 0.0, "disc": 0.0, "dall": 0.0, "cn": 0.0, "fin": time.time() + 90}
        self.kr_names = None          # 국내 상장사 이름표 {at, names}
        self.kr_names_fail = 0.0
        self.name_idx = None
        self.name_idx_key = None
        self.g2b_job = None           # 나라장터를 받는 중이면 {at, done, items|err}
        self.fin = load_json(FIN_PATH, {}) or {}     # 재무 요약 {kr: {코드: 22칸}, us: {티커: 22칸}, raw: {...}, meta: {...}}
        self.fin_tried = {}           # 이번에 켠 뒤로 물어본 회사 (보고서별)
        self.fin_us = None            # 미국 표를 받는 중이면 {jobs, got, tick, ...}
        self.fin_dirty = not args.dry_run and bool(self.fin.get("kr") or self.fin.get("us"))
        self.fin_fail = {"kr": 0.0, "us": 0.0}
        self.last_fin_upload = 0.0
        self.flow = load_json(FLOW_PATH, {}) or {}   # {c: {코드: {날짜: [개인, 외국인, 기관, 종가, 거래량]}}, ix: {KOSPI: {날짜: {시각: [개인, 외국인, 기관(억 원)]}}}}
        self.flow_try, self.flow_skip, self.flow_bad, self.flow_dirty, self.last_flow_upload = {}, {}, 0.0, False, 0.0
        self.mcache = load_json(MARKET_CACHE_PATH, {}) or {}
        self.saved_mcache_text = None
        self.market_text = None
        self.uploaded_market_text = None
        self.last_market_upload = 0.0
        self.charts, self.chart_text, self.chart_body, self.chart_sha, self.chart_new, self.chart_at, self.chart_min = {}, None, None, None, False, 0.0, {}   # 봉차트 자료 {종류:코드: {"d": 일봉, "m": 1분봉}}
        self.market_upload_err = None
        self.last_data_upload = 0.0
        self.last_alive_upload = 0.0
        self.upload_backoff_until = 0.0
        self.dart_round = 0
        self.uploaded_data_text = None
        self.saved_state_text = None
        self.saved_data_text = None

    # --- 설정
    @property
    def sched(self):
        s = dict(DEFAULT_SCHEDULE)
        s.update(self.cfg.get("schedule", {}))
        return s

    def interval(self, src, t):
        s = self.sched
        a, b = s["fast_hours"]
        weekday_ok = (t.weekday() < 5) or not s.get("fast_weekdays_only", True)
        fast = weekday_ok and a <= t.hour < b
        return float(s[f"{src}_{'fast' if fast else 'slow'}_seconds"])

    def dart_daily_estimate(self):
        s = self.sched
        a, b = s["fast_hours"]
        fast_h = max(0, b - a)
        runs = fast_h * 3600 / s["dart_fast_seconds"] + (24 - fast_h) * 3600 / s["dart_slow_seconds"]
        held, unheld = count_held(self.cfg, dart_only=True)
        est = runs * held + runs * unheld / max(1, int(s.get("dart_unheld_every", 1)))
        if self.dart_all_on():  # 시장 전체 공시 (1분마다, 바쁠 때 한 번에 2~3쪽)
            d = self.dcfg
            est += 1.2 * (fast_h * 3600 / float(d["dart_seconds"]) + (24 - fast_h) * 3600 / float(d["dart_slow_seconds"]))
        return int(est)

    def sync_config(self, alerts):
        try:
            text = self.gh.get("config.json")
        except Exception as e:  # noqa: BLE001
            log(f"설정 동기화 실패 (무시하고 계속): {e}")
            return
        if text is None:
            return
        try:
            remote = json.loads(text)
        except json.JSONDecodeError as e:
            alerts.append(system_embed("⚠️ GitHub의 config.json 형식 오류",
                                       f"고친 내용에 오류가 있어 이전 설정을 계속 써요.\n{e}"))
            return
        if remote == self.cfg:
            return
        err = validate_config(remote)
        if err:
            alerts.append(system_embed("⚠️ GitHub의 config.json 내용 오류", f"이전 설정을 계속 써요.\n{err}"))
            return
        changes = config_diff(self.cfg, remote)
        self.cfg = remote
        self.dart_round = 0  # 다음 확인에 미보유 종목까지 바로 포함
        save_text(CONFIG_PATH, text if text.endswith("\n") else text + "\n")
        held, unheld = count_held(remote)
        log(f"설정 변경 반영: 보유 {held} · 미보유 {unheld} · " + " / ".join(changes))
        alerts.append(system_embed("⚙️ 설정 변경을 반영했어요",
                                   "\n".join(changes + [""] if changes else []) +
                                   f"보유 {held}개 · 미보유 {unheld}개 · 일정 {len(remote.get('events', []))}개"))
        self.next["dart"] = 0.0  # 바로 다시 확인
        self.next["market"] = 0.0

    def news_alert_ok(self, code, level, ts, m):
        """같은 종목·같은 방향 뉴스 알림은 몇 시간에 한 번, 하루 최대 몇 건까지만"""
        log_ = self.state.setdefault("news_alerts", {})
        hist = [x for x in log_.get(code, []) if ts - x[0] < 86400]
        cool = float(m.get("news_alert_cooldown_hours", 3)) * 3600
        if any(x[1] == level and ts - x[0] < cool for x in hist) or len(hist) >= int(m.get("news_alert_daily_max", 4)):
            log_[code] = hist
            return False
        log_[code] = hist + [[int(ts), level]]
        return True

    @property
    def mcfg(self):
        m = dict(DEFAULT_MARKET)
        m.update(self.cfg.get("market", {}))
        return m

    @property
    def dcfg(self):
        d = dict(DEFAULT_DISCOVER)
        d.update(self.cfg.get("discover", {}))
        return d

    @property
    def scfg(self):
        s = dict(DEFAULT_SIGNALS)
        s.update(self.cfg.get("signals", {}))
        return s

    @property
    def ccfg(self):
        c = dict(DEFAULT_CHINA)
        c.update(self.cfg.get("china", {}))
        return c

    def china_on(self):
        return bool(self.dcfg.get("enabled", True) and self.ccfg.get("enabled", True))

    def held_codes(self):
        return {c["stock_code"] for c in self.cfg.get("dart", {}).get("companies", []) if is_held(c)}

    # --- 종목 발굴
    def name_index(self, ts):
        """국내 상장사 이름표(DART, 일주일마다 새로) + 미국 이름표"""
        data = self.kr_names
        if data is None:
            data = self.kr_names = load_json(KR_NAMES_PATH, {}) or {}
        if (ts - data.get("at", 0) > 7 * 86400 or not data.get("corps")) and self.dart_key and ts - self.kr_names_fail > 6 * 3600:
            try:
                names, corps = kr_names_from_corpcode(http_get(DART_CORP_URL, {"crtfc_key": self.dart_key}, timeout=120, raw=True))
                if len(names) < 1000:
                    raise RuntimeError(f"상장사가 {len(names)}개뿐이에요")
                data = self.kr_names = {"at": int(ts), "names": names, "corps": corps}
                if not self.args.dry_run:
                    save_text(KR_NAMES_PATH, json.dumps(data, ensure_ascii=False, separators=(",", ":")))
                log(f"국내 상장사 이름표 갱신: {len(names)}개")
            except Exception as e:  # noqa: BLE001
                self.kr_names_fail = ts
                log(f"국내 상장사 이름표 못 받음 (6시간 뒤 다시, 그동안 주요 종목만 찾아요): {_trim(str(e), 120)}")
        if self.name_idx is None or self.name_idx_key != data.get("at"):
            self.name_idx = build_name_index(data.get("names") or {})
            self.name_idx_key = data.get("at")
        return self.name_idx

    def disc_name(self, code, mkt, fallback):
        if mkt == "kr":
            return ((self.kr_names or {}).get("names") or {}).get(code) or fallback
        for c, ko, en in US_STOCKS + CN_STOCKS:
            if c == code:
                return ko[0]
        return fallback

    def discover(self, ts, cache, m, ctx, due, targets):
        """경제 뉴스(2분마다)와 시장 전체 공시(1분마다) → 아직 안 산 종목 후보. 분류는 매번 새 시세로."""
        d = self.dcfg
        disc = cache.setdefault("disc", {})
        if not d.get("enabled", True):
            disc.clear()
            return {"picks": [], "stories": [], "scan": {"off": True}}
        ex = self.held_codes() | set(d.get("exclude") or [])
        ex_base = {x.split(".")[0] for x in ex}

        def skip(code):
            return code in ex or code.split(".")[0] in ex_base
        t = now()
        busy = (t.weekday() < 5 and 7 <= t.hour < 23) or any(
            (q or {}).get("status") == "OPEN" for k, q in cache.get("q", {}).items() if k.startswith(("kr_index", "world_index")))
        news_due = due and ts >= self.next["disc"]
        dart_due = self.dart_all_on() and ts >= self.next["dall"]
        scan = disc.setdefault("scan", {})
        if news_due:
            self.next["disc"] = ts + float(d["every_minutes"] if busy else d["night_minutes"]) * 60
            if gnews_blocked(cache, ts):
                scan["errs"] = [f"구글 뉴스 요청 제한으로 {datetime.fromtimestamp(cache['gnews']['until'], KST):%H:%M}까지 쉬는 중"]
            else:
                pool = disc.setdefault("pool", {})
                always = [q for q in d.get("always") or [] if q.strip()]
                qs = [q for q in d.get("queries") or [] if q.strip() and q not in always]
                k = min(len(qs), max(0, int(d.get("per_tick", 1))))
                qi = int(disc.get("qi", 0)) % max(1, len(qs))
                got, errs = 0, []
                for q in always + [qs[(qi + j) % len(qs)] for j in range(k)]:
                    try:
                        items = fetch_news(q, limit=100, when=d.get("when", "1d"))
                        gnews_note(cache, ts, None)
                    except Exception as e:  # noqa: BLE001
                        errs.append(f"{q}: {_trim(str(e), 60)}")
                        if gnews_note(cache, ts, e):
                            break
                        continue
                    for it in items:
                        if it["id"] not in pool and not news_noise(it["title"]):
                            it["level"] = news_level(it["title"], m)
                            it["first_seen"] = int(ts)
                            pool[it["id"]] = it
                            got += 1
                    time.sleep(0.3)
                disc["qi"] = (qi + k) % max(1, len(qs))
                keep = [x for x in pool.values() if ts - (x.get("time") or x.get("first_seen") or ts) <= 36 * 3600]
                keep.sort(key=lambda x: x.get("time") or x.get("first_seen") or 0, reverse=True)
                disc["pool"] = {x["id"]: x for x in keep[:900]}
                scan.update(at=int(ts), new=got, errs=errs)
        cn_due = due and self.china_on() and ts >= self.next["cn"]
        if cn_due:
            self.china_tick(ts, cache, disc, m, busy)
        if dart_due:
            self.dart_all_tick(ts, disc, t)
        if news_due or dart_due or cn_due or "cands" not in disc:
            idx = self.name_index(ts)
            keep = list((disc.get("pool") or {}).values())
            have = {x["id"] for x in keep}
            keep += [x for x in (disc.get("cnpool") or {}).values() if x["id"] not in have]
            idf = news_idf(x["title"] for x in keep)
            stories = [{"head": story_item(g), "items": g} for g in cluster_news(keep, idf, window=36 * 3600)]
            dstories = []
            for x in (disc.get("dpool") or {}).values():
                if x["level"] == "info" or ts - x["time"] > 36 * 3600:
                    continue
                head = {"title": f"{x['name']} · {x['title']}", "url": x["url"], "source": "DART 공시", "time": x["time"],
                        "last": x["time"], "nsrc": 1, "level": x["level"]}
                dstories.append({"head": head, "items": [head], "dart": True,
                                 "codes": [(x["code"], x["name"], "kr", x["level"], x["strong"])]})
            scores = score_stories(stories + dstories, idx, m, ts, exclude=())
            scores = {c: s for c, s in scores.items() if not skip(c)}
            nmin = float(self.scfg.get("news_min", 2.5))
            pos = sorted([s for s in scores.values() if s["score"] >= nmin], key=lambda s: -s["score"])
            neg = sorted([s for s in scores.values() if s["score"] <= -nmin], key=lambda s: s["score"])
            mc = int(d.get("max_candidates", 14))
            cands = pos[:max(1, mc * 2 // 3)] + neg[:max(1, mc // 3)]
            disc["cands"] = [{"code": s["code"], "mkt": s["mkt"], "score": s["score"],
                              "name": self.disc_name(s["code"], s["mkt"], s["name"]), "stories": s["stories"][:4]}
                             for s in cands]
            top = []
            for st in sorted(stories, key=lambda s: (-s["head"].get("nsrc", 1), -(s["head"].get("last") or 0))):
                h = st["head"]
                if ts - (h.get("last") or h.get("time") or 0) > 12 * 3600 or h.get("nsrc", 1) < 2:
                    continue
                found = []
                for it in st["items"][:6]:
                    for _, _, nm, code, mkt in idx.find(it["title"]):
                        nm = self.disc_name(code, mkt, nm)
                        if nm not in found:
                            found.append(nm)
                top.append({"title": h["title"], "url": h.get("url", ""), "source": h.get("source", ""),
                            "time": h.get("time"), "n": h.get("nsrc", 1), "level": h.get("level", "info"),
                            "names": found[:4], "held": [nm for nm in found if any(
                                t.get("name") == nm and t.get("held") for t in targets)]})
                if len(top) >= 10:
                    break
            disc["stories"] = top
            held_names = {t.get("name") for t in targets if t.get("held")}
            disc["china"] = china_rank(stories, idx, ts, show=int(self.ccfg.get("show", 8)), name_of=self.disc_name,
                                       held_names=held_names, leads=list((disc.get("leads") or {}).values())) if self.china_on() else []
            arts = list({x["id"]: x for x in keep}.values()) + list((disc.get("leads") or {}).values())
            disc["world"] = world_rank(arts, ts, disc.setdefault("wmem", {}))
            self.world_ctx(ctx, cache, targets, self.oil_now(ts))
            scan.update(articles=len(keep), stories=len(stories), found=len(scores),
                        kr_names=len(((self.kr_names or {}).get("names") or {})),
                        dart=len(dstories), dart_at=disc.get("dart_at"))
            self.fetch_cands(cache, disc["cands"], ts, targets)
        # 분류 (매 회차 새 시세로)
        dnews = dict(ctx.get("news", {}))
        for c in disc.get("cands", []):
            dnews[c["code"]] = [{"level": s["level"], "time": s.get("time")} for s in c.get("stories", [])]
        ctx2 = dict(ctx, news=dnews)
        picks = []
        for c in disc.get("cands", []):
            if skip(c["code"]):
                continue
            kind = "kr_stock" if c["mkt"] == "kr" else "us_stock"
            ctx2["lev"] = {c["code"]: story_events(c.get("stories"), fin_lookup(self.fin, kind, c["code"]) if kind == "kr_stock" else None, ts)}
            e = market_entry({"kind": kind, "code": c["code"], "name": c["name"], "held": False,
                              "type": {"kr": "stock", "cn": "cn"}.get(c["mkt"], "us")}, cache, ts, ctx2)
            if e.get("missing"):
                continue
            res = classify_pick(e, c, self.scfg)
            if not res:
                continue
            cs = c.get("stories") or [{}]
            top = next((x for x in cs if x.get("gr") in ("A", "B") and x.get("level") != "info"), cs[0])    # 확인된 소식을 대표로
            ind = e.get("ind") or {}
            picks.append(dict(res, code=c["code"], name=c["name"], mkt=c["mkt"], kind=kind, currency=e.get("currency"),
                              price=e.get("price"), pct=e.get("pct"), st=e.get("st"), news_score=c["score"], rsi=ind.get("rsi"),
                              outlook=(e.get("outlook") or {}).get("label"), title=top.get("title", ""),
                              url=top.get("url", ""), source=top.get("source", ""), n=top.get("n", 1),
                              stories=[{k: s.get(k) for k in ("title", "url", "source", "n", "level", "dart", "gr")} for s in c["stories"][:4]],
                              spark=(e.get("dv") or [])[-40:], _e=e))
        china = {"stories": disc.get("china", []), "scan": dict(disc.get("cn_scan", {}))} if self.china_on() else None
        return {"picks": picks, "stories": disc.get("stories", []), "scan": dict(disc.get("scan", {})), "china": china,
                "world": {"at": int(ts), "items": disc.get("world", []), "fx": ctx.get("wfx") or {}, "oil": self.mcache.get("oil") or None}}

    def leads_tick(self, ts, disc):
        """기사 첫머리 모으기 (중국 뉴스와 같은 주기): 네이버 증권 주요뉴스·해외증시 2쪽씩, 삼성전자·SK하이닉스 뉴스,
        지난번 중국 소식에 나온 종목 뉴스(3개까지). 36시간치, 최대 500건"""
        pool = disc.setdefault("leads", {})
        urls = [NV_NEWS_MAIN.format(p=p) for p in (1, 2)] + [NV_NEWS_WORLD.format(p=p) for p in (1, 2)]
        urls += [NV_NEWS_STOCK.format(code=c) for c in LEAD_STOCKS]
        extra = []
        for st in disc.get("china") or []:
            for code, mkt in st.get("codes") or []:
                u = NV_NEWS_STOCK.format(code=code) if mkt == "kr" else NV_NEWS_WSTOCK.format(code=urllib.parse.quote(code, safe=""))
                if u not in urls and u not in extra:
                    extra.append(u)
        got, fails = 0, 0
        for u in urls + extra[:3]:
            try:
                items = parse_naver_news(json.loads(naver_get(u, referer="https://m.stock.naver.com/")))
            except Exception:  # noqa: BLE001 - 한두 곳 실패는 괜찮아요
                fails += 1
                continue
            for it in items:
                k = hashlib.sha1(it["title"].encode()).hexdigest()[:12]
                if k not in pool:
                    it["seen"] = int(ts)
                    pool[k] = it
                    got += 1
            time.sleep(0.2)
        keep = [x for x in pool.values() if ts - (x.get("time") or x.get("seen") or ts) <= 36 * 3600]
        keep.sort(key=lambda x: x.get("time") or x.get("seen") or 0, reverse=True)
        disc["leads"] = {hashlib.sha1(x["title"].encode()).hexdigest()[:12]: x for x in keep[:500]}
        disc.setdefault("cn_scan", {}).update(leads=len(disc["leads"]), leads_new=got, leads_fail=fails)

    def china_tick(self, ts, cache, disc, m, busy):
        """중국 관련 검색어를 돌아가며 받아 cnpool 에 모아요 (36시간치, 최대 600건)"""
        c = self.ccfg
        self.next["cn"] = ts + float(c["every_minutes"] if busy else c["night_minutes"]) * 60
        try:
            self.leads_tick(ts, disc)
        except Exception as e:  # noqa: BLE001 - 첫머리 없이도 제목으로 읽어요
            log(f"기사 첫머리 못 받음 (제목만 읽어요): {_trim(str(e), 100)}")
        cs = disc.setdefault("cn_scan", {})
        if gnews_blocked(cache, ts):
            cs["errs"] = [f"구글 뉴스 요청 제한으로 {datetime.fromtimestamp(cache['gnews']['until'], KST):%H:%M}까지 쉬는 중"]
            return
        cpool = disc.setdefault("cnpool", {})
        qs = [q for q in c.get("queries") or [] if q.strip()]
        if not qs:
            return
        k = min(len(qs), max(1, int(c.get("per_tick", 1))))
        qi = int(disc.get("cqi", 0)) % len(qs)
        got, errs = 0, []
        for q in [qs[(qi + j) % len(qs)] for j in range(k)]:
            try:
                items = fetch_news(q, limit=100, when=c.get("when", "1d"))
                gnews_note(cache, ts, None)
            except Exception as e:  # noqa: BLE001
                errs.append(f"{q}: {_trim(str(e), 60)}")
                if gnews_note(cache, ts, e):
                    break
                continue
            for it in items:
                if it["id"] not in cpool and not news_noise(it["title"]) and is_china_news(it["title"]):
                    it["level"] = news_level(it["title"], m)
                    it["first_seen"] = int(ts)
                    cpool[it["id"]] = it
                    got += 1
            time.sleep(0.3)
        disc["cqi"] = (qi + k) % len(qs)
        keep = [x for x in cpool.values() if ts - (x.get("time") or x.get("first_seen") or ts) <= 36 * 3600]
        keep.sort(key=lambda x: x.get("time") or x.get("first_seen") or 0, reverse=True)
        disc["cnpool"] = {x["id"]: x for x in keep[:600]}
        cs.update(at=int(ts), new=got, errs=errs, articles=len(disc["cnpool"]), queries=len(qs))

    def dart_all_on(self):
        return bool(self.dcfg.get("enabled", True) and self.dcfg.get("dart_all", True) and self.dart_key
                    and self.cfg.get("dart", {}).get("enabled", True))

    def dart_all_tick(self, ts, disc, t):
        """시장 전체 공시 (평일 낮 1분마다, 그 밖에는 10분마다). 국내 상장사(유가·코스닥)의 호재·악재 공시만 모아요."""
        d, s = self.dcfg, self.sched
        a, b = s["fast_hours"]
        fast = (t.weekday() < 5 or not s.get("fast_weekdays_only", True)) and a <= t.hour < b
        self.next["dall"] = ts + float(d["dart_seconds"] if fast else d["dart_slow_seconds"])
        dpool = disc.setdefault("dpool", {})
        seen = disc.setdefault("dseen", {})
        day = t.strftime("%Y%m%d")
        if disc.get("dday") != day:
            seen.clear()
            disc["dday"] = day
        try:
            rows = fetch_dart_all(self.dart_key, day, seen)
        except RateLimited as e:
            log(f"시장 전체 공시: {e} → 1시간 쉬어요")
            self.next["dall"] = ts + 3600
            disc.setdefault("scan", {})["dart_err"] = str(e)
            return
        except Exception as e:  # noqa: BLE001
            log(f"시장 전체 공시 못 받음 (다음에 다시): {_trim(str(e), 120)}")
            disc.setdefault("scan", {})["dart_err"] = _trim(str(e), 120)
            return
        dcfg = self.cfg.get("dart", {})
        for r in rows:
            seen[r["rcept_no"]] = int(ts)
            name = " ".join((r.get("report_nm") or "").split())
            code = (r.get("stock_code") or "").strip()
            if r.get("corp_cls") not in ("Y", "K") or len(code) != 6 or "철" in (r.get("rm") or ""):
                continue
            if name.startswith("[기재정정]") or name.startswith("[첨부정정]") or name.startswith("[첨부추가]"):
                continue
            lv, strong = dart_all_level(name, dcfg)
            if lv == "info":
                continue
            dpool[r["rcept_no"]] = {"code": code, "name": r.get("corp_name") or code, "title": name, "level": lv,
                                    "strong": strong, "time": int(ts), "url": DART_VIEW_URL + r["rcept_no"]}
        for k in [k for k, v in dpool.items() if ts - v["time"] > 36 * 3600]:
            del dpool[k]
        disc["dart_at"] = int(ts)
        disc.setdefault("scan", {}).pop("dart_err", None)

    def fetch_cands(self, cache, cands, ts, targets):
        """발굴 후보의 시세(5분마다)와 일봉(6시간마다). 사흘 넘게 후보가 아니면 캐시에서 지워요."""
        for kind, mk in (("kr_stock", "kr"), ("us_stock", "us"), ("us_stock", "cn")):
            codes = [c["code"] for c in cands if c["mkt"] == mk]
            if codes:
                poll_quotes(cache, kind, codes, ts)
        used = cache.setdefault("disc_used", {})
        imin = float(self.mcfg.get("intraday_minutes", 15)) * 60
        for c in cands:
            kind = "kr_stock" if c["mkt"] == "kr" else "us_stock"
            key = kind + ":" + c["code"]
            used[key] = ts
            q = cache["q"].get(key) or {}
            if kind == "us_stock" and q.get("status") == "OPEN":
                pts = cache["i"].setdefault(key, [])
                if pts and q["time"] - pts[-1][0] > 4 * 3600:
                    pts.clear()
                if not pts or q["time"] > pts[-1][0]:
                    pts.append([q["time"], q["price"]])
                del pts[:-800]
            elif kind == "kr_stock":
                last = cache["ifetch"].get(key, 0)
                ses = session_window(kind, ts, c["code"])
                bars = self.charts.setdefault(key, {})
                need = (q.get("status") == "OPEN" and ts - last >= imin) or (ses and last < ses[1] + 60 <= ts) or not last or "m" not in bars
                if need and ts - cache["hfail"].get("i:" + key, 0) >= 1800:
                    try:
                        pts = fetch_minutes({"kind": kind, "code": c["code"], "bars": bars})
                        if pts:
                            cache["i"][key] = [list(p) for p in pts]
                        cache["ifetch"][key] = ts
                    except Exception:  # noqa: BLE001 - 다음에 다시
                        cache["hfail"]["i:" + key] = ts
                    time.sleep(0.2)
            h = cache["h"].get(key)
            bars = self.charts.setdefault(key, {})
            if (h and "v" in h and ts - h.get("at", 0) < 6 * 3600 and (bars is None or "d" in bars)) or ts - cache["hfail"].get(key, 0) < 1800 or key not in cache["q"]:
                continue
            tgt = {"kind": kind, "code": c["code"], "bars": bars}
            if kind == "us_stock":
                rc = cache.get("usmap", {}).get(c["code"]) or c["code"]
                tgt["rcode"] = rc
                tgt["exch"] = "" if is_cn(c["code"]) else cache.get("usx", {}).get(c["code"]) or ("NASDAQ" if rc.endswith(".O") else "NYSE")
            try:
                cache["h"][key] = dict(fetch_daily(tgt), at=ts)
            except Exception as e:  # noqa: BLE001
                cache["hfail"][key] = ts
                log(f"일봉 못 받음 (발굴 {c['name']}): {e}")
            time.sleep(0.2)
        mine = {t["kind"] + ":" + t["code"] for t in targets}
        for key in [k for k, v in used.items() if ts - v > 3 * 86400]:
            del used[key]
            if key not in mine:
                for part in ("q", "h", "i", "ifetch"):
                    cache.get(part, {}).pop(key, None)

    def build_charts(self, ts, targets, payload):
        """화면에 나오는 종목·지수의 봉 자료를 한 파일로 (10분에 한 번까지만 다시 만들어요)"""
        ses = session_window("kr_index", ts)
        if self.chart_text and ts - self.chart_at < CHART_SECONDS and not (ses and self.chart_at < ses[1] + 60 <= ts):   # 장이 끝나면 바로
            return
        keys = [t["kind"] + ":" + t["code"] for t in targets if t["kind"] != "marketindex"]
        keys += [e["kind"] + ":" + e["code"] for e in ((payload.get("now") or {}).get("entries") or []) if e.get("kind") in ("kr_stock", "us_stock") and e.get("code")]
        keys = list(dict.fromkeys(keys))[:60]
        body = {k: self.charts[k] for k in keys if self.charts.get(k)}
        for k in body:                               # 중계 서버를 못 쓰는 인터넷에서도 수급이 보이게 봉 자료에 같이 넣어요
            fl = self.flow_rows(k.split(":")[1]) if k.startswith("kr_stock:") else None
            if fl:
                body[k] = dict(body[k], fl=fl)
        for k in [k for k in self.charts if k not in body and len(self.charts) > 200]:
            del self.charts[k]
        if not body:
            return
        at = datetime.fromtimestamp(ts, KST).strftime("%m.%d %H:%M")
        text = json.dumps({"v": 1, "at": at, "c": body}, ensure_ascii=False, separators=(",", ":"))
        if self.chart_text is None or json.dumps(body, separators=(",", ":")) != self.chart_body:
            self.chart_text, self.chart_new = text, True
            self.chart_body = json.dumps(body, separators=(",", ":"))
        self.chart_at = ts

    # --- 수급: 외국인·기관·개인이 하루에 산 양 - 판 양. 한 번에 네 종목씩, 처음엔 1년치까지 거슬러 모아요
    def flow_tick(self, ts):
        if not self.mcfg.get("enabled", True) or not self.mcfg.get("flows", True) or self.args.dry_run or ts < self.flow_bad:
            return
        t = datetime.fromtimestamp(ts, KST)
        C, IX, new_any = self.flow.setdefault("c", {}), self.flow.setdefault("ix", {}), False
        try:
            ses = session_window("kr_index", ts)
            if ses and ses[0] + 600 <= ts <= ses[1] + 3600:           # 장중 30분마다 시장 전체 수급 (10시 신호를 나중에 시험하려고)
                slot = f"{t.hour:02d}:{t.minute // 30 * 30:02d}"
                for k in ("KOSPI", "KOSDAQ"):
                    day, seen = (IX.get(k) or {}).get(t.strftime("%Y%m%d")) or {}, f"ix:{k}:{t:%m%d}{slot}"
                    if slot not in day and seen not in self.flow_skip:
                        self.flow_skip[seen] = 1
                        x = (json.loads(naver_get(f"https://m.stock.naver.com/api/index/{k}/integration", referer="https://m.stock.naver.com/")) or {}).get("dealTrendInfo") or {}
                        v = [_n(x.get(a)) for a in ("personalValue", "foreignValue", "institutionalValue")]
                        if v[1] is not None and re.sub(r"\D", "", str(x.get("bizdate") or "")) == t.strftime("%Y%m%d"):
                            IX.setdefault(k, {}).setdefault(t.strftime("%Y%m%d"), {})[slot] = v
                            new_any = True
            codes = [k.split(":")[1] for k in self.mcache.get("q", {}) if k.startswith("kr_stock:")]
            etf = {str(x.get("code")) for x in self.cfg.get("companies") or [] if x.get("type") == "etf"}
            final = t.strftime("%Y%m%d") if t.hour >= 18 and t.weekday() < 5 else ""        # 그날 값은 저녁에 확정돼요
            n = bad = 0
            for c in codes:
                if n >= 4:
                    break
                have = C.get(c) or {}
                deep = len(have) and len(have) < 240 and not (self.flow.get("end") or {}).get(c)
                due = ts - self.flow_try.get(c, 0) >= 4 * 3600 or (final and final not in have and ts - self.flow_try.get(c, 0) >= 1800)
                if c in etf or not (due or deep) or ts < self.flow_skip.get(c, 0):
                    continue
                n += 1
                url = f"https://m.stock.naver.com/api/stock/{c}/trend?pageSize=60" + (f"&bizdate={min(have)}" if deep and not due else "")
                try:
                    got = parse_flow(json.loads(naver_get(url, referer="https://m.stock.naver.com/")))
                except Exception:  # noqa: BLE001 - 한 종목이 안 되면 그 종목만 여섯 시간 쉬어요
                    self.flow_skip[c], bad = ts + 6 * 3600, bad + 1
                    if bad >= 3:
                        raise
                    continue
                if due:
                    self.flow_try[c] = ts
                new = {d: v for d, v in got.items() if have.get(d) != v}
                if deep and not due and not [d for d in got if d < min(have)]:
                    self.flow.setdefault("end", {})[c] = 1              # 더 옛날 자료가 없어요
                if new:
                    C[c] = dict(sorted({**have, **new}.items())[-400:])
                    new_any = True
                time.sleep(0.25)
            for c in sorted(C, key=lambda k: max(C[k]))[:max(0, len(C) - 250)]:      # 250종목까지만 (오래 안 본 종목부터 지워요)
                del C[c]
            if new_any:
                self.flow_dirty = True
                save_text(FLOW_PATH, json.dumps(self.flow, ensure_ascii=False, separators=(",", ":")))
        except Exception as e:  # noqa: BLE001 - 수급을 못 받아도 나머지는 그대로
            self.flow_bad = ts + 1800
            log(f"수급 자료 못 받음 (30분 뒤 다시): {_trim(str(e), 160)}")

    def flow_rows(self, code):
        """화면에 보낼 최근 20거래일: [[날짜, 개인, 외국인, 기관, 종가], …] 최근 것부터"""
        x = (self.flow.get("c") or {}).get(code) or {}
        return [[int(d)] + x[d][:4] for d in sorted(x, reverse=True)[:20]]

    # --- 재무제표: 한 번에 한 묶음씩만 받아 시세·공시 확인을 막지 않아요
    def fin_on(self):
        return bool(self.mcfg.get("enabled", True) and self.mcfg.get("financials", True) and not self.args.dry_run)

    def fin_tick(self, ts):
        if not self.fin_on() or ts < self.next["fin"]:
            return
        more = False
        for part, fn in (("kr", self.fin_kr_step), ("us", self.fin_us_step)):
            if ts < self.fin_fail[part]:
                continue
            try:
                got = fn(ts)
            except Exception as e:  # noqa: BLE001 - 재무를 못 받아도 나머지는 그대로
                self.fin_fail[part] = ts + 6 * 3600
                self.fin_us = None if part == "us" else self.fin_us
                self.fin.setdefault("meta", {})[part + "_err"] = _trim(str(e), 160)
                log(f"재무 자료 못 받음 ({'국내 DART' if part == 'kr' else '미국 SEC'}, 6시간 뒤 다시): {_trim(str(e), 160)}")
                continue
            if got:
                more = True
                break
        self.next["fin"] = time.time() + (15 if more else 3 * 3600)

    def fin_save(self):
        self.fin_dirty = True
        save_text(FIN_PATH, json.dumps(self.fin, ensure_ascii=False, separators=(",", ":")))

    def fin_kr_step(self, ts):
        """국내 상장사 60곳의 주요 계정 (연결 우선). 보는 종목·발굴 후보부터. 할 일이 남아 있으면 True"""
        corps = (self.kr_names or {}).get("corps") or {}
        if not self.dart_key or not corps:
            return False
        year, q = fin_reports(datetime.fromtimestamp(ts, KST).date())
        raw = self.fin.setdefault("raw", {})
        first = [k.split(":")[1] for k in self.mcache.get("q", {}) if k.startswith("kr_stock:")]
        order = [c for c in dict.fromkeys(first + sorted(corps)) if corps.get(c) and c.endswith("0")]
        reports = [("a", year, "11011")] + ([("q", q[0], q[1])] if q else [])
        for slot, y, code in reports:
            tag = f"{y}:{code}"
            tried = self.fin_tried.setdefault(tag, {})
            need = [c for c in order if ((raw.get(c) or {}).get(slot) or [None])[0] != tag and ts - tried.get(c, 0) > 3 * 86400][:60]
            if not need:
                continue
            obj = json.loads(http_get(DART_FIN_URL, {"crtfc_key": self.dart_key, "corp_code": ",".join(corps[c] for c in need),
                                                     "bsns_year": y, "reprt_code": code}, timeout=60))
            if obj.get("status") not in ("000", "013"):
                raise RuntimeError(f"DART {obj.get('status')} {obj.get('message')}")
            got = parse_dart_fin(obj.get("list"), {corps[c]: c for c in need})
            won = [x for x in obj.get("list") or [] if (x.get("currency") or "KRW") == "KRW"]
            if len(won) > 50 and not got:
                raise RuntimeError("DART 재무 응답 모양이 예상과 달라요: " + ", ".join(sorted((won[0] or {}).keys()))[:100])
            for c in need:
                tried[c] = ts
                if got.get(c):
                    raw.setdefault(c, {})[slot] = [tag, got[c]]
                r = raw.get(c)
                if r:
                    a, qq = r.get("a"), r.get("q")
                    if qq and (not q or int(qq[0][:4]) <= (int(a[0][:4]) if a else 0)):
                        qq = None                # 사업보고서보다 오래된 분기 자료는 쓰지 않아요
                    row = fin_row(a and a[1], int(a[0][:4]) if a else year, qq and qq[1],
                                  int(qq[0][:4]) * 10 + {"11013": 1, "11012": 2, "11014": 3}[qq[0][5:]] if qq else 0)
                    if row:
                        self.fin.setdefault("kr", {})[c] = row
            m = self.fin.setdefault("meta", {})
            m.pop("kr_err", None)
            m.update(kr_at=int(ts), kr_n=len(self.fin.get("kr") or {}))
            self.fin_save()
            return True
        return False

    def fin_us_step(self, ts):
        """미국 상장사: SEC 가 항목별로 모아 둔 표를 한 장씩 받아 합쳐요 (일주일에 한 번)"""
        m = self.fin.setdefault("meta", {})
        if self.fin_us is None:
            if ts - m.get("us_at", 0) < 7 * 86400 and m.get("us_v") == SEC_VER:
                return False
            # SEC 는 '이름 이메일' 모양으로 누가 받는지 밝히라고 해요. .env 에 SEC_CONTACT=이메일 을 적으면 그걸로 알려요
            owner = self.gh.repo.split("/")[0] if self.gh else "personal"
            who = os.environ.get("SEC_CONTACT", "").strip() or f"{owner}@users.noreply.github.com"
            obj = sec_get(SEC_TICKERS, who)
            f = [str(x) for x in obj.get("fields") or []]
            ic, it, ix = f.index("cik"), f.index("ticker"), f.index("exchange")
            tick = {str(r[it]).upper(): int(r[ic]) for r in obj.get("data") or [] if r[ix] in ("Nasdaq", "NYSE", "CBOE") and r[it]}
            if len(tick) < 1000:
                raise RuntimeError(f"미국 상장사 목록이 {len(tick)}개뿐이에요")
            jobs, year, qy, qn, inst = sec_plan(datetime.fromtimestamp(ts, KST).date())
            self.fin_us = {"jobs": jobs, "got": {}, "tick": tick, "ciks": set(tick.values()), "key": (year, qy, qn, inst), "who": who}
            m.pop("us_err", None)                # 연결됐으니 예전 오류 표시는 지워요
            return True
        w = self.fin_us
        if w["jobs"]:
            tag, per = w["jobs"][0]
            try:
                obj = sec_get(SEC_FRAME.format(tag=tag, per=per), w["who"])
            except urllib.error.HTTPError as e:
                if e.code != 404:
                    raise
                obj = {}                         # 그 기간의 표가 아직 없음
            w["jobs"].pop(0)
            w["got"][(tag, per)] = {d["cik"]: d["val"] for d in obj.get("data") or [] if d.get("cik") in w["ciks"] and d.get("val") is not None}
            return True
        rows = sec_rows(w["tick"], w["got"], *w["key"])
        self.fin_us = None
        if len(rows) < 500:
            raise RuntimeError(f"미국 재무가 {len(rows)}개뿐이에요")
        self.fin["us"] = rows
        m.pop("us_err", None)
        m.update(us_at=int(ts), us_n=len(rows), us_v=SEC_VER)
        log(f"미국 재무 요약 갱신: {len(rows)}개")
        self.fin_save()
        return True

    def fin_public(self):
        f = self.fin
        return json.dumps({"at": int(time.time()), "meta": f.get("meta") or {}, "kr": f.get("kr") or {}, "us": f.get("us") or {}},
                          ensure_ascii=False, separators=(",", ":"))

    # --- 보유 종목 정리 검토
    def reviews(self, stk_entries, cache, ctx):
        sc = self.scfg
        comps = {c["stock_code"]: c for c in self.cfg.get("dart", {}).get("companies", [])}
        out = []
        for e in stk_entries:
            c = comps.get(e.get("code"))
            if not c or not is_held(c) or e.get("missing"):
                continue
            if c.get("type") == "etf" and not sc.get("include_etf"):
                continue
            key = e["kind"] + ":" + e["code"]
            h = cache.get("h", {}).get(key)
            if not h:
                continue
            _, closes = merged_closes(h, dict(cache.get("q", {}).get(key) or {}, kind=e["kind"], code=e["code"]))
            r = review_holding(e, c, closes, sc, ctx.get("news", {}), ctx.get("dart", {}))
            if r:
                out.append(r)
        out.sort(key=lambda r: -r["weight"])
        return out

    def world_ctx(self, ctx, cache, targets, oil):
        """지금 세계 이슈와 유가가 종목마다 어떤 영향을 주는지 정리해서 ctx 에 넣어요"""
        try:
            kq = dict(cache.get("q", {}).get("kr_index:KOSPI") or {}, kind="kr_index", code="KOSPI")
            kdays = merged_closes(cache.get("h", {}).get("kr_index:KOSPI") or {}, kq)[0]
            items = (cache.get("disc") or {}).get("world") or []
            ctx["wfx"] = world_fx(items, kdays, oil) if kdays else {}
            world_sens(items, ctx["wfx"], [(t["code"], t["name"]) for t in targets if t["kind"] == "kr_stock" and t.get("held")])
        except Exception as e:  # noqa: BLE001 - 이 정리가 안 돼도 나머지 점수는 그대로
            ctx["wfx"] = {}
            log(f"세계 이슈 영향 정리 오류: {e!r}")

    def oil_now(self, ts):
        """유가 하루 등락 (15분마다). 못 받으면 나흘까지는 지난 값을 써요"""
        c = self.mcache.setdefault("oil", {})
        if ts - c.get("try", 0) >= 900:
            c["try"] = int(ts)
            try:
                c.update(fetch_oil() or {})
            except Exception as e:  # noqa: BLE001 - 유가 없이도 나머지는 그대로
                log(f"유가 등락 못 받음: {_trim(str(e), 100)}")
        return c if c.get("pct") is not None and ts - c.get("t", 0) < 4 * 86400 else None

    def us_fut(self, ts):
        """미국 지수선물 (미국 장이 닫혀 있는 동안만). 못 받으면 45분까지는 지난 값을 써요"""
        c = self.mcache.setdefault("fut", {})
        if not us_fut_on(ts):
            return None
        try:
            got = fetch_us_fut(ts)
            if got:
                c.clear()
                c.update(got)
        except Exception as e:  # noqa: BLE001 - 선물 없이도 점검은 나가야 해요
            log(f"미국 지수선물 못 받음: {_trim(str(e), 100)}")
        return dict(c) if c and ts - c.get("t", 0) < 45 * 60 else None

    def now_payload(self, ts, found, sells):
        """대시보드 '지금 볼 것'"""
        sc, d = self.scfg, self.dcfg
        picks = found.get("picks", [])
        show = int(d.get("show", 5))
        buy = sorted([p for p in picks if p["verdict"] == "buy"], key=lambda p: -p["score"])
        watch = sorted([p for p in picks if p["verdict"] == "watch"], key=lambda p: -p["news_score"])
        risk = sorted([p for p in picks if p["verdict"] == "risk"], key=lambda p: p["score"])
        nxt = {}
        if self.brief30_on():
            nxt["b30"] = next_brief30(ts, float(sc["brief_every_minutes"]), sc.get("brief_open_only", True), self.brief30_mkts())
            nxt["every"] = float(sc["brief_every_minutes"])
        elif sc.get("enabled", True):
            for mkt in ("kr", "us"):
                if sc.get(mkt, True):
                    nxt[mkt] = next_brief_at(mkt, ts, float(sc[f"{mkt}_after_open_minutes"]))
        shown = buy[:show * 2] + watch[:show] + risk[:show]
        ents = [p.get("_e") for p in shown if p.get("_e")]
        for p in picks:
            p.pop("_e", None)
        return {"at": int(ts), "sell": sells, "buy": buy[:show * 2], "watch": watch[:show], "risk": risk[:show], "entries": ents,
                "tot": {"buy": len(buy), "watch": len(watch), "risk": len(risk)},
                "stories": found.get("stories", [])[:8], "scan": found.get("scan", {}), "next": nxt, "china": found.get("china"),
                "world": found.get("world"), "fut": self.us_fut(ts),
                "last": {k: v for k, v in self.state.get("brief", {}).items()},
                "b30": {k: self.state.get("b30", {}).get(k) for k in ("at", "tone")},
                "rules": {k: sc[k] for k in ("take_profit_pct", "trail_pct", "stop_loss_pct",
                                             "kr_after_open_minutes", "us_after_open_minutes")}}

    def sell_repeat_ok(self, r, ts):
        """같은 종목의 같은 정리 검토는 사흘에 한 번만. 수익이 10%p 더 오르거나 고점 대비 5%p 더 빠지면 다시."""
        log_ = self.state.setdefault("sell_sent", {})
        for k in [k for k, v in log_.items() if ts - v.get("at", 0) > 14 * 86400]:
            del log_[k]
        prev = log_.get(r["code"])
        again = (not prev or prev.get("word") != r["word"] or ts - prev.get("at", 0) >= 3 * 86400
                 or (r.get("gain") is not None and prev.get("gain") is not None and r["gain"] - prev["gain"] >= 10)
                 or (r.get("dd", 0) - prev.get("dd", 0) <= -5))
        if again:
            log_[r["code"]] = {"at": int(ts), "word": r["word"], "gain": r.get("gain"), "dd": r.get("dd", 0)}
        return again

    # --- 강한 신호는 장중에 바로
    def instant_check(self, ts, now_obj, alerts):
        """장중(장 시작 10분 뒤부터)에 강한 신호가 새로 생기면 점검 시각을 기다리지 않고 바로 알려요.
        - 보유 종목 정리 검토 (같은 종목·같은 검토는 사흘에 한 번)
        - 발굴 종목 중 강한 진입 검토·위험 (같은 종목은 하루 한 번, 하루 최대 instant_daily_max 건)"""
        sc = self.scfg
        if not (sc.get("enabled", True) and sc.get("instant", True)):
            return
        after = float(sc.get("instant_after_open_minutes", 10)) * 60

        def live(kind, st, code):
            ses = session_window(kind, ts, code)
            return st == "OPEN" and ses and ses[0] + after <= ts <= ses[1]
        out = []
        for r in now_obj["sell"]:
            mkt = mkt_of(r.get("kind"), r.get("code"))
            if sc.get(mkt, True) and live(r.get("kind"), r.get("st"), r.get("code")) and self.sell_repeat_ok(r, ts):
                out.append(embed_sell(r, instant=True))
        log_ = self.state.setdefault("instant", {})
        for k in [k for k, v in log_.items() if ts - v > 2 * 86400]:
            del log_[k]
        today = [v for v in log_.values() if ts - v < 86400]
        room = int(sc.get("instant_daily_max", 6)) - len(today)
        for p in now_obj["buy"] + now_obj["risk"]:
            if room <= 0:
                break
            if not p.get("strong") or not sc.get(p.get("mkt"), True) or not live(p.get("kind"), p.get("st"), p.get("code")):
                continue
            key = f"{p['code']}:{p['verdict']}"
            if ts - log_.get(key, 0) < 86400:
                continue
            log_[key] = int(ts)
            room -= 1
            out.append(embed_pick(p, instant=True))
        if out:
            alerts.extend(out)
            log(f"바로 알림 {len(out)}건: " + ", ".join(e["title"][:30] for e in out))

    def avg_check(self, ts, stocks, dart_items, news, alerts):
        """평단가를 적은 보유 종목이 물렸을 때, 시험을 통과한 조건이 모이면 장중에 한 번 (같은 종목은 2주에 한 번)"""
        sc = self.scfg
        if not (sc.get("enabled", True) and sc.get("instant", True) and sc.get("avg_down", True)):
            return
        log_ = self.state.setdefault("avg_sent", {})
        for k in [k for k, v in log_.items() if ts - v > 14 * 86400]:
            del log_[k]
        after = float(sc.get("instant_after_open_minutes", 10)) * 60
        for e in stocks:
            if not e.get("buy") or e.get("missing") or e.get("code") in log_ or not sc.get(mkt_of(e.get("kind"), e.get("code")), True):
                continue
            ses = session_window(e.get("kind"), ts, e.get("code"))
            if e.get("st") != "OPEN" or not ses or not ses[0] + after <= ts <= ses[1]:
                continue
            a = avg_down(e, float(e["buy"]), dart_items, news.get(e.get("code"), []), float(sc.get("stop_loss_pct", -10)))
            if a and a["v"] == "go":
                log_[e["code"]] = int(ts)
                alerts.append(embed_avg(e, float(e["buy"]), a))
                log(f"물타기 검토 알림: {e.get('name')} (손실 {a['g']:.1f}%)")

    # --- 시장 점검 (30분마다)
    def brief30_on(self):
        sc = self.scfg
        return bool(sc.get("enabled", True) and float(sc.get("brief_every_minutes") or 0) > 0)

    def brief30_mkts(self):
        return tuple(m for m in ("kr", "us", "cn") if self.scfg.get(m, True))

    def brief30_check(self, ts, now_obj, idx_entries, targets, alerts):
        """:00 · :30 마다 (세 시장 중 한 곳이라도 열려 있을 때) 국내·미국·중국을 함께 본 점검을 보내요.
        새로 생긴 정리 검토·진입 검토·위험 종목은 자세한 카드도 같이 붙여요."""
        if not self.brief30_on():
            return
        sc = self.scfg
        step = int(float(sc["brief_every_minutes"]) * 60)
        slot = int(ts) // step * step
        st = self.state.setdefault("b30", {})
        if st.get("slot") == slot or ts - slot > 10 * 60:
            return
        held = {t.get("name") for t in targets if t.get("held")}
        b = market_brief(idx_entries, now_obj, ts, held, st.get("snap"))
        mk = self.brief30_mkts()
        if sc.get("brief_open_only", True) and not any(m in b["open"] for m in mk):
            # 열린 시장이 없어요. 장 시작 직후 첫 시세가 아직이면 다음 회차(2분 뒤)에 다시 봐요
            if not any((lambda w: w and w[0] <= ts < w[1])(session_window(BRIEF_MKTS[m][0], ts, BRIEF_MKTS[m][1])) for m in mk):
                st["slot"] = slot
            return
        when = datetime.fromtimestamp(ts, KST).strftime("%H:%M")
        prev_at = datetime.fromtimestamp(st["at"], KST).strftime("%H:%M") if st.get("at") and ts - st["at"] < 86400 else None
        # 자주 보낼 때: 바뀐 게 없으면 짧게. 바뀐 게 있거나(새 종목·지수 0.3%p·분위기) 마지막 자세한 점검에서 brief_full_minutes 가 지나면 자세히
        full_every = float(sc.get("brief_full_minutes") or 30) * 60
        tone_moved = b["tone"] != st.get("tone") and ts - st.get("full_at", 0) >= 600   # 경계에서 왔다 갔다 하면 10분에 한 번만
        full = (b["changed"] or tone_moved or not st.get("full_at") or ts - st["full_at"] >= full_every - 60 or step >= full_every)
        if not full:
            st.update(slot=slot, at=int(ts))
            alerts.append(embed_brief_compact(b, when, datetime.fromtimestamp(st["full_at"], KST).strftime("%H:%M")))
            return
        full_prev = datetime.fromtimestamp(st["full_at"], KST).strftime("%H:%M") if st.get("full_at") and ts - st["full_at"] < 86400 else prev_at
        nx = next_brief30(ts, float(sc["brief_every_minutes"]), sc.get("brief_open_only", True), mk)
        out = [embed_market_brief(b, when, now_obj, self.dash, full_prev,
                                  datetime.fromtimestamp(nx, KST).strftime("%H:%M") if nx else None)]
        new = b["new"]
        sent = " ".join(e.get("title", "") for e in alerts)   # 같은 회차에 ⚡ 로 이미 보낸 종목은 카드를 또 붙이지 않아요
        out += [embed_sell(r) for r in now_obj["sell"] if r["code"] in new["sell"] and f"[{r['name']} ·" not in sent][:2]
        out += [embed_pick(p) for p in now_obj["buy"] + now_obj["risk"]
                if p["code"] in new["buy"] + new["risk"] and p.get("mkt") in b["open"] and f"[{p['name']} ·" not in sent][:3]
        st.update(slot=slot, at=int(ts), full_at=int(ts), snap=b["snap"], tone=b["tone"])
        alerts.extend(out)
        log(f"시장 점검 알림 {when}: {b['tone']} · 정리 {len(now_obj['sell'])} · 진입 {len(now_obj['buy'])} · 위험 {len(now_obj['risk'])}"
            f" · 새 카드 {len(out) - 1}")

    # --- 장 시작 1시간 뒤 점검 알림 (30분 점검을 끄면 이걸 써요)
    def brief_check(self, ts, now_obj, idx_entries, alerts):
        sc = self.scfg
        if not sc.get("enabled", True) or self.brief30_on():
            return
        bs = self.state.setdefault("brief", {})
        for mkt in ("kr", "us"):
            if not sc.get(mkt, True):
                continue
            op = brief_open(mkt, ts)
            fire = (op or 0) + float(sc[f"{mkt}_after_open_minutes"]) * 60
            if not op or not (fire <= ts <= fire + 90 * 60) or bs.get(mkt) == op:
                continue
            syms = ("KOSPI", "KOSDAQ") if mkt == "kr" else (".INX", ".IXIC")
            ix = [e for e in idx_entries if e.get("symbol") in syms and not e.get("missing")]
            if not any(e.get("st") == "OPEN" for e in ix):
                continue  # 휴장일
            bs[mkt] = op
            sells = [r for r in now_obj["sell"] if mkt_of(r.get("kind"), r.get("code")) == mkt and self.sell_repeat_ok(r, ts)]
            n = int(sc.get("brief_picks", 3))
            buys = [p for p in now_obj["buy"] if p.get("mkt") == mkt][:n]
            risks = [p for p in now_obj["risk"] if p.get("mkt") == mkt][:n]
            mood = " · ".join(f"{e['name']} {_fmt_pct(e.get('pct'))}" for e in ix)
            when = datetime.fromtimestamp(ts, KST).strftime("%H:%M")
            head = embed_brief_head(mkt, when, mood, [("보유 정리 검토", len(sells)), ("진입 검토", len(buys)),
                                                      ("위험", len(risks))], self.dash)
            alerts.extend([head] + [embed_sell(r) for r in sells] + [embed_pick(p) for p in buys + risks])
            log(f"{BRIEF_LABEL[mkt]} 장 점검 알림: 정리 {len(sells)} · 진입 {len(buys)} · 위험 {len(risks)}")

    # --- 시세
    def market_tick(self, ts, alerts):
        """지수·종목 시세를 받아 market.json 내용을 만듭니다. 상태가 바뀌었으면 True."""
        m = self.mcfg
        if not m.get("enabled", True):
            self.market_text = None
            return update_status(self.state, "market", None, "꺼짐 (config.json)", alerts)
        disc_due = self.dcfg.get("enabled", True) and (ts >= self.next["disc"] or (self.dart_all_on() and ts >= self.next["dall"])
                                                       or (self.china_on() and ts >= self.next["cn"]))
        if ts < self.next["market"] and not disc_due:
            return False
        cache = self.mcache
        if cache.get("src") != "naver":  # 예전(Yahoo) 캐시는 버려요
            cache.clear()
            cache["src"] = "naver"
        for k in ("q", "h", "i", "hfail", "ifetch"):
            cache.setdefault(k, {})
        targets = market_targets(self.cfg)
        errors, ok = {}, 0

        def store(tgt, q):
            nonlocal ok
            key = tgt["kind"] + ":" + tgt["code"]
            if q.get("price") is None:
                errors[tgt["name"]] = "값 없음"
                return
            q["at"] = ts
            q["time"] = q.get("time") or int(ts)
            cache["q"][key] = q
            ok += 1
            # 장중이면 받은 값을 당일 흐름에 이어 붙여요 (4시간 넘게 비면 새 장으로 봐요)
            if q.get("status") == "OPEN":
                pts = cache["i"].setdefault(key, [])
                if pts and q["time"] - pts[-1][0] > 4 * 3600:
                    pts.clear()
                if not pts or q["time"] > pts[-1][0]:
                    pts.append([q["time"], q["price"]])
                del pts[:-800]

        def by_kind(kind):
            return [t for t in targets if t["kind"] == kind]

        # 시세·뉴스는 제 간격(장중 2분)에만. 발굴·공시만 차례면 받아 둔 시세로 화면만 새로 만들어요.
        quotes_due = ts >= self.next["market"]
        news = cache.setdefault("news", {})
        ntypes = m.get("news_types") or []
        news_err = 0
        if quotes_due:
            # 1) 한 번에 여러 개 받는 것들
            def rows_of(obj):
                out = {}
                for d in (obj.get("datas") or []) if isinstance(obj, dict) else []:
                    if isinstance(d, dict):
                        for k in ("itemCode", "reutersCode", "symbolCode", "code"):
                            if d.get(k):
                                out[str(d[k])] = d
                return out

            usmap = cache.setdefault("usmap", {})
            usfail = cache.setdefault("usfail", {})
            usx = cache.setdefault("usx", {})
            for t in targets:
                if t["kind"] == "us_stock":
                    t["rcode"] = usmap.get(t["code"]) or t["code"]

            def qcode(t):
                return t.get("rcode") or t["code"]

            # 1-a) 중국·홍콩은 동방재부 실시간 값 (네이버는 15분 늦어요). 안 되면 아래 네이버로 받아요
            em_done = set()
            cn_t = [t for t in targets if t["kind"] in ("world_index", "us_stock") and is_cn(t["code"])]
            if cn_t:
                try:
                    got = em_quotes([t["code"] for t in cn_t], ts)
                    cache.pop("em_err", None)
                except Exception as e:  # noqa: BLE001
                    got = {}
                    if not cache.get("em_err"):
                        log(f"중국 실시간 시세 못 받음 (네이버 15분 지연 값으로): {_trim(str(e), 100)}")
                    cache["em_err"] = _trim(str(e), 100)
                for t in cn_t:
                    if t["code"] in got:
                        errors.pop(t["name"], None)
                        store(t, got[t["code"]])
                        em_done.add(t["code"])
            for kind, path in (("kr_stock", "domestic/stock"), ("kr_index", "domestic/index"),
                               ("world_index", "worldstock/index"), ("us_stock", "worldstock/stock")):
                group = [t for t in by_kind(kind) if t["code"] not in em_done]
                for i in range(0, len(group), 20):
                    part = group[i:i + 20]
                    try:
                        rows = rows_of(json.loads(naver_get(f"{NAVER_POLL}/{path}/" +
                                                            ",".join(urllib.parse.quote(qcode(t), safe="") for t in part))))
                        if not rows:
                            raise RuntimeError("빈 응답")
                    except Exception as e:  # noqa: BLE001
                        if len(part) == 1:
                            errors[part[0]["name"]] = _trim(str(e), 80)
                            continue
                        rows = {}
                        for j, t in enumerate(part):  # 묶음이 실패하면 하나씩 다시 (코드 하나가 틀린 경우 대비)
                            try:
                                rows.update(rows_of(json.loads(naver_get(f"{NAVER_POLL}/{path}/" +
                                                                         urllib.parse.quote(qcode(t), safe="")))))
                            except Exception as e2:  # noqa: BLE001
                                errors[t["name"]] = _trim(str(e2), 80)
                                if j == 0 and len(part) > 1:  # 첫 개도 안 되면 서버·인터넷 문제 → 나머지는 건너뜀
                                    for rest in part[1:]:
                                        errors[rest["name"]] = errors[t["name"]]
                                    break
                            time.sleep(0.2)
                    for t in part:
                        d = rows.get(qcode(t))
                        # 미국 주식 코드를 못 찾으면 거래소 꼬리표(.O 나스닥 / .N·없음 뉴욕 / .K 아멕스)를 붙여 한 번 찾아봐요
                        if d is None and kind == "us_stock" and "." not in t["code"] and ts - usfail.get(t["code"], 0) > 6 * 3600:
                            for cand in (t["code"] + ".O", t["code"] + ".N", t["code"] + ".K"):
                                try:
                                    got = rows_of(json.loads(naver_get(f"{NAVER_POLL}/{path}/" + urllib.parse.quote(cand, safe=""))))
                                except Exception:  # noqa: BLE001
                                    got = {}
                                time.sleep(0.2)
                                if cand in got:
                                    d, usmap[t["code"]], t["rcode"] = got[cand], cand, cand
                                    break
                            else:
                                usfail[t["code"]] = ts
                        if d is None:
                            errors.setdefault(t["name"], "응답에 없음")
                            continue
                        errors.pop(t["name"], None)
                        if kind == "us_stock":
                            ex = d.get("stockExchangeType")
                            name = (ex.get("name") or ex.get("code")) if isinstance(ex, dict) else (ex or d.get("stockExchangeName"))
                            if name:
                                usx[t["code"]] = str(name).upper()
                        store(t, parse_poll_row(d))
                    time.sleep(0.2)
            # 2) 환율·유가·금·국채
            for t in by_kind("marketindex"):
                try:
                    store(t, parse_marketindex(json.loads(naver_get(
                        f"{NAVER_MI}/productDetail?category={t['category']}&reutersCode={urllib.parse.quote(t['code'], safe='')}"))))
                except Exception as e:  # noqa: BLE001
                    errors[t["name"]] = _trim(str(e), 80)
                time.sleep(0.2)
            # 3) 국내 1분 시세로 당일 흐름 채우기 (장중 15분마다, 장 끝나고 한 번)
            imin = float(m["intraday_minutes"]) * 60
            for t in targets:
                if t["kind"] not in ("kr_stock", "kr_index"):
                    continue
                key = t["kind"] + ":" + t["code"]
                q = cache["q"].get(key) or {}
                last = cache["ifetch"].get(key, 0)
                ses = session_window(t["kind"], ts)
                bars = self.charts.setdefault(key, {})
                need = (q.get("status") == "OPEN" and ts - last >= min(imin, CHART_SECONDS)) or (ses and last < ses[1] + 60 <= ts) or "m" not in bars
                if not need or ts - cache["hfail"].get("i:" + key, 0) < 1800:
                    continue
                try:
                    pts = fetch_minutes(dict(t, bars=bars))
                    if pts:
                        cache["i"][key] = [list(p) for p in pts]
                    cache["ifetch"][key] = ts
                except Exception:  # noqa: BLE001 - 다음에 다시
                    cache["hfail"]["i:" + key] = ts
                time.sleep(0.2)
            for t in targets:   # 해외 종목·지수 1분봉은 대시보드 차트에만 써요 (중국·홍콩은 네이버가 15분 늦게 줘요)
                if t["kind"] not in ("us_stock", "world_index"):
                    continue
                key = t["kind"] + ":" + t["code"]
                q, last, ses = cache["q"].get(key) or {}, self.chart_min.get(key, 0), session_window(t["kind"], ts, t["code"])
                bars, late = self.charts.setdefault(key, {}), 1000 if is_cn(t["code"]) else 60
                need = (q.get("status") == "OPEN" and ts - last >= CHART_SECONDS) or (ses and last < ses[1] + late <= ts) or not last
                if need:
                    self.chart_min[key] = ts
                    try:
                        fetch_minutes(dict(t, bars=bars, rcode=qcode(t) if t["kind"] == "us_stock" else ""))
                    except Exception:  # noqa: BLE001 - 다음에 다시 (화면은 다른 곳에서도 받아요)
                        pass
                    time.sleep(0.2)
            # 4) 일봉 (6시간마다)
            hist_s = float(m["history_hours"]) * 3600
            for t in targets:
                key = t["kind"] + ":" + t["code"]
                h = cache["h"].get(key)
                bars = self.charts.setdefault(key, {}) if t["kind"] != "marketindex" else None
                if (h and "v" in h and ts - h.get("at", 0) < hist_s and (bars is None or "d" in bars)) or ts - cache["hfail"].get(key, 0) < 1800:
                    continue
                if t["kind"] == "us_stock":
                    rc = qcode(t)
                    t["exch"] = "" if is_cn(t["code"]) else usx.get(t["code"]) or t.get("exchange") or ("NASDAQ" if rc.endswith(".O") else "NYSE")
                try:
                    cache["h"][key] = dict(fetch_daily(dict(t, bars=bars)), at=ts)
                except Exception as e:  # noqa: BLE001
                    cache["hfail"][key] = ts
                    log(f"일봉 못 받음 ({t['name']}): {e}")
                time.sleep(0.2)

            # 5) 종목 뉴스 (30분마다). 알림은 제목에 종목명이 있고 강한 표현일 때만, 종목·방향별 쿨다운
            news = cache.setdefault("news", {})
            nat = cache.setdefault("news_at", {})
            nseen = cache.setdefault("news_seen", {})
            ntypes = m.get("news_types") or []
            npolicy = ALERT_LEVELS.get(m.get("news_alert", "keywords"), set())  # 예전 news_discord 는 v2.7부터 안 써요
            nretry = cache.setdefault("news_retry", {})
            nstory = cache.setdefault("news_story", {})   # 알림 보낸 소식 (같은 소식을 다시 알리지 않게)
            news_err = 0
            idf = news_idf([x.get("title", "") for v in news.values() for x in v] +
                           [x.get("title", "") for x in (cache.get("disc", {}).get("pool") or {}).values()])
            for t in targets:
                if (t.get("type") not in ntypes or ts - nat.get(t["code"], 0) < float(m["news_minutes"]) * 60
                        or ts < nretry.get(t["code"], 0)):
                    continue
                first = t["code"] not in nat  # 처음 받는 종목은 기준만 잡고 알림 없음
                if news_err >= 3 or gnews_blocked(cache, ts):  # 뉴스 서버가 막혔으면 나머지는 나중에
                    nretry[t["code"]] = max(ts + 600, (cache.get("gnews") or {}).get("until", 0))
                    continue
                try:
                    items = fetch_news(t["news_q"], limit=int(m.get("news_fetch", 30)))
                    nat[t["code"]] = ts
                    nretry.pop(t["code"], None)
                    gnews_note(cache, ts, None)
                except Exception as e:  # noqa: BLE001
                    nretry[t["code"]] = ts + 600  # 10분 뒤 다시
                    news_err += 1
                    gnews_note(cache, ts, e)
                    log(f"뉴스 못 받음 ({t['name']}): {e}")
                    continue
                items = [it for it in items if not news_noise(it["title"])]
                if t.get("type") in ("stock", "us", "cn") and t.get("aliases"):
                    # 종목 이름이 제목에 없는 기사(업종 기사·광고·다른 회사 기사)는 빼요
                    items = [it for it in items if news_mentions(it["title"], t["aliases"], t.get("news_exclude", []))]
                drop = t.get("aliases", [])
                told = [x for x in nstory.get(t["code"], []) if ts - x[0] < 3 * 86400]
                fresh = {"danger": [], "good": []}
                for it in items:
                    it["level"] = news_level(it["title"], m)
                    it["first_seen"] = nseen.setdefault(it["id"], int(ts))
                    if first or it["first_seen"] != int(ts) or (it.get("time") and ts - it["time"] > 2 * 86400):
                        continue
                    lv = news_alert_level(it["title"], m)
                    if not (lv and lv in npolicy and news_mentions(it["title"], t.get("aliases", []), t.get("news_exclude", []))):
                        continue
                    if any(news_same(it, {"title": x[1]}, idf, drop) for x in told):
                        continue  # 이미 알린 소식을 다른 매체가 다시 쓴 기사
                    fresh[lv].append(it)
                for lv, group in fresh.items():
                    if group and self.news_alert_ok(t["code"], lv, ts, m):
                        for g in cluster_news(group, idf, drop):
                            alerts.append(embed_news_group(t["name"], t.get("held", True), lv, g))
                            told.append([int(ts), g[0]["title"]])
                nstory[t["code"]] = told[-30:]
                news[t["code"]] = [story_item(g) for g in sorted(cluster_news(items, idf, drop),
                                                                 key=lambda g: -max((x.get("time") or 0) for x in g))][:8]
                time.sleep(0.3)
            for k in [k for k, v in nseen.items() if ts - v > 14 * 86400]:
                del nseen[k]
            for code in [c for c in news if not any(t["code"] == c for t in targets)]:
                news.pop(code, None)  # config 에서 뺀 종목

            # 다음 확인: 열린 시장이 있으면 짧게
            any_open = any((q or {}).get("status") == "OPEN" for q in cache["q"].values())
            weekday = now().weekday() < 5
            busy = any_open or (weekday and any(t["kind"] == "marketindex" for t in targets))
            if not ok and errors:
                self.next["market"] = ts + 300
            else:
                self.next["market"] = ts + (float(m["open_seconds"]) if busy else float(m["closed_minutes"]) * 60)

        stamps = [q.get("at", 0) for q in cache["q"].values()]
        idx_entries = [market_entry(x, cache, ts) for x in targets if x["kind"] not in ("kr_stock", "us_stock")]
        dart_items = dart_fix((load_json(DATA_PATH, {}) or {}).get("dart", []))
        ctx = outlook_ctx(idx_entries, news, dart_items, self.fin)
        ctx["flow"] = self.flow.get("c") or {}
        oil = self.oil_now(ts)
        self.world_ctx(ctx, cache, targets, oil)
        for e in idx_entries:
            if e.get("symbol") == "CLcv1" and e.get("pct") is None and oil and e.get("price"):      # 네이버에 어제 값이 없을 때
                e["pct"], e["prev"] = oil["pct"], round(e["price"] / (1 + oil["pct"] / 100), 2)
                e["chg"] = round(e["price"] - e["prev"], 2)
        try:
            ctx["lev"] = long_events(cache, targets, news, dart_items, self.fin, ts)
        except Exception as e:  # noqa: BLE001 - 장기 소식 정리 문제로 시세가 멈추면 안 돼요
            log(f"장기 소식 정리 오류: {e!r}")
        stk_entries = [market_entry(x, cache, ts, ctx) for x in targets if x["kind"] in ("kr_stock", "us_stock")]
        comps = {c["stock_code"]: c for c in self.cfg.get("dart", {}).get("companies", [])}
        for e in stk_entries:
            c = comps.get(e.get("code")) or {}
            bp = c.get("buy_price")
            if is_held(c) and isinstance(bp, (int, float)) and not isinstance(bp, bool) and bp > 0:
                e["buy"] = bp
                if e.get("price") is not None:
                    e["gain"] = round((e["price"] / bp - 1) * 100, 2)
        try:
            found = self.discover(ts, cache, m, ctx, disc_due, targets)
        except Exception as e:  # noqa: BLE001 - 발굴 문제로 시세·공시가 멈추면 안 돼요
            log(f"종목 발굴 오류: {e!r}")
            found = {"picks": [], "stories": [], "scan": {"err": _trim(str(e), 200)}}
        sells = self.reviews(stk_entries, cache, ctx)
        now_obj = self.now_payload(ts, found, sells)
        self.instant_check(ts, now_obj, alerts)
        try:
            self.avg_check(ts, stk_entries, dart_items, news, alerts)
        except Exception as e:  # noqa: BLE001 - 물타기 판정 문제로 시세가 멈추면 안 돼요
            log(f"물타기 판정 오류: {e!r}")
        self.brief_check(ts, now_obj, idx_entries, alerts)
        self.brief30_check(ts, now_obj, idx_entries, targets, alerts)
        payload = {"updated_at": datetime.fromtimestamp(max(stamps), KST).isoformat(timespec="seconds") if stamps else "",
                   "source": "네이버 증권",
                   "news": {code: items for code, items in news.items()
                            if any(t["code"] == code and t.get("type") in ntypes for t in targets)},
                   "indices": idx_entries, "stocks": stk_entries, "now": now_obj, "bot": VERSION,
                   "fin_meta": self.fin.get("meta") or {},
                   "outlook_stats": track_outlooks(cache, stk_entries, targets, ts)}
        self.market_text = json.dumps(payload, ensure_ascii=False, separators=(",", ":"))  # 자주 올리니 공백 없이
        self.build_charts(ts, targets, payload)

        mtext = json.dumps(cache, ensure_ascii=False, separators=(",", ":"))
        if mtext != self.saved_mcache_text and not self.args.dry_run:
            save_text(MARKET_CACHE_PATH, mtext)
        self.saved_mcache_text = mtext

        if self.market_upload_err:
            return update_status(self.state, "market", False, "시세 업로드 실패: " + self.market_upload_err, alerts)
        if not ok and errors:
            return update_status(self.state, "market", False, "시세를 받지 못했어요: " +
                                 _trim("; ".join(f"{k} {v}" for k, v in errors.items()), 250), alerts)
        n_ix = sum(1 for x in payload["indices"] if not x.get("missing"))
        n_st = sum(1 for x in payload["stocks"] if not x.get("missing"))
        msg = f"정상 · 지수 {n_ix}개 · 종목 {n_st}개"
        if news_err:
            msg += f" · 뉴스 {news_err}곳 못 받음"
        if gnews_blocked(cache, ts):
            msg += f" · 구글 뉴스 요청 제한으로 {datetime.fromtimestamp(cache['gnews']['until'], KST):%H:%M}까지 쉬는 중"
        if errors:
            msg += " · 못 받은 것: " + ", ".join(errors)
        return update_status(self.state, "market", True, msg, alerts)

    # --- 한 번 확인
    def tick(self):
        ts = time.time()
        t = now()
        cfg, state, data = self.cfg, self.state, self.data
        alerts = []
        status_changed = False
        new_dart, new_g2b = [], []
        first_run = not state.get("initialized")

        if self.gh and ts >= self.next["cfg"]:
            self.sync_config(alerts)
            self.next["cfg"] = ts + self.sched["config_sync_minutes"] * 60
            cfg = self.cfg

        # 1) DART
        if ts >= self.next["dart"]:
            wait = self.interval("dart", t)
            if not cfg.get("dart", {}).get("enabled", True):
                status_changed |= update_status(state, "dart", None, "꺼짐 (config.json)", alerts)
            elif not self.dart_key:
                status_changed |= update_status(state, "dart", None, "DART_API_KEY 미설정", alerts)
            else:
                try:
                    every = max(1, int(self.sched.get("dart_unheld_every", 1)))
                    include_unheld = self.dart_round % every == 0
                    self.dart_round += 1
                    if "primed_corps" not in state:  # 예전 버전에서 넘어온 경우: 이미 확인하던 종목은 그대로
                        state["primed_corps"] = sorted(k for k, v in state.get("corp_codes", {}).items() if v)
                    items, problems, cache_changed, queried = fetch_dart(
                        cfg, state, self.dart_key, include_unheld=include_unheld)
                    status_changed |= cache_changed
                    primed_corps = set(state["primed_corps"])
                    seen = set(state.get("seen_dart", []))
                    for it in sorted(items, key=lambda x: x["id"]):
                        if it["id"] not in seen:
                            it["first_seen"] = t.isoformat(timespec="seconds")
                            if it["stock_code"] not in primed_corps:
                                it["quiet"] = True  # 새로 추가한 종목의 지난 공시: 대시보드에만
                            new_dart.append(it)
                            seen.add(it["id"])
                    newly_added = sorted(set(queried) - primed_corps)
                    if newly_added:
                        state["primed_corps"] = sorted(primed_corps | set(queried))
                        status_changed = True
                    state["seen_dart"] = sorted(seen)[-4000:]
                    n_held, n_unheld = count_held(cfg, dart_only=True)
                    msg = f"정상 · 보유 {n_held}개 · 미보유 {n_unheld}개"
                    if problems:
                        msg += " · 못 찾은 종목코드: " + ", ".join(problems)
                    status_changed |= update_status(state, "dart", True, msg, alerts)
                except RateLimited as e:
                    log(str(e))
                    wait = 1800
                    status_changed |= update_status(state, "dart", False, str(e), alerts)
                except Exception as e:  # noqa: BLE001
                    log(f"DART 오류: {e}")
                    wait = max(wait, 120)
                    status_changed |= update_status(state, "dart", False, _trim(str(e), 300), alerts)
            self.next["dart"] = ts + wait

        # 2) 나라장터
        if ts >= self.next["g2b"]:
            wait = self.interval("g2b", t)
            if not cfg.get("g2b", {}).get("enabled", True):
                status_changed |= update_status(state, "g2b", None, "꺼짐 (config.json)", alerts)
            elif not self.g2b_key:
                status_changed |= update_status(state, "g2b", None, "DATA_GO_KR_KEY 미설정", alerts)
            else:
                # 응답이 느릴 때가 많아서 따로(스레드) 받아요. 기다리는 동안에도 공시·시세는 멈추지 않아요
                job = self.g2b_job
                if job is None:
                    ok_at = float(state.get("g2b_ok") or 0)
                    look = float(cfg.get("g2b", {}).get("lookback_hours", 3))
                    job = self.g2b_job = {"at": ts, "done": False, "hours": look + ((ts - ok_at) / 3600 if ok_at else 0)}   # 끊겼던 동안의 개찰도 다시 훑어요

                    def work(job=job, cfg=cfg, key=self.g2b_key):
                        try:
                            job["items"], job["fails"] = fetch_g2b(cfg, key, job["hours"])
                        except Exception as e:  # noqa: BLE001
                            job["err"] = e
                        job["done"] = True
                    if self.args.dry_run or getattr(self.args, "once", False):
                        work()
                    else:
                        threading.Thread(target=work, name="g2b", daemon=True).start()
                        job["wait"] = True
                if not job["done"]:
                    wait = 5 if ts - job["at"] < 900 else wait
                    if ts - job["at"] >= 900:
                        self.g2b_job = None          # 15분 넘게 소식이 없으면 버리고 다음에 새로
                else:
                    self.g2b_job = None
                    seen = set(state.get("seen_g2b", []))
                    for it in job.get("items") or []:
                        if it["id"] not in seen:
                            it["first_seen"] = t.isoformat(timespec="seconds")
                            new_g2b.append(it)
                            seen.add(it["id"])
                    state["seen_g2b"] = list(seen)[-4000:]
                    err = job.get("err") or (job["fails"][0][1] if job.get("fails") else None)
                    if err is None:
                        state["g2b_ok"], state["g2b_bad"] = int(job["at"]), 0
                        status_changed |= update_status(state, "g2b", True, "정상", alerts)
                    else:
                        n = state["g2b_bad"] = int(state.get("g2b_bad") or 0) + 1
                        wait = min(wait, 120 * n)              # 늦으면 2분, 4분 뒤에 다시
                        why = g2b_error(err) + (f" ({job['fails'][0][0]}만, 나머지는 정상)" if job.get("fails") else "")
                        last = f" · 마지막 정상 {datetime.fromtimestamp(state['g2b_ok'], KST):%m/%d %H:%M}" if state.get("g2b_ok") else ""
                        log(f"나라장터: {why} · {wait // 60:.0f}분 뒤 다시 ({n}번째) · {_trim(str(err), 120)}")
                        if n < 4 and state.get("status", {}).get("g2b", {}).get("state") in ("ok", "slow"):
                            # 잠깐 늦는 건 흔해서 '오류'로 알리지 않고, 놓친 시간은 다음 성공 때 다시 훑어요
                            status_changed |= soft_status(state, "g2b", f"{why}. 곧 다시 확인해요{last}")
                        else:
                            status_changed |= update_status(state, "g2b", False, f"{why}. 계속 다시 확인하고 있어요{last}", alerts)
            self.next["g2b"] = ts + wait

        # 2.5) 시세
        try:
            status_changed |= self.market_tick(ts, alerts)
        except Exception as e:  # noqa: BLE001 - 시세 문제로 공시 알림이 멈추면 안 돼요
            log(f"시세 오류: {e!r}")
            self.next["market"] = ts + 300

        # 3) 일정
        reminders = due_reminders(cfg, state)

        # 4) 알림 만들기 (소스가 처음 성공한 회차의 과거 항목은 대시보드에만)
        primed = state.setdefault("primed", {})
        newly = [s for s in ("dart", "g2b")
                 if state.get("status", {}).get(s, {}).get("state") == "ok" and not primed.get(s)]
        for s in newly:
            primed[s] = True
        alerts = [a for a in alerts if not any(a["title"] == f"✅ {LABEL[s]} 다시 정상" for s in newly)]
        dcfg = cfg.get("dart", {})
        lv_held = ALERT_LEVELS.get(dcfg.get("alert_held", "all"), ALERT_LEVELS["all"])
        lv_unheld = ALERT_LEVELS.get(dcfg.get("alert_unheld", "keywords"), ALERT_LEVELS["keywords"])
        alert_dart = [] if "dart" in newly else [
            x for x in new_dart
            if not x.get("quiet") and x["level"] in (lv_held if x.get("held", True) else lv_unheld)]
        for x in new_dart:
            x.pop("quiet", None)
        alert_g2b = [] if "g2b" in newly else new_g2b

        embeds = []
        if first_run:
            words = {"ok": "정상 ✅", "fail": "오류 ⚠️", "off": "미설정"}
            lines = [f"• {LABEL[s]}: {words.get(state.get('status', {}).get(s, {}).get('state'), '-')}"
                     for s in ("dart", "g2b")]
            n_held, n_unheld = count_held(cfg)
            embeds.append(system_embed(
                "✅ 투자 레이더 연결 완료",
                f"보유 {n_held}개 · 미보유 {n_unheld}개 종목을 지켜보기 시작했어요.\n"
                + "\n".join(lines) +
                f"\n\n최근 공시 {len(new_dart)}건, 관련 개찰 {len(new_g2b)}건은 대시보드에만 담았어요. "
                "알림은 지금부터 새로 뜨는 것만 보낼게요."))
        else:
            for s in newly:
                n = len(new_dart) if s == "dart" else len(new_g2b)
                embeds.append(system_embed(f"✅ {LABEL[s]} 확인 시작",
                                           f"최근 {n}건은 대시보드에만 담았어요. 지금부터 새로 뜨는 것만 알려드릴게요."))
        embeds += [embed_dart(x) for x in alert_dart]
        embeds += [embed_g2b(x) for x in alert_g2b]
        embeds += [embed_event(ev, d) for ev, d in reminders]
        embeds += alerts
        if any(x["level"] == "danger" and x.get("held", True) for x in alert_dart):
            state["pending_mention"] = cfg.get("discord", {}).get("mention_on_danger", "") or ""
        if embeds:
            self.enqueue(embeds)
        state["initialized"] = True

        # 5) 대시보드 데이터
        dash = cfg.get("dashboard", {})
        if new_dart or new_g2b or status_changed or first_run or not data.get("title"):
            data["dart"] = sorted(merge_items(data.get("dart", []), new_dart),
                                  key=lambda x: x["id"], reverse=True)[:int(dash.get("max_dart", 200))]
            data["g2b"] = sorted(merge_items(data.get("g2b", []), new_g2b),
                                 key=lambda x: (x.get("opened_at", ""), x["id"]), reverse=True)[:int(dash.get("max_g2b", 100))]
            data["saved_at"] = t.isoformat(timespec="seconds")
        data["title"] = dash.get("title", "투자 레이더")
        data["events"] = cfg.get("events", [])
        data["watchlist"] = [{"name": c.get("name"), "stock_code": c.get("stock_code"), "held": is_held(c),
                              "type": c.get("type", "stock")}
                             for c in cfg.get("dart", {}).get("companies", [])]
        data["schedule_text"] = schedule_text(self.sched)
        data["device"] = cfg.get("device_name", "")
        if self.gh and self.mcfg.get("enabled", True):
            data["market_url"] = f"https://raw.githubusercontent.com/{self.gh.repo}/{MARKET_BRANCH}/{MARKET_FILE}"
        else:
            data.pop("market_url", None)
        data["status"] = {k: {"state": v.get("state"), "message": v.get("message", ""),
                              "since": v.get("since", "")}
                          for k, v in state.get("status", {}).items()}
        data_text = dumps(data)
        if data_text != self.saved_data_text:
            if not self.args.dry_run:
                save_text(DATA_PATH, data_text)
            self.saved_data_text = data_text

        # 6) GitHub 업로드
        self.upload(ts, t, data_text)
        self.fin_tick(ts)
        self.flow_tick(ts)

        # 7) 디스코드 전송 (실패하면 다음 회차에 다시)
        self.flush()

        # 8) 상태 저장
        state_text = dumps(state)
        if state_text != self.saved_state_text and not self.args.dry_run:
            save_text(STATE_PATH, state_text)
            self.saved_state_text = state_text

        if new_dart or new_g2b or reminders:
            log(f"새 공시 {len(new_dart)} · 새 개찰 {len(new_g2b)} · 일정 {len(reminders)}")

    def upload(self, ts, t, data_text):
        if not self.gh or ts < self.upload_backoff_until:
            return
        s = self.sched
        alerts = []
        try:
            if data_text != self.uploaded_data_text and ts - self.last_data_upload >= s["upload_min_seconds"]:
                self.gh.put("docs/data.json", data_text, f"데이터 갱신 {t:%m-%d %H:%M}")
                self.uploaded_data_text = data_text
                self.last_data_upload = ts
            if ts - self.last_alive_upload >= s["alive_minutes"] * 60:
                alive = {"alive_at": t.isoformat(timespec="seconds"), "device": self.cfg.get("device_name", ""),
                         "version": VERSION, "schedule_text": schedule_text(s)}
                self.gh.put("docs/alive.json", dumps(alive), f"생존 신호 {t:%m-%d %H:%M}")
                self.last_alive_upload = ts
            update_status(self.state, "github", True, "정상", alerts)
        except Exception as e:  # noqa: BLE001
            log(f"GitHub 업로드 오류 (2분 뒤 다시 시도): {e}")
            self.upload_backoff_until = ts + 120
            update_status(self.state, "github", False, _trim(str(e), 300), alerts)
        if alerts:
            self.enqueue(alerts)
        # 시세는 따로: 실패해도 공시 데이터·생존 신호 업로드는 막지 않아요
        if (self.market_text and (self.market_text != self.uploaded_market_text or self.chart_new) and ts >= self.upload_backoff_until
                and ts - self.last_market_upload >= float(self.mcfg["upload_seconds"])):
            try:
                files = {MARKET_FILE: self.market_text}
                if self.chart_new:
                    try:
                        self.chart_sha, self.chart_new = self.gh.blob(self.chart_text), False
                    except Exception as e:  # noqa: BLE001 - 봉 자료를 못 올려도 시세는 (먼저 올린 봉 자료와 함께) 올려요
                        log(f"봉차트 자료 업로드 오류 (다음에 다시): {e}")
                if self.chart_sha:
                    files[CHART_FILE] = {"sha": self.chart_sha}
                try:
                    self.gh.publish_branch(MARKET_BRANCH, files, f"시세 {t:%m-%d %H:%M}")
                except Exception:  # noqa: BLE001 - 봉 자료 번호가 사라졌을 수도 있으니 시세만 다시
                    if CHART_FILE not in files:
                        raise
                    self.chart_sha, self.chart_new = None, True
                    self.gh.publish_branch(MARKET_BRANCH, {MARKET_FILE: self.market_text}, f"시세 {t:%m-%d %H:%M}")
                self.uploaded_market_text = self.market_text
                self.market_upload_err = None
            except Exception as e:  # noqa: BLE001
                log(f"시세 업로드 오류 (5분 뒤 다시 시도): {e}")
                self.market_upload_err = _trim(str(e), 200)
            self.last_market_upload = ts if not self.market_upload_err else ts + 180
        # 재무 요약: 바뀌었을 때만, 모으는 동안엔 20분에 한 번
        if self.fin_dirty and self.fin_on() and ts >= self.upload_backoff_until and ts - self.last_fin_upload >= 1200:
            self.last_fin_upload = ts
            try:
                self.gh.publish_branch(FIN_BRANCH, {FIN_FILE: self.fin_public()}, f"재무 요약 {t:%m-%d %H:%M}")
                self.fin_dirty = False
            except Exception as e:  # noqa: BLE001
                log(f"재무 요약 업로드 오류 (20분 뒤 다시): {e}")

        if self.flow_dirty and ts >= self.upload_backoff_until and ts - self.last_flow_upload >= 6 * 3600:
            self.last_flow_upload = ts
            try:
                self.gh.publish_branch(FLOW_BRANCH, {FLOW_FILE: json.dumps({k: self.flow.get(k) or {} for k in ("c", "ix")}, ensure_ascii=False, separators=(",", ":"))}, f"수급 기록 {t:%m-%d %H:%M}")
                self.flow_dirty = False
            except Exception as e:  # noqa: BLE001
                log(f"수급 기록 업로드 오류 (여섯 시간 뒤 다시): {e}")

    def enqueue(self, embeds):
        self.state["pending"] = (self.state.get("pending", []) + embeds)[-PENDING_MAX:]
        if not self.kakao or not Kakao.linked():
            return
        kc = self.cfg.get("kakao", {})
        mode = kc.get("send", "alerts")
        domains = list(kc.get("domains") or KAKAO_DOMAINS) + ([self.dash] if self.dash else [])
        msgs = [embed_to_kakao(e, self.dash, domains) for e in embeds if kakao_wanted(e, mode)]
        if msgs:
            self.state["kakao_pending"] = (self.state.get("kakao_pending", []) + msgs)[-KAKAO_PENDING_MAX:]

    def kakao_keepalive(self):
        """리프레시 토큰(약 2달)이 한 달 안쪽으로 남으면 하루 한 번 새로 받아 연장해요."""
        data = load_json(KAKAO_TOKEN_PATH, {}) or {}
        ts = time.time()
        if data.get("refresh_expires_at", 0) - ts > 25 * 86400 or ts - self.state.get("kakao_keepalive", 0) < 86400:
            return
        self.state["kakao_keepalive"] = int(ts)
        self.kakao.token(force=True)

    def kakao_broken(self, e):
        Kakao.mark_broken(str(e))
        log(f"카카오톡 연결 끊김: {e}")
        self.state["kakao_pending"] = []
        self.state["pending"] = (self.state.get("pending", []) + [system_embed(
            "⚠️ 카카오톡 전달이 멈췄어요",
            f"{e}\nTermux에서 `radar kakao` 로 다시 연결하면 돼요. 디스코드 알림은 그대로 와요.")])[-PENDING_MAX:]

    def flush_kakao(self):
        if not self.kakao or not Kakao.linked():
            return
        try:
            self.kakao_keepalive()
        except KakaoAuthError as e:
            self.kakao_broken(e)
            return
        except Exception as e:  # noqa: BLE001
            log(f"카카오 토큰 연장 실패 (내일 다시): {e}")
        q = self.state.get("kakao_pending", [])
        if not q:
            return
        if len(q) > 25:  # 한꺼번에 너무 많으면 앞쪽은 요약 한 줄로
            q = [{"text": f"알림 {len(q) - 10}건이 한꺼번에 와서 앞의 것은 대시보드·디스코드에서 확인해 주세요.",
                  "url": self.dash, "button": "대시보드 열기"}] + q[-10:]
        sent = 0
        try:
            for msg in q[:15]:
                self.kakao.send(msg["text"], msg["url"] or self.dash, msg.get("button") or "대시보드 열기")
                sent += 1
                time.sleep(0.4)
        except KakaoAuthError as e:
            self.kakao_broken(e)
            return
        except Exception as e:  # noqa: BLE001 - 네트워크 오류 등은 다음에 다시
            log(f"카카오톡 전송 실패, 다음에 다시 보낼게요 (남은 {len(q) - sent}건): {e}")
        if sent:
            log(f"카카오톡 알림 {sent}건 전송")
        self.state["kakao_pending"] = q[sent:]

    def flush(self):
        try:
            self.flush_kakao()
        except Exception as e:  # noqa: BLE001
            log(f"카카오톡 처리 오류: {e!r}")
        pending = self.state.get("pending", [])
        if not pending:
            return
        content = self.state.get("pending_mention", "")
        try:
            send_embeds(self.webhook, self.cfg, pending, content, dry_run=self.args.dry_run)
            log(f"디스코드 알림 {len(pending)}건 전송")
            self.state["pending"] = []
            self.state["pending_mention"] = ""
        except Exception as e:  # noqa: BLE001
            sent = getattr(e, "sent", 0)
            self.state["pending"] = pending[sent:]
            if sent:
                self.state["pending_mention"] = ""
            log(f"디스코드 전송 실패, 다음 회차에 다시 보낼게요 (남은 {len(pending) - sent}건): {e}")

    def notify_now(self, title, desc):
        try:
            send_embeds(self.webhook, self.cfg, [system_embed(title, desc)], dry_run=self.args.dry_run)
        except Exception as e:  # noqa: BLE001
            log(f"디스코드 전송 실패: {e}")

    def seconds_until_next(self):
        ts = time.time()
        nxt = min(self.next["dart"], self.next["g2b"])
        if self.mcfg.get("enabled", True):
            nxt = min(nxt, self.next["market"])
            if self.dcfg.get("enabled", True):
                nxt = min(nxt, self.next["disc"])
                if self.dart_all_on():
                    nxt = min(nxt, self.next["dall"])
                if self.china_on():
                    nxt = min(nxt, self.next["cn"])
        if self.fin_on():
            nxt = min(nxt, self.next["fin"])
        if self.gh:
            up = self.last_alive_upload + self.sched["alive_minutes"] * 60
            if self.saved_data_text != self.uploaded_data_text:
                up = min(up, self.last_data_upload + self.sched["upload_min_seconds"])
            if self.market_text and self.market_text != self.uploaded_market_text:
                up = min(up, self.last_market_upload + float(self.mcfg["upload_seconds"]))
            nxt = min(nxt, self.next["cfg"], max(up, self.upload_backoff_until))
        if self.state.get("pending"):
            nxt = min(nxt, ts + 60)
        return max(5.0, min(60.0, nxt - ts))


# ---------------------------------------------------------------- 실행 모드
def acquire_lock():
    if fcntl is None:
        return None
    os.makedirs(os.path.dirname(LOCK_PATH), exist_ok=True)
    fh = open(LOCK_PATH, "w")
    try:
        fcntl.flock(fh, fcntl.LOCK_EX | fcntl.LOCK_NB)
    except OSError:
        fh.close()
        return False
    fh.write(str(os.getpid()))
    fh.flush()
    return fh


def run_loop(args):
    global _log_to_file
    _log_to_file = True
    lock = acquire_lock()
    if lock is False:
        print("이미 실행 중이에요. (멈추려면: radar stop)")
        return 0
    radar = Radar(args)

    def on_term(signum, frame):
        raise SystemExit(0)
    signal.signal(signal.SIGTERM, on_term)

    est = radar.dart_daily_estimate()
    warn = ""
    if est > 19000:
        warn = (f"\n\n⚠️ 지금 설정이면 DART 호출이 하루 약 {est:,}회로 한도(2만 회)에 가까워요. "
                "종목 수를 줄이거나 config.json 의 schedule 간격을 늘리세요.")
    log(f"시작 (버전 {VERSION}) · {schedule_text(radar.sched)} · DART 예상 하루 {est:,}회")
    radar.notify_now("▶️ 투자 레이더 시작",
                     f"{radar.cfg.get('device_name') or '이 기기'}에서 실행을 시작했어요.\n"
                     f"{schedule_text(radar.sched)}\n대시보드 업로드: {'켜짐' if radar.gh else '꺼짐 (GitHub 설정 없음)'}"
                     + warn)
    try:
        while True:
            try:
                radar.tick()
            except Exception as e:  # noqa: BLE001 - 어떤 오류가 나도 루프는 계속
                log(f"예상치 못한 오류: {e!r}")
            time.sleep(radar.seconds_until_next())
    except (KeyboardInterrupt, SystemExit):
        log("종료")
        radar.notify_now("⏹️ 투자 레이더 종료", "직접 멈췄어요. 다시 켜려면 Termux에서 `radar start`")
    return 0


def setup_github():
    token = os.environ.get("GITHUB_TOKEN", "").strip()
    repo = os.environ.get("GITHUB_REPO", "").strip()
    if not token or not repo:
        print("GITHUB_TOKEN / GITHUB_REPO 가 설정되지 않았어요.")
        return 1
    gh = GitHub(token, repo)
    err = gh.check()
    if err:
        print("❌ " + err)
        return 1
    ok = True
    for rel in SETUP_FILES:
        path = os.path.join(ROOT, rel)
        if not os.path.exists(path):
            continue
        with open(path, encoding="utf-8") as f:
            text = f.read()
        try:
            gh.put(rel, text, f"투자 레이더 설치: {rel}")
            print(f"  ✅ {rel}")
        except Exception as e:  # noqa: BLE001
            ok = False
            print(f"  ❌ {rel}: {e}")
            if rel.startswith(".github/"):
                print("     → 토큰 권한에 'Workflows: Read and write' 를 추가했는지 확인하세요. "
                      "(이 파일은 휴대폰 봇 감시용이라 없어도 봇은 동작해요)")
    # 예전 'GitHub에서 10분마다 실행' 버전이 있으면 알림이 두 번 오지 않게 지웁니다.
    try:
        if gh.delete(".github/workflows/monitor.yml", "휴대폰 버전으로 전환: GitHub 실행 끄기"):
            print("  🧹 예전 GitHub 실행 파일(monitor.yml)을 지웠어요 (알림 중복 방지)")
    except Exception as e:  # noqa: BLE001
        ok = False
        print(f"  ❌ 예전 monitor.yml 삭제 실패: {e}\n     → GitHub 저장소 Actions 탭에서 '투자 레이더' 워크플로를 Disable 해 주세요.")
    print("완료" if ok else "일부 파일을 올리지 못했어요. 위 메시지를 확인하세요.")
    return 0 if ok else 2


def set_env_values(values):
    """.env 의 KEY=VALUE 를 바꾸거나 덧붙여요 (휴대폰에만 있는 파일)."""
    lines = []
    if os.path.exists(ENV_PATH):
        with open(ENV_PATH, encoding="utf-8") as f:
            lines = f.read().splitlines()
    for k, v in values.items():
        row = f"{k}={v}"
        for i, ln in enumerate(lines):
            if ln.split("=", 1)[0].strip() == k:
                lines[i] = row
                break
        else:
            lines.append(row)
        os.environ[k] = v
    save_text(ENV_PATH, "\n".join(lines) + "\n")
    try:
        os.chmod(ENV_PATH, 0o600)
    except OSError:
        pass


def setup_sec(ask=input):
    """미국 재무제표용 연락처: 이메일을 물어보고, SEC 에서 바로 받아지는지 확인한 뒤 이 휴대폰의 .env 에만 적어요."""
    old = os.environ.get("SEC_CONTACT", "").strip()
    print("미국 증권거래위원회(SEC)는 자료를 받는 사람의 이메일을 요청에 적어 달라고 해요.")
    print("이메일은 이 휴대폰의 .env 에만 저장되고 GitHub 에는 올라가지 않아요. SEC 에 자료를 요청할 때만 함께 보내요.")
    try:
        mail = ask("이메일 주소" + (" [엔터 = 기존 값 유지]" if old else "") + ": ").strip() or old
    except (EOFError, KeyboardInterrupt):
        mail = ""
    if not re.fullmatch(r"[A-Za-z0-9._%+\-]+@[A-Za-z0-9.\-]+\.[A-Za-z]{2,}", mail):
        print("❌ 이메일 모양이 아니에요. 저장하지 않았어요. 다시 하려면: radar sec")
        return 1
    print("SEC 에서 받아지는지 확인하는 중...")
    try:
        n, err = len(sec_get(SEC_TICKERS, mail).get("data") or []), None
    except Exception as e:  # noqa: BLE001
        n, err = 0, e
    if err is None and n < 1000:
        err = f"회사 목록이 {n}개뿐이에요"
    if getattr(err, "code", 0) == 403:
        print("❌ 이 이메일로도 SEC 가 막았어요 (403). 저장하지 않았어요. 10분쯤 뒤에 다시 하거나 다른 이메일로 해 보세요.")
        return 1
    set_env_values({"SEC_CONTACT": mail})
    if err is not None:
        print(f"⚠️ 이메일은 저장했지만 지금은 확인하지 못했어요: {_trim(str(err), 120)}")
        return 0
    print(f"✅ 연결됐어요 (미국 상장사 {n:,}개 확인). 재무제표는 봇이 몇 분에 걸쳐 나눠 받아요.")
    return 0


KOE_HINT = {
    "KOE006": "리다이렉트 URI가 등록되지 않았어요. [앱] > [플랫폼 키] > [REST API 키]에 아래 주소를 그대로 등록하세요",
    "KOE004": "카카오 로그인이 꺼져 있어요. [카카오 로그인] > [사용 설정]에서 상태를 ON으로 바꾸세요",
    "KOE010": "클라이언트 시크릿이 틀렸어요. `radar kakao reset` 으로 키를 다시 넣으세요",
    "KOE101": "REST API 키가 틀렸어요. `radar kakao reset` 으로 키를 다시 넣으세요",
    "KOE320": "코드가 만료됐거나 이미 썼어요. `radar kakao` 를 처음부터 다시 해 주세요 (코드는 한 번만, 몇 분 안에 써야 해요)",
}


def setup_kakao(reset=False):
    key = "" if reset else os.environ.get("KAKAO_REST_KEY", "").strip()
    secret = "" if reset else os.environ.get("KAKAO_CLIENT_SECRET", "").strip()
    if not key:
        print("카카오 디벨로퍼스 > 내 앱 > [앱] > [플랫폼 키] > [REST API 키] 화면의 값을 붙여 넣으세요.")
        key = input("REST API 키: ").strip()
        if not key:
            print("취소했어요.")
            return 1
        secret = input("클라이언트 시크릿 (같은 화면, 없으면 그냥 Enter): ").strip()
        set_env_values({"KAKAO_REST_KEY": key, "KAKAO_CLIENT_SECRET": secret})
    repo = os.environ.get("GITHUB_REPO", "").strip()
    redirect = os.environ.get("KAKAO_REDIRECT_URI", "").strip() or (dashboard_url(repo) + "kakao.html" if repo else "")
    if not redirect.startswith("https://"):
        print(".env 에 GITHUB_REPO 가 없어서 돌아올 주소를 만들 수 없어요. KAKAO_REDIRECT_URI 를 넣어 주세요.")
        return 1
    k = Kakao(key, secret, redirect)
    url = k.auth_url()
    print("\n1) 브라우저가 열리면 카카오 로그인 → '카카오톡 메시지 전송'에 동의하세요.")
    print("   (안 열리면 아래 주소를 길게 눌러 복사해 브라우저에 붙여 넣으세요)\n")
    print(url + "\n")
    import shutil
    import subprocess
    opener = shutil.which("termux-open-url")
    if opener:
        subprocess.run([opener, url], check=False)
    print("2) 동의하면 '카카오 연결 코드' 화면이 나와요. [코드 복사]를 누르고 여기로 돌아와 붙여 넣으세요.")
    raw = input("코드: ").strip()
    if "code=" in raw:
        raw = (urllib.parse.parse_qs(urllib.parse.urlparse(raw).query).get("code") or [""])[0]
    if not raw:
        print("코드가 비어 있어요. 다시 해 주세요.")
        return 1
    try:
        tok = k.exchange(raw)
    except RuntimeError as e:
        info = getattr(e, "info", {}) or {}
        hint = KOE_HINT.get(info.get("error_code", ""), "")
        print(f"❌ 토큰을 받지 못했어요: {e}" + (f"\n   → {hint}" if hint else ""))
        if info.get("error_code") == "KOE006":
            print("   " + redirect)
        return 1
    try:
        k.send("✅ 투자 레이더와 카카오톡을 연결했어요.\n앞으로 디스코드 알림이 '나와의 채팅'에도 남아요.",
               dashboard_url(repo), "대시보드 열기")
    except Exception as e:  # noqa: BLE001
        print(f"❌ 테스트 메시지를 보내지 못했어요: {e}")
        print("   → [카카오 로그인] > [동의항목]에서 '카카오톡 메시지 전송'을 켜고, `radar kakao` 를 다시 해 주세요.")
        return 1
    days = max(0, int((tok.get("refresh_expires_at", 0) - time.time()) / 86400))
    print(f"✅ 연결 완료! 카카오톡 '나와의 채팅'을 확인하세요. (봇이 쓰는 동안 알아서 연장돼요 · 지금 기준 {days}일)")
    return 0


def main():
    p = argparse.ArgumentParser(description="투자 레이더 봇")
    p.add_argument("--loop", action="store_true", help="계속 실행 (휴대폰용)")
    p.add_argument("--once", action="store_true", help="한 번만 확인")
    p.add_argument("--dry-run", action="store_true", help="디스코드·GitHub 로 보내지 않고 파일도 저장하지 않음")
    p.add_argument("--test-discord", action="store_true", help="디스코드 테스트 메시지 전송")
    p.add_argument("--setup-github", action="store_true", help="저장소에 대시보드·설정·감시 파일 올리기")
    p.add_argument("--kakao-setup", action="store_true", help="카카오톡 '나에게 보내기' 연결")
    p.add_argument("--kakao-reset", action="store_true", help="카카오 키부터 다시 넣고 연결")
    p.add_argument("--sec-setup", action="store_true", help="미국 재무제표용 이메일 넣기 (SEC)")
    p.add_argument("--kakao-test", action="store_true", help="카카오톡 테스트 메시지 보내기")
    args = p.parse_args()
    load_dotenv()

    if args.sec_setup:
        return setup_sec()
    if args.kakao_setup or args.kakao_reset:
        return setup_kakao(reset=args.kakao_reset)
    if args.kakao_test:
        key = os.environ.get("KAKAO_REST_KEY", "").strip()
        if not key or not Kakao.linked():
            print("카카오톡이 아직 연결되지 않았어요. `radar kakao` 로 연결하세요.")
            return 1
        try:
            Kakao(key, os.environ.get("KAKAO_CLIENT_SECRET", "").strip()).send(
                "🔔 테스트 알림\n카카오톡 연결이 잘 되어 있어요!", dashboard_url(os.environ.get("GITHUB_REPO", "")))
        except Exception as e:  # noqa: BLE001
            print(f"❌ {e}")
            return 1
        print("✅ 카카오톡 '나와의 채팅'으로 테스트 메시지를 보냈어요.")
        return 0

    if args.test_discord:
        webhook = os.environ.get("DISCORD_WEBHOOK_URL", "").strip()
        if not webhook:
            print("DISCORD_WEBHOOK_URL 이 설정되지 않았어요.")
            return 1
        try:
            send_embeds(webhook, load_json(CONFIG_PATH, {}) or {},
                        [system_embed("🔔 테스트 알림", "디스코드 연결이 잘 되었어요!")])
        except Exception as e:  # noqa: BLE001
            print(f"❌ {e}")
            return 1
        print("✅ 디스코드로 테스트 메시지를 보냈어요.")
        return 0
    if args.setup_github:
        return setup_github()
    if args.loop:
        return run_loop(args)
    Radar(args).tick()
    return 0


if __name__ == "__main__":
    sys.exit(main())
