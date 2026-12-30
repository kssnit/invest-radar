"""대시보드의 '봇 알림에도 반영'이 만든 GitHub 이슈를 읽어 config.json 의 보유 여부·평단가를 고쳐요.

- .github/workflows/own.yml 이 저장소 주인이 연 '[내 종목]' 이슈에서만 실행해요.
- 이슈 본문의 ```json 칸만 읽고, 정해 둔 칸(종목코드·보유·평단가·이름·종류) 말고는 받지 않아요.
- 결과 문장은 RESULT_PATH 파일에 적고, 고친 게 없거나 내용이 잘못됐으면 config.json 을 건드리지 않아요.
"""
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
sys.path.insert(0, ROOT)
import monitor  # noqa: E402

CODE = re.compile(r"^(?:[0-9A-Z]{6}|[A-Z][A-Z0-9]{0,7}(?:\.[A-Z]{1,2})?|\d{4,6}\.(?:HK|SS|SZ))$")
MAX = 60


class Bad(Exception):
    pass


def read(body):
    m = re.search(r"```json\s*(.+?)```", body or "", re.S)
    if not m:
        raise Bad("이슈 본문에서 변경 내용(json 칸)을 찾지 못했어요.")
    try:
        rows = json.loads(m.group(1))
    except json.JSONDecodeError as e:
        raise Bad(f"변경 내용의 형식이 잘못됐어요: {e}")
    if not isinstance(rows, list) or not 0 < len(rows) <= MAX:
        raise Bad(f"변경은 1~{MAX}개까지 받을 수 있어요.")
    out = []
    for r in rows:
        if not isinstance(r, dict) or set(r) - {"code", "held", "buy", "name", "type"}:
            raise Bad("모르는 칸이 들어 있어요.")
        code, buy = r.get("code"), r.get("buy")
        if not isinstance(code, str) or not CODE.match(code):
            raise Bad("종목코드가 잘못됐어요.")
        if "held" in r and not isinstance(r["held"], bool):
            raise Bad(f"{code}: 보유 값은 true 나 false 여야 해요.")
        if buy is not None and (isinstance(buy, bool) or not isinstance(buy, (int, float)) or not 0 <= buy < 1e10):
            raise Bad(f"{code}: 평단가는 0보다 큰 숫자여야 해요.")
        name = r.get("name")
        if name is not None and (not isinstance(name, str) or not 0 < len(name.strip()) <= 40 or re.search(r"[\x00-\x1f<>`@\[\]]", name)):
            raise Bad(f"{code}: 이름이 잘못됐어요.")
        if r.get("type") not in (None, "stock", "etf", "us", "cn"):
            raise Bad(f"{code}: 종류가 잘못됐어요.")
        out.append(r)
    return out


def apply(text, rows):
    """config.json 원문에서 바뀐 종목 줄만 고쳐요 (나머지 글자는 그대로)"""
    cfg = json.loads(text)
    before = json.loads(text)
    comps = cfg["dart"]["companies"]
    by = {c["stock_code"]: c for c in comps}
    lines = text.split("\n")

    def where(code):
        hit = [i for i, l in enumerate(lines) if f'"stock_code": "{code}"' in l and l.strip().startswith("{") and l.rstrip().rstrip(",").endswith("}")]
        if len(hit) != 1:
            raise Bad(f"{code}: config.json 에서 그 종목 줄을 찾지 못했어요.")
        return hit[0]
    for r in rows:
        code, c = r["code"], by.get(r["code"])
        if c is None:
            if not r.get("name"):
                raise Bad(f"{code}: 새 종목인데 이름이 없어요.")
            c = {"name": r["name"].strip(), "stock_code": code}
            if r.get("type") not in (None, "stock"):
                c["type"] = r["type"]
            c["held"] = r.get("held", True)
            i = where(comps[-1]["stock_code"])
            indent = lines[i][:len(lines[i]) - len(lines[i].lstrip())]
            lines[i] = lines[i].rstrip().rstrip(",") + ","
            lines.insert(i + 1, indent + "{}")
            comps.append(c)
            by[code] = c
            at = i + 1
        else:
            at = where(code)
            if "held" in r:
                c["held"] = r["held"]
        if r.get("buy") is not None:
            b = r["buy"]
            if b:
                c["buy_price"] = int(b) if float(b).is_integer() else b
            else:
                c.pop("buy_price", None)
        l = lines[at]
        lines[at] = l[:len(l) - len(l.lstrip())] + json.dumps(c, ensure_ascii=False) + ("," if comps[-1] is not c else "")
    new = "\n".join(lines)
    got = json.loads(new)
    if got != cfg:
        raise Bad("고친 결과가 맞지 않아 멈췄어요.")
    err = monitor.validate_config(got)
    if err:
        raise Bad(err)
    return new, monitor.config_diff(before, got)


def main():
    path, res = os.path.join(ROOT, "config.json"), os.environ.get("RESULT_PATH", "own_result.txt")
    try:
        with open(path, encoding="utf-8") as f:
            text = f.read()
        new, diff = apply(text, read(os.environ.get("ISSUE_BODY", "")))
        if new != text:
            with open(path, "w", encoding="utf-8") as f:
                f.write(new)
        msg = ("봇 설정에 반영했어요. 휴대폰 봇은 10분 안에 새 설정을 읽어요.\n\n" + "\n".join("- " + x for x in diff)) if diff else "이미 같은 내용이라 바꾼 것이 없어요."
        code = 0
    except (Bad, KeyError, ValueError) as e:
        msg, code = f"반영하지 못했어요. 설정은 그대로예요.\n\n{e}", 1
    with open(res, "w", encoding="utf-8") as f:
        f.write(msg + "\n")
    print(msg)
    return code


if __name__ == "__main__":
    sys.exit(main())
