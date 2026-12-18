// 투자 레이더 실시간 중계 (Cloudflare Worker, 무료 플랜으로 충분해요)
//
// 대시보드(kssnit.github.io)가 브라우저에서 바로 받을 수 없는 네이버 시세(미국 주식·지수, 환율, 원자재)를
// 대신 받아 전해 줘요. 한 번 부를 때 주소 여러 개(최대 12개)를 묶어서 받아요.
//   GET https://<이름>.<계정>.workers.dev/?u=<네이버 주소>&u=<네이버 주소>...
//
// 안전장치
// - 네이버 증권 주소만 받아요 (다른 사이트는 거절).
// - 내 대시보드에서 부를 때만 응답해요 (ALLOW_ORIGINS).
// - 같은 주소는 3초 동안 Cloudflare 가 모아서 한 번만 네이버에 물어봐요.

const ALLOW_ORIGINS = ["https://kssnit.github.io"];
const ALLOW_HOSTS = ["polling.finance.naver.com", "m.stock.naver.com", "api.stock.naver.com"];
const MAX_URLS = 12;
const UA = "Mozilla/5.0 (Linux; Android 13; SM-G981N) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/126.0.0.0 Mobile Safari/537.36";

export default {
  async fetch(req) {
    const origin = req.headers.get("Origin") || "";
    const ok = ALLOW_ORIGINS.includes(origin);
    const cors = {
      "Access-Control-Allow-Origin": ok ? origin : ALLOW_ORIGINS[0],
      "Access-Control-Allow-Methods": "GET, OPTIONS",
      "Access-Control-Max-Age": "86400",
      "Vary": "Origin",
      "Cache-Control": "no-store",
    };
    if (req.method === "OPTIONS") return new Response(null, { status: 204, headers: cors });
    const url = new URL(req.url);
    const list = url.searchParams.getAll("u").slice(0, MAX_URLS);
    if (!list.length) {
      // 주소창에서 열어 보면 동작 확인용 문구가 나와요
      return new Response("투자 레이더 실시간 중계가 동작 중이에요.", { headers: { ...cors, "Content-Type": "text/plain; charset=utf-8" } });
    }
    if (!ok) return new Response("forbidden", { status: 403, headers: cors });

    const results = await Promise.all(list.map(async (u) => {
      let target;
      try { target = new URL(u); } catch (e) { return { u, status: 400 }; }
      if (target.protocol !== "https:" || !ALLOW_HOSTS.includes(target.hostname)) return { u, status: 403 };
      try {
        const r = await fetch(target.toString(), {
          headers: { "User-Agent": UA, "Accept": "application/json, text/plain, */*", "Referer": "https://m.stock.naver.com/" },
          cf: { cacheTtl: 3, cacheEverything: true },
        });
        return { u, status: r.status, body: await r.text() };
      } catch (e) {
        return { u, status: 502, error: String(e) };
      }
    }));
    return new Response(JSON.stringify({ ok: true, t: Date.now(), results }), {
      headers: { ...cors, "Content-Type": "application/json; charset=utf-8" },
    });
  },
};
