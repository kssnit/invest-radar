// 투자 레이더 차트: 분·일·주·월봉, 메인 지표(가격 위에 겹쳐 보기)와 보조 지표(차트 아래 칸)를 골라 볼 수 있어요.
// 그리기는 TradingView Lightweight Charts(lwc.js, Apache 2.0)를 써요. 지표 값은 이 파일에서 직접 계산해요.
(function () {
  "use strict";
  var DAY = 86400, KST = 9 * 3600;
  var UP = "#ff5b68", DN = "#3d95ff", FLAT = "#8a9bb8";

  // ================================================================ 지표 계산 (배열 → 같은 길이의 배열, 아직 못 구하는 앞부분은 null)
  function nulls(n) { var a = []; for (var i = 0; i < n; i++) a.push(null); return a; }
  function sma(x, n) {
    var o = nulls(x.length), s = 0, k = 0;
    for (var i = 0; i < x.length; i++) {
      if (x[i] == null) { s = 0; k = 0; continue; }
      s += x[i]; k++;
      if (k > n) { s -= x[i - n]; k = n; }
      if (k === n) o[i] = s / n;
    }
    return o;
  }
  function ema(x, n) {   // 첫 값에서 시작 (국내 증권사 방식)
    var o = nulls(x.length), k = 2 / (n + 1), e = null;
    for (var i = 0; i < x.length; i++) { if (x[i] == null) continue; e = e == null ? x[i] : x[i] * k + e * (1 - k); o[i] = e; }
    return o;
  }
  function wilder(x, n) {   // 와일더 평균: 처음 n개 평균에서 시작
    var o = nulls(x.length), s = 0, k = 0, e = null;
    for (var i = 0; i < x.length; i++) {
      if (x[i] == null) continue;
      k++;
      if (k < n) s += x[i];
      else if (k === n) { e = (s + x[i]) / n; o[i] = e; }
      else { e = (e * (n - 1) + x[i]) / n; o[i] = e; }
    }
    return o;
  }
  function highest(x, n) { return x.map(function (_, i) { if (i < n - 1) return null; var m = -Infinity; for (var j = i - n + 1; j <= i; j++) m = Math.max(m, x[j]); return m; }); }
  function lowest(x, n) { return x.map(function (_, i) { if (i < n - 1) return null; var m = Infinity; for (var j = i - n + 1; j <= i; j++) m = Math.min(m, x[j]); return m; }); }
  function bands(c, n, k) {   // 볼린저밴드 (모집단 표준편차)
    var m = sma(c, n), up = nulls(c.length), dn = nulls(c.length);
    for (var i = n - 1; i < c.length; i++) {
      var s = 0; for (var j = i - n + 1; j <= i; j++) s += (c[j] - m[i]) * (c[j] - m[i]);
      s = Math.sqrt(s / n); up[i] = m[i] + k * s; dn[i] = m[i] - k * s;
    }
    return { mid: m, up: up, dn: dn };
  }
  function macd(c) {
    var a = ema(c, 12), b = ema(c, 26), line = c.map(function (_, i) { return i < 25 ? null : a[i] - b[i]; }), full = c.map(function (_, i) { return a[i] - b[i]; });
    var sg = ema(full, 9).map(function (v, i) { return i < 33 ? null : v; });
    return { line: line, sig: sg, hist: line.map(function (v, i) { return sg[i] == null ? null : v - sg[i]; }) };
  }
  function rsi(c, n) {
    var g = [null], l = [null];
    for (var i = 1; i < c.length; i++) { var d = c[i] - c[i - 1]; g.push(Math.max(d, 0)); l.push(Math.max(-d, 0)); }
    var a = wilder(g, n), b = wilder(l, n);
    return a.map(function (v, i) { return v == null ? null : b[i] === 0 ? (v > 0 ? 100 : 50) : 100 - 100 / (1 + v / b[i]); });
  }
  function stoch(h, l, c, n, k, d) {   // 슬로우 스토캐스틱
    var hh = highest(h, n), ll = lowest(l, n);
    var f = c.map(function (v, i) { return hh[i] == null ? null : hh[i] === ll[i] ? 50 : (v - ll[i]) / (hh[i] - ll[i]) * 100; });
    var K = sma(f, k); return { k: K, d: sma(K, d) };
  }
  function obv(c, v) { var s = 0; return c.map(function (x, i) { if (i) s += x > c[i - 1] ? v[i] : x < c[i - 1] ? -v[i] : 0; return s; }); }
  function cci(h, l, c, n) {
    var tp = c.map(function (x, i) { return (h[i] + l[i] + x) / 3; }), m = sma(tp, n);
    return tp.map(function (x, i) { if (m[i] == null) return null; var s = 0; for (var j = i - n + 1; j <= i; j++) s += Math.abs(tp[j] - m[i]); s /= n; return s ? (x - m[i]) / (0.015 * s) : 0; });
  }
  function dmi(h, l, c, n) {
    var tr = [null], pd = [null], md = [null];
    for (var i = 1; i < c.length; i++) {
      var u = h[i] - h[i - 1], d = l[i - 1] - l[i];
      pd.push(u > d && u > 0 ? u : 0); md.push(d > u && d > 0 ? d : 0);
      tr.push(Math.max(h[i] - l[i], Math.abs(h[i] - c[i - 1]), Math.abs(l[i] - c[i - 1])));
    }
    var a = wilder(tr, n), p = wilder(pd, n), m = wilder(md, n);
    var P = a.map(function (x, i) { return x == null ? null : x ? p[i] / x * 100 : 0; }), M = a.map(function (x, i) { return x == null ? null : x ? m[i] / x * 100 : 0; });
    var dx = P.map(function (x, i) { return x == null ? null : x + M[i] ? Math.abs(x - M[i]) / (x + M[i]) * 100 : 0; });
    return { p: P, m: M, adx: wilder(dx, n) };
  }
  function mfi(h, l, c, v, n) {
    var tp = c.map(function (x, i) { return (h[i] + l[i] + x) / 3; });
    return tp.map(function (_, i) {
      if (i < n) return null;
      var p = 0, m = 0;
      for (var j = i - n + 1; j <= i; j++) { var f = tp[j] * v[j]; if (tp[j] > tp[j - 1]) p += f; else if (tp[j] < tp[j - 1]) m += f; }
      return p + m ? p / (p + m) * 100 : 50;
    });
  }
  function ichimoku(h, l, c) {   // 전환 9 · 기준 26 · 선행 52, 26칸 앞으로
    function mid(n) { var a = highest(h, n), b = lowest(l, n); return a.map(function (x, i) { return x == null ? null : (x + b[i]) / 2; }); }
    var t = mid(9), k = mid(26), b52 = mid(52), n = c.length, A = nulls(n + 25), B = nulls(n + 25);
    for (var i = 0; i < n; i++) { if (t[i] != null && k[i] != null) A[i + 25] = (t[i] + k[i]) / 2; if (b52[i] != null) B[i + 25] = b52[i]; }
    return { conv: t, base: k, a: A, b: B, lag: c.map(function (_, i) { return i + 25 < n ? c[i + 25] : null; }) };
  }
  function psar(h, l, st, mx) {
    var n = h.length, o = nulls(n); if (n < 3) return o;
    var up = h[1] + l[1] >= h[0] + l[0], af = st, ep = up ? Math.max(h[0], h[1]) : Math.min(l[0], l[1]), s = up ? Math.min(l[0], l[1]) : Math.max(h[0], h[1]);
    o[1] = s;
    for (var i = 2; i < n; i++) {
      s = s + af * (ep - s);
      if (up) {
        s = Math.min(s, l[i - 1], l[i - 2]);
        if (l[i] <= s) { up = false; s = Math.max(ep, h[i - 1], h[i]); ep = l[i]; af = st; } else if (h[i] > ep) { ep = h[i]; af = Math.min(mx, af + st); }
      } else {
        s = Math.max(s, h[i - 1], h[i - 2]);
        if (h[i] >= s) { up = true; s = Math.min(ep, l[i - 1], l[i]); ep = h[i]; af = st; } else if (l[i] < ep) { ep = l[i]; af = Math.min(mx, af + st); }
      }
      o[i] = s;
    }
    return o;
  }
  function vwap(B) {   // 하루(한 장)마다 새로 시작
    var o = [], p = 0, v = 0, i;
    for (i = 0; i < B.length; i++) {
      if (!i || newSes(B, i)) { p = 0; v = 0; }
      p += (B[i].h + B[i].l + B[i].c) / 3 * B[i].v; v += B[i].v; o.push(v ? p / v : null);
    }
    return o;
  }
  function newSes(B, i) { return B[i].t - B[i - 1].t > 4 * 3600; }   // 점심 휴장(1~1.5시간)은 같은 장으로 봐요

  // ================================================================ 봉 만들기
  function agg(B, sec) {   // 1분봉 → n분봉 (장 시작 시각 기준으로 묶어요)
    var o = [], cur = null, s0 = 0, slot = -1;
    B.forEach(function (b, i) {
      if (!i || newSes(B, i)) { s0 = b.t - b.t % 1800; slot = -1; }   // 09:01 부터 시작해도 09:00 기준으로
      var k = Math.floor((b.t - s0) / sec);
      if (k !== slot || !cur) { slot = k; cur = { t: s0 + k * sec, o: b.o, h: b.h, l: b.l, c: b.c, v: b.v }; o.push(cur); }
      else { cur.h = Math.max(cur.h, b.h); cur.l = Math.min(cur.l, b.l); cur.c = b.c; cur.v += b.v; }
    });
    return o;
  }
  function weekKey(t) { return Math.floor((t / DAY + 3) / 7); }   // 월요일 시작
  function monthKey(t) { var d = new Date(t * 1000); return d.getUTCFullYear() * 12 + d.getUTCMonth(); }
  function group(B, key) {   // 일봉 → 주·월봉. 시각은 그 주·달의 첫 거래일
    var o = [], cur = null, kk = null;
    B.forEach(function (b) {
      var k = key(b.t);
      if (k !== kk) { kk = k; cur = { t: b.t, o: b.o, h: b.h, l: b.l, c: b.c, v: b.v, f: b.f }; o.push(cur); }
      else { cur.h = Math.max(cur.h, b.h); cur.l = Math.min(cur.l, b.l); cur.c = b.c; cur.v += b.v; cur.f = b.f != null ? b.f : cur.f; }
    });
    return o;
  }
  function ymd(n) { n = String(n); return Date.UTC(+n.slice(0, 4), +n.slice(4, 6) - 1, +n.slice(6, 8)) / 1000; }
  function num(v) { if (v == null || v === "") return null; var x = typeof v === "number" ? v : parseFloat(String(v).replace(/,/g, "")); return isNaN(x) ? null : x; }
  function rowsOf(o) { return Array.isArray(o) ? o : (o && (o.priceInfos || o.result || o.datas)) || []; }
  function naverDays(o) {
    var seen = {}, B = [];
    rowsOf(o).forEach(function (r) {
      var d = String(r.localDate || r.localDateTime || r.localTradedAt || "").replace(/\D/g, "").slice(0, 8), c = num(r.closePrice);
      if (d.length !== 8 || !(c > 0) || seen[d]) return;
      seen[d] = 1;
      var op = num(r.openPrice), h = num(r.highPrice), l = num(r.lowPrice);
      if (!(op > 0)) op = c;   // 거래정지 등으로 시가가 0
      B.push({ t: ymd(d), o: op, h: Math.max(h > 0 ? h : c, op, c), l: Math.min(l > 0 ? l : c, op, c), c: c, v: num(r.accumulatedTradingVolume) || 0, f: num(r.foreignRetentionRate) });
    });
    return B.sort(function (a, b) { return a.t - b.t; });
  }
  function naverMins(o, toEpoch) {   // 분 시세. 시가·고가·저가가 없으면 종가로 만들고, 거래량이 하루 누적이면 1분치로 바꿔요
    var seen = {}, B = [];
    rowsOf(o).forEach(function (r) {
      var d = String(r.localDateTime || "").replace(/\D/g, ""), c = num(r.currentPrice); if (c == null) c = num(r.closePrice);
      if (d.length < 12 || !(c > 0)) return;
      var t = toEpoch(d); t -= t % 60;
      if (seen[t]) return; seen[t] = 1;
      B.push({ t: t, o: num(r.openPrice), h: num(r.highPrice), l: num(r.lowPrice), c: c, v: num(r.accumulatedTradingVolume) || 0 });
    });
    B.sort(function (a, b) { return a.t - b.t; });
    var a = 0, i, j;
    while (a < B.length) {
      for (i = a + 1; i < B.length && !newSes(B, i);) i++;
      var n = i - a, up = 0; for (j = a + 1; j < i; j++) if (B[j].v >= B[j - 1].v) up++;
      if (n >= 6 && up >= (n - 1) * 0.97 && B[i - 1].v > B[a].v) for (j = i - 1; j > a; j--) B[j].v = Math.max(0, B[j].v - B[j - 1].v);
      // 고가·저가가 '그날의 고가·저가'로 오면(하루 내내 벌어지기만 하면) 1분봉 값이 아니니 쓰지 않아요
      var wide = 0; for (j = a + 1; j < i; j++) if (B[j].h != null && B[j].h >= B[j - 1].h && B[j].l <= B[j - 1].l) wide++;
      var dayHL = n >= 6 && wide >= (n - 1) * 0.97;
      for (j = a; j < i; j++) {
        var b = B[j], pc = j > a ? B[j - 1].c : null, op = !dayHL && b.o > 0 ? b.o : pc != null ? pc : b.c;
        b.o = op; b.h = Math.max(!dayHL && b.h > 0 ? b.h : b.c, op, b.c); b.l = Math.min(!dayHL && b.l > 0 ? b.l : b.c, op, b.c);
      }
      a = i;
    }
    return B;
  }
  function emRows(d, klt) {   // 동방재부: 시각은 베이징 시간(UTC+8), 분봉은 '끝나는 시각'이라 시작 시각으로 바꿔요
    var B = [];
    ((d && d.data && d.data.klines) || []).forEach(function (s) {
      var a = s.split(","), day = klt > 100, t = day ? ymd(a[0].replace(/-/g, "")) : Date.parse(a[0].replace(" ", "T") + ":00+08:00") / 1000 - klt * 60;
      var o = +a[1], c = +a[2], h = +a[3], l = +a[4];
      if (!(c > 0) || !(o > 0) || !(l > 0)) return;
      B.push({ t: t, o: o, h: Math.max(h, o, c), l: Math.min(l, o, c), c: c, v: +a[5] || 0 });
    });
    return B;
  }

  function emTrend(d) {   // 동방재부 당일(최대 5일) 1분 시세 "시각,시,종,고,저,거래량…". 장 시작 정각의 첫 줄은 시초가라 다음 봉에 합쳐요
    var B = [], pv = null, pend = null;
    ((d && d.data && d.data.trends) || []).forEach(function (s) {
      var a = s.split(","), lab = Date.parse(a[0].replace(" ", "T") + ":00+08:00") / 1000, c = +a[2]; if (!(c > 0) || !lab) return;
      var first = pv == null || lab - pv > 1800, o = +a[1] > 0 ? +a[1] : first || !B.length ? c : B[B.length - 1].c;
      var x = { t: lab - 60, o: o, h: Math.max(+a[3] || c, o, c), l: Math.min(+a[4] || c, o, c), c: c, v: +a[5] || 0 };
      pv = lab;
      if (first && lab % 1800 === 0) { pend = x; return; }
      if (pend) { x.o = pend.o; x.h = Math.max(x.h, pend.h); x.l = Math.min(x.l, pend.l); x.v += pend.v; pend = null; }
      B.push(x);
    });
    return B;
  }

  function krReg(B) {   // 국내 1분봉에서 정규장(09:00~15:30)만. 15:40부터 오는 시간외 거래는 빼고, 15:31~39 마감 값은 15:30 봉에 합쳐요
    var out = [];
    B.forEach(function (x) {
      var m = Math.floor((x.t + 9 * 3600) % 86400 / 60), L = out[out.length - 1];
      if (m >= 540 && m <= 930) { out.push(x); return; }
      if (m > 930 && m < 940 && L && x.t - L.t < 1800) { L.c = x.c; L.h = Math.max(L.h, x.h); L.l = Math.min(L.l, x.l); L.v += x.v; }
    });
    return out;
  }

  // ================================================================ 지표 목록
  var MAS = [[5, "#f2c14e"], [20, "#ff7ac2"], [60, "#34c77b"], [120, "#b48bff"], [240, "#9fb3d6"]];
  var MAIN = [
    ["ma", "이동평균선", "일정 기간 산 사람들의 평균값. 20일선 위면 단기 흐름이, 60·120일선 위면 큰 흐름이 살아 있다고 봐요."],
    ["bb", "볼린저밴드 (20, 2)", "평소 움직이는 폭. 띠가 좁아지면 곧 크게 움직일 수 있고, 위·아래 선에 닿으면 평소보다 많이 움직인 상태예요."],
    ["ichi", "일목균형표 (9, 26, 52)", "구름대 위면 강세, 아래면 약세, 안이면 방향을 정하는 중으로 봐요. 구름이 두꺼울수록 뚫기 어려워요."],
    ["vp", "매물대", "보이는 기간에 거래가 많았던 가격대. 위에 있으면 팔려는 사람이, 아래에 있으면 받쳐 주는 사람이 많은 자리예요."],
    ["lv", "지지·저항선", "가까운 최고·최저가와 평균선 가운데, 지금 값에서 가장 가까운 위·아래 가격이에요."],
    ["env", "엔벨로프 (20, 10%)", "20봉 평균에서 위아래 10% 떨어진 선. 평균에서 얼마나 멀어졌는지 한눈에 봐요."],
    ["sar", "파라볼릭 SAR", "점이 가격 아래에 있으면 상승, 위로 옮겨 가면 추세가 꺾였다는 신호로 봐요."],
    ["vwap", "VWAP", "그날 거래된 값의 평균(거래량 반영). 당일 산 사람들의 평균 단가라 기관이 기준으로 삼아요. 당일·분봉에서만 보여요."],
    ["buy", "내 평단가", "내가 산 평균 가격을 선으로 보여줘요. 위의 보유 칸에 평단가를 적은 종목에서만 켤 수 있어요."]
  ];
  var SUBS = [
    ["vol", "거래량", "가격이 움직일 때 거래량이 함께 늘었는지 봐요. 노란 선은 20봉 평균이에요."],
    ["macd", "MACD (12, 26, 9)", "단기 평균과 장기 평균의 차이. 막대가 0 위로 올라오면 오르는 힘이 붙는 중이에요."],
    ["rsi", "RSI (14)", "최근 오른 힘의 비율. 70을 넘으면 과열, 30 아래면 많이 빠진 상태로 봐요."],
    ["sto", "스토캐스틱 (14, 3, 3)", "최근 14봉 범위에서 지금 가격의 위치. 80 위는 과열, 20 아래는 침체로 봐요."],
    ["obv", "OBV", "오른 날 거래량은 더하고 내린 날은 뺀 값. 가격보다 먼저 꺾이면 사고파는 힘이 바뀌는지 살펴봐요."],
    ["dmi", "DMI · ADX (14)", "+DI가 −DI 위면 상승 쪽. ADX가 25를 넘으면 방향이 뚜렷한 추세로 봐요."],
    ["mfi", "MFI (14)", "거래량까지 넣은 RSI. 80 위는 돈이 몰린 상태, 20 아래는 빠져나간 상태로 봐요."],
    ["cci", "CCI (20)", "평균에서 벗어난 정도. +100을 넘으면 강한 상승, −100 아래면 강한 하락으로 봐요."],
    ["dis", "이격도 (20)", "20봉 평균을 100으로 봤을 때 지금 가격. 100에서 멀수록 평균으로 돌아오려는 힘이 커져요."],
    ["fr", "외국인 보유율", "외국인이 가진 주식 비율. 꾸준히 늘면 큰손이 사 모으는 중이에요. 국내 종목 일·주·월봉에서만 보여요."]
  ];
  var PRESETS = [
    ["기본", { main: { ma: 1, buy: 1 }, mas: [5, 20, 60, 120], sub: { vol: 1 } }],
    ["추세 보기", { main: { ma: 1, ichi: 1, buy: 1 }, mas: [20, 60, 120], sub: { vol: 1, macd: 1, dmi: 1 } }],
    ["과열·눌림 보기", { main: { ma: 1, bb: 1, buy: 1 }, mas: [20], sub: { vol: 1, rsi: 1, sto: 1 } }],
    ["수급 보기", { main: { ma: 1, vp: 1, lv: 1, buy: 1 }, mas: [20, 60], sub: { vol: 1, obv: 1, fr: 1 } }]
  ];
  // [이름, 저장값, 몇 달] (0 = 전체)
  var SPANS = { D: [["3개월", 63, 3], ["6개월", 126, 6], ["1년", 250, 12], ["3년", 750, 36]], W: [["1년", 52, 12], ["3년", 156, 36], ["5년", 260, 60], ["전체", 0, 0]], M: [["3년", 36, 36], ["5년", 60, 60], ["10년", 120, 120], ["전체", 0, 0]] };
  var MINS = [1, 3, 5, 10, 15, 30, 60];
  var DEF = { unit: "1d", intra: "1d", min: 5, spanD: 126, spanW: 156, spanM: 120, type: "candle", type1: "line", bars: { main: { ma: 1, buy: 1 }, mas: [5, 20, 60, 120], sub: { vol: 1 } }, day: { main: { buy: 1 }, mas: [5, 20], sub: { vol: 1 } } };

  // ================================================================ 화면
  // X: index.html 이 넘겨주는 도구 {relay, relayOk, jsonp, emSecid, mkt, isCn, digits, fmt, esc, ses, isOpen, prevClose, levels, days, intra, toEpoch, chartFile, big}
  function create(root, X) {
    var S = loadSet(), E = null, chart = null, PH = [], B = [], G = null, raw = null, seq = 0, tries = 0, note = "", cache = {}, timer = 0, open = false, big = false, legendAt = null, P = {}, drawKey = "", LV = null, VB = {}, buy0 = 0;
    root.innerHTML = '<div class="cbar"><div class="cseg" role="group" aria-label="봉 종류">' +
      [["m", "분"], ["D", "일"], ["W", "주"], ["M", "월"]].map(function (u) { return '<button type="button" data-cu="' + u[0] + '">' + u[1] + "</button>"; }).join("") + '</div><div class="cspan" id="cspan"></div><div class="cact">' +
      '<div class="cseg" role="group" aria-label="차트 모양"><button type="button" data-ct="candle">캔들</button><button type="button" data-ct="line">선</button></div>' +
      '<button type="button" class="cbtn" data-ci aria-expanded="false">지표 <b></b></button><button type="button" class="cbtn" data-cz aria-pressed="false">크게</button></div></div><div class="cnow" hidden></div>' +
      '<div class="cwrap"><div class="cbox"></div><div class="cleg"></div><div class="cmsg" hidden></div></div><div class="cfoot"></div><div class="cind" hidden></div>';
    var box = root.querySelector(".cbox"), wrap = root.querySelector(".cwrap"), leg = root.querySelector(".cleg"), msg = root.querySelector(".cmsg"), foot = root.querySelector(".cfoot"), ind = root.querySelector(".cind"), spanEl = root.querySelector(".cspan"), nowEl = root.querySelector(".cnow");

    function loadSet() {
      var o = JSON.parse(JSON.stringify(DEF));
      try { var s = JSON.parse(localStorage.getItem("radar-chart") || "null"); if (s) Object.keys(DEF).forEach(function (k) { if (s[k] != null) o[k] = s[k]; }); } catch (e) { /* 저장본이 없으면 기본값 */ }
      return o;
    }
    function save() { try { localStorage.setItem("radar-chart", JSON.stringify(S)); } catch (e) { /* 무시 */ } }
    function I() { return S.unit === "1d" ? S.day : S.bars; }   // 고른 지표: 1일 차트와 봉차트를 따로 기억해요
    function U() {   // 실제로 그릴 지표. 종가만 있을 때는 종가로 계산되는 것만 그려요
      var i = I(), m = {}, b = {}; if (!(raw && raw.lite)) return i;
      ["ma", "bb", "env", "buy"].forEach(function (k) { if (i.main[k]) m[k] = 1; });
      ["macd", "rsi", "dis"].forEach(function (k) { if (i.sub[k]) b[k] = 1; });
      return { main: m, mas: i.mas, sub: b };
    }
    function needBar(k) { return !!(raw && raw.lite) && ["ma", "bb", "env", "buy", "macd", "rsi", "dis"].indexOf(k) < 0; }
    function byTime() { return S.unit === "1d" || S.unit === "D" && !!(raw && raw.lite); }   // 빈 날까지 자리를 잡아 둔 차트는 봉 번호 대신 시각으로 자리를 찾아요
    function intraday() { return S.unit === "1d" || S.unit === "m"; }
    function kind() { return raw && raw.lite ? "line" : S.unit === "1d" ? S.type1 : S.type; }
    function step() { return S.unit === "m" ? S.min * 60 : kind() === "candle" ? 300 : 60; }
    function say(t) { msg.hidden = !t; msg.innerHTML = t || ""; }

    // ---------- 자료 받기: 국내는 네이버(중계 서버), 해외는 네이버 또는 동방재부, 다 안 되면 봇이 올린 값
    function emUrl(sec, klt, n) { return "https://push2his.eastmoney.com/api/qt/stock/kline/get?fields1=f1,f2,f3,f4,f5,f6&fields2=f51,f52,f53,f54,f55,f56,f57&fqt=1&end=20500101&secid=" + sec + "&klt=" + klt + "&lmt=" + n; }
    var noFile = false;             // 봇이 아직 봉 자료를 안 올려요 (옛 버전)
    var EM_DOWN = { k: 0, t: 0 };   // 동방재부는 자주 부르면 한동안 연결을 끊어요 → 끊기면 잠시 다른 곳만 써요
    function emAsk(e, way, url, parse, rest) {
      if (Date.now() < EM_DOWN[way]) return Promise.reject(new Error("쉬는 중"));
      var list = X.emSecid(e), i = 0;
      function next() {
        if (i >= list.length) return Promise.reject(new Error("없음"));
        var s = list[i++];
        return X.jsonp(url(s), "cb", 9000).then(function (d) {
          var r = parse(d); if (!r.length) return next();
          if (list.length > 1) X.emHit(e, s);
          return { b: r, src: "동방재부", pk: num(d.data.preClose || d.data.preKPrice) };
        }, function (x) { EM_DOWN[way] = Date.now() + rest; throw x; });
      }
      return next();
    }
    function em(e, klt, n) { return emAsk(e, "k", function (s) { return emUrl(s, klt, n); }, function (d) { return emRows(d, klt); }, 600000); }
    function trend(e, nd) {   // 1분 시세: 하루 또는 닷새
      return emAsk(e, "t", function (s) { return "https://push2his.eastmoney.com/api/qt/stock/trends2/get?fields1=f1,f2,f3,f4,f5,f6,f7,f8&fields2=f51,f52,f53,f54,f55,f56,f57,f58&iscr=0&iscca=0&secid=" + s + "&ndays=" + nd; }, emTrend, 90000).then(function (r) { r.m1 = true; return r; });
    }
    function nv(e, want) {   // want: day | week | month | minute
      var kr = X.mkt(e) === "kr", idx = e.kind === "kr_index" || e.kind === "world_index", base = X.api + "/chart/" + (kr ? "domestic/" : "foreign/") + (idx ? "index/" : "item/") + encodeURIComponent(kr ? e.code || e.symbol : e.rc || e.code || e.symbol) + "/";
      if (e.kind === "marketindex") return Promise.reject(new Error("없음"));
      function range(days) { var f = function (ms) { return new Date(ms + KST * 1000).toISOString().slice(0, 10).replace(/-/g, ""); }; return "?startDateTime=" + f(Date.now() - days * 86400000) + "0000&endDateTime=" + f(Date.now() + 86400000) + "2359"; }
      var us = want === "minute" ? (kr ? [base + "minute" + range(9), base + "minute?count=500"] : [base.slice(0, -1) + "?periodType=day"]) :
        want === "day" ? [base + "day" + range(1500), base + "day" + range(380)] : [base + want + range(want === "week" ? 3650 : 9000)];
      return X.relay(us).then(function (r) {
        var best = [];
        r.forEach(function (o) { var b = o ? want === "minute" ? naverMins(o, function (d) { return X.toEpoch(d, e); }) : naverDays(o) : []; if (b.length > best.length) best = b; });
        if (kr && want === "minute") best = krReg(best);
        if (best.length < 2) throw new Error("없음");
        return { b: best, src: "네이버 증권" };
      });
    }
    function kgDays(e) {   // 국내 금: 네이버가 일별 종가만 줘요 (60일씩 12쪽 = 세 해쯤)
      var us = []; for (var i = 1; i <= 12; i++) us.push("https://m.stock.naver.com/front-api/marketIndex/prices?category=metals&reutersCode=" + e.symbol + "&page=" + i + "&pageSize=60");
      return X.relay(us).then(function (r) {
        var seen = {}, b = [];
        r.forEach(function (o) { if (o) naverDays(o).forEach(function (x) { if (!seen[x.t]) { seen[x.t] = 1; b.push({ t: x.t, o: x.c, h: x.c, l: x.c, c: x.c, v: 0 }); } }); });
        b.sort(function (a, c) { return a.t - c.t; });
        if (b.length < 20) throw new Error("없음");
        return { b: b, src: "네이버 증권", lite: true, dense: b[0].t };
      });
    }
    function bot(e, want) {   // 봇이 올린 차트 파일: 중계 서버가 막힌 곳에서도 봉차트를 볼 수 있어요
      return X.chartFile().then(function (f) { noFile = false; return f; }, function (x) { noFile = true; throw x; }).then(function (f) {
        var r = f && f.c && f.c[e.kind + ":" + (e.code || e.symbol)], a = r && r[want === "minute" ? "m" : "d"];
        if (!a || a.length < 2) throw new Error("없음");
        var t = 0, reg = want === "minute" && X.mkt(e) === "kr" ? krReg : function (b) { return b; };
        return { b: reg(a.map(function (x) { t = want === "minute" ? t + x[0] * 60 : ymd(x[0]); return { t: t, o: x[1], h: x[2], l: x[3], c: x[4], v: x[5], f: x[6] }; })), src: "휴대폰 봇", at: f.at };
      });
    }
    function denseAt(p) { var b = p.map(function (x) { return { t: Math.floor(x.t / 1000) }; }); return b[denseIdx(b)].t; }
    function lite(e, want) {   // 마지막 수단: 봇이 보낸 종가만 (선 차트)
      var p = want === "minute" ? X.intra(e) : X.days(e);
      if (want === "minute" && e.ses && e.kind !== "marketindex") {   // 마감 뒤에 처음 받은 값은 종가로 보고 마감 시각에 붙이고, 그 뒤 값은 빼요
        var end = e.ses[1] * 1000, aft = p.filter(function (x) { return x.t > end + 59000; })[0];
        p = p.filter(function (x) { return x.t <= end + 59000; }); if (aft && p.length && p[p.length - 1].t < end) p.push({ t: end, v: aft.v });
      }
      if (p.length < 2) return Promise.reject(new Error("없음"));
      return Promise.resolve({ b: p.map(function (x) { var t = Math.floor(x.t / 1000); if (want === "minute") t -= t % 60; return { t: t, o: x.v, h: x.v, l: x.v, c: x.v, v: 0 }; }).filter(function (x, i, a) { return !i || x.t > a[i - 1].t; }), src: "휴대폰 봇", lite: true, dense: want === "minute" || !p.length ? 0 : denseAt(p) });
    }
    function chain(fs) { var f = fs.shift(); return f ? f().catch(function () { return chain(fs); }) : Promise.reject(new Error("자료 없음")); }
    function get(e, want, klt, nd) {
      return get0(e, want, klt, nd).then(function (r) {   // 코스피·코스닥 거래량은 '천 주' 단위로 와요 → 주로 바꿔요
        if (e.kind === "kr_index" && !r.lite && r.b.every(function (x) { return x.v < 1e7; })) r.b.forEach(function (x) { x.v *= 1000; });
        return r;
      });
    }
    function get0(e, want, klt, nd) {
      var kr = X.mkt(e) === "kr", ok = X.relayOk(), mi = want === "minute", K = { day: 101, week: 102, month: 103, minute: klt || 1 }[want];
      var N = function () { return nv(e, want); }, M = function () { return em(e, K, mi ? (K === 1 ? 1500 : 2500) : 1500); }, R = function () { return trend(e, nd || 5); }, T = function () { return bot(e, want); }, L = function () { return lite(e, want); };
      if (kr) return chain((ok ? [N] : []).concat(!X.emSecid(e).length ? [] : mi ? [R, M] : [M], [T], ok ? [] : [N], [L]));
      if (X.isKg(e)) return want === "week" || want === "month" ? Promise.reject(new Error("일봉으로")) : chain(mi ? [L] : [function () { return kgDays(e); }, L]);
      if (e.kind === "marketindex") return chain(mi ? [R, M, L] : [M, L]);
      if (mi) return chain((K === 1 ? [R] : [M, R]).concat(ok ? [N] : [], K === 1 ? [M] : [], [T, L]));
      return chain((ok ? [N] : []).concat([M, T, L]));
    }
    function fetchUnit(e, u) {   // u: 1d, m1..m60, D, W, M
      if (u === "1d") return Promise.all([cached(e, "raw1"), cached(e, "D").catch(function () { return null; })]).then(function (r) { return Object.assign({}, r[0], { day: r[1] }); });
      if (u === "D") return get(e, "day");
      if (u === "W" || u === "M") {   // 주·월봉은 바로 받고, 안 되면 일봉을 묶어서
        var fromDay = function () { return cached(e, "D").then(function (r) { return Object.assign({}, r, { b: group(r.b, u === "W" ? weekKey : monthKey) }); }); };
        var direct = function () { return get(e, u === "W" ? "week" : "month").then(function (r) { if (r.lite || r.src === "휴대폰 봇") throw new Error("일봉으로"); return r; }); };
        return chain(X.mkt(e) === "kr" && !X.relayOk() ? [fromDay] : [direct, fromDay]);
      }
      var n = +u.slice(1), kr = X.mkt(e) === "kr";
      if (kr || n === 1 || n === 3) return cached(e, kr ? "raw1" : "raw5").then(function (r) { return Object.assign({}, r, { b: n === 1 ? r.b : agg(r.b, n * 60) }); });
      return get(e, "minute", n === 10 ? 5 : n).then(function (r) { return Object.assign({}, r, { b: n === 10 || r.m1 || r.src !== "동방재부" ? agg(r.b, n * 60) : r.b }); });
    }
    function cached(e, u) {
      var k = e.symbol + "|" + u, c = cache[k], life = u === "D" || u === "W" || u === "M" ? 600000 : X.isOpen(e) ? 55000 : 600000;
      if (c && (c.p || Date.now() - c.at < life)) return c.p || Promise.resolve(c.r);
      c = cache[k] = { at: Date.now() };
      c.p = (u === "raw1" || u === "raw5" ? get(e, "minute", 1, u === "raw1" ? 1 : 5) : fetchUnit(e, u)).then(function (r) { c.r = r; c.p = null; if (u === "D" && !r.lite) X.gotDays(e, r.b); return r; }, function (x) { delete cache[k]; throw x; });
      return c.p;
    }

    // ---------- 봉 배열 정리
    function lastSession(b) {   // 마지막으로 열린 장만. 휴장일·주말에도 직전 장이 그대로 보여요
      if (E.kind === "marketindex") return b.filter(function (x) { return x.t > b[b.length - 1].t - 24 * 3600; });
      for (var i = b.length - 1; i > 0 && !newSes(b, i);) i--;
      return b.slice(Math.max(0, i));
    }
    function kd(t) { return Math.floor((t + KST) / DAY) * DAY; }
    function sesDay(b) {   // 이 장의 거래일 (미국은 밤에 시작해 한국 날짜로는 이틀에 걸쳐요 → 시작 시각에서 14시간을 빼면 현지 날짜)
      return X.mkt(E) === "us" ? Math.floor((b[0].t + KST - 14 * 3600) / DAY) * DAY : kd(b[0].t);
    }
    function qDay() { return X.mkt(E) === "us" ? Math.floor((E.time + KST - 14 * 3600) / DAY) * DAY : kd(E.time); }   // 지금 시세의 거래일
    function prevOf(r, b) {   // 전일 종가: 일봉에서 그 장 바로 앞 거래일 종가. 없으면 시세에 온 전일 종가
      var d = r.day && !r.day.lite && r.day.b, day = sesDay(b), i;
      if (E.time && X.prevClose(E) && E.kind !== "marketindex" && qDay() === day) return X.prevClose(E);   // 지금 시세가 이 장의 것이면 시세에 온 전일 종가(권리락 기준가 포함)
      if (E.kind !== "marketindex" && d) for (i = d.length - 1; i >= 0; i--) if (d[i].t < day) return day - d[i].t < 12 * DAY ? d[i].c : X.prevClose(E);
      return /^FX_/.test(E.symbol) && X.prevClose(E) || r.pk || X.prevClose(E) || b[0].o;
    }
    function volOk(b) {   // 오늘 거래량의 단위가 지난 봉과 같은지 (평균의 40배가 넘으면 단위가 다른 것으로 봐요)
      var a = b.slice(-21, -1), s = a.reduce(function (x, y) { return x + y.v; }, 0) / (a.length || 1);
      return !s || E.vol < s * 40;
    }
    function live(b) {   // 지금 시세를 마지막 봉에 반영 (새 분·새 날이면 봉을 하나 더 만들어요)
      if (!E || E.price == null || !b.length || !E.time) return b;
      var L = b[b.length - 1], p = E.price, u = S.unit, op = X.isOpen(E);
      if (intraday()) {
        if (!op || E.kind === "marketindex" && Date.now() / 1000 - E.time > 900) return b;
        var sec = step(), now = Math.floor(Date.now() / 1000), t = L.t + Math.floor((now - L.t) / sec) * sec;
        if (E.ses && now > E.ses[1]) return b;
        if (now - L.t > 3 * 3600) return b;
        if (t > L.t) { L = { t: t, o: p, h: p, l: p, c: p, v: 0, live: 1 }; b.push(L); } else { L.c = p; L.h = Math.max(L.h, p); L.l = Math.min(L.l, p); }
        if (E.vol && L.live && !raw.lite) { var vk = E.symbol + "|" + sec + "|" + t; if (VB.k !== vk) VB = { k: vk, v: VB.last && VB.sym === E.symbol ? VB.last : E.vol }; L.v = Math.max(0, E.vol - VB.v); }
        VB.last = E.vol; VB.sym = E.symbol;
        return b;
      }
      var day = qDay(), key = u === "W" ? weekKey : u === "M" ? monthKey : function (x) { return x; };
      if (new Date(day * 1000).getUTCDay() % 6 === 0 || day < L.t && key(day) !== key(L.t)) return b;
      if (key(day) === key(L.t)) {
        L.c = p; L.h = Math.max(L.h, p); L.l = Math.min(L.l, p);
        if (u === "D") { if (E.high) L.h = Math.max(E.high, p, L.o); if (E.low) L.l = Math.min(E.low, p, L.o); if (E.vol && !raw.lite && volOk(b)) L.v = E.vol; }
        else if (!raw.lite) { if (E.high) L.h = Math.max(L.h, E.high); if (E.low) L.l = Math.min(L.l, E.low); }
      } else if (op || E.kind !== "marketindex" || X.isKg(E)) { var o0 = E.open || E.prev || p; b.push(raw.lite ? { t: day, o: p, h: p, l: p, c: p, v: 0, live: 1 } : { t: day, o: o0, h: Math.max(E.high || p, p, o0), l: Math.min(E.low || p, p, o0), c: p, v: volOk(b) && E.vol || 0, live: 1 }); }
      return b;
    }
    function build() {
      var r = raw, b = r.b.map(function (x) { return Object.assign({}, x); });
      if (S.unit === "1d") { b = lastSession(b); if (step() > 60) b = agg(b, step()); }
      return live(b);
    }

    // ---------- 그리기
    var LW = window.LightweightCharts;
    function T(t) { return intraday() ? t + KST : t; }   // 라이브러리는 UTC 로 표시해서, 한국 시간이 보이도록 9시간을 더해요
    function hm(t) { return new Date(t * 1000).toISOString().slice(11, 16); }
    function md(t) { var d = new Date(t * 1000); return d.getUTCMonth() + 1 + "." + d.getUTCDate(); }
    function wd(t) { return "일월화수목금토"[new Date(t * 1000).getUTCDay()]; }
    function longT(t) { var d = new Date(t * 1000), y = d.getUTCFullYear() + "." + (d.getUTCMonth() + 1) + "." + d.getUTCDate(); return intraday() ? md(t) + "(" + wd(t) + ") " + hm(t) : S.unit === "M" ? d.getUTCFullYear() + "." + (d.getUTCMonth() + 1) : y + "(" + wd(t) + ")" + (S.unit === "W" ? " 주" : ""); }
    function pf(v) { if (!E) return ""; var d = X.digits(E); return X.fmt(v, d >= 2 && Math.abs(v) >= 10000 ? 0 : d); }
    function wdays(a, b) { var n = 0; for (var t = a + DAY; t <= b; t += DAY) if (new Date(t * 1000).getUTCDay() % 6) n++; return n; }
    function denseFrom() {   // 봇이 보낸 종가는 오래된 구간이 3~4일에 하나예요. 하루도 안 빠진 구간의 첫 봉 번호
      if (intraday()) return B.length;
      if (S.unit !== "D") { for (var k = 0; k < B.length; k++) if (B[k].t >= raw.dense) return k; return B.length; }
      return denseIdx(B);
    }
    function denseIdx(b) { for (var i = b.length - 1; i > 1; i--) if (wdays(b[i - 1].t, b[i].t) >= 3 && wdays(b[i - 2].t, b[i - 1].t) >= 3) return i; return 0; }
    function calc() {
      var c = [], h = [], l = [], v = [], m = U().main, s = U().sub, o = {};
      B.forEach(function (b) { c.push(b.c); h.push(b.h); l.push(b.l); v.push(b.v); });
      o.c = c; o.h = h; o.l = l; o.v = v;
      if (raw && raw.lite) {
        var ds = denseFrom(), q = c.slice(ds), pad = function (a) { return nulls(ds).concat(a); };
        if (m.ma) { o.ma = {}; U().mas.forEach(function (n) { o.ma[n] = pad(sma(q, n)); }); }
        if (m.bb) { var z = bands(q, 20, 2); o.bb = { mid: pad(z.mid), up: pad(z.up), dn: pad(z.dn) }; }
        if (m.env) o.env = pad(sma(q, 20));
        if (s.macd) { var y = macd(q); o.macd = { line: pad(y.line), sig: pad(y.sig), hist: pad(y.hist) }; }
        if (s.rsi) o.rsi = pad(rsi(q, 14));
        if (s.dis) { var w = sma(q, 20); o.dis = pad(q.map(function (x, i) { return w[i] == null ? null : x / w[i] * 100; })); }
        return o;
      }
      if (m.ma) { o.ma = {}; I().mas.forEach(function (n) { o.ma[n] = sma(c, n); }); }
      if (m.bb) o.bb = bands(c, 20, 2);
      if (m.env) { o.env = sma(c, 20); }
      if (m.ichi && S.unit !== "1d") o.ichi = ichimoku(h, l, c);
      if (m.sar) o.sar = psar(h, l, 0.02, 0.2);
      if (m.vwap && intraday()) o.vwap = vwap(B);
      if (s.vol) o.vma = sma(v, 20);
      if (s.macd) o.macd = macd(c);
      if (s.rsi) o.rsi = rsi(c, 14);
      if (s.sto) o.sto = stoch(h, l, c, 14, 3, 3);
      if (s.obv) o.obv = obv(c, v);
      if (s.dmi) o.dmi = dmi(h, l, c, 14);
      if (s.mfi) o.mfi = mfi(h, l, c, v, 14);
      if (s.cci) o.cci = cci(h, l, c, 20);
      if (s.dis) { var a = sma(c, 20); o.dis = c.map(function (x, i) { return a[i] == null ? null : x / a[i] * 100; }); }
      if (s.fr) o.fr = B.map(function (b) { return b.f != null ? b.f : null; });
      return o;
    }
    function subsOn() {   // 지금 봉 종류·자료에서 보여줄 수 있는 보조 지표
      var noVol = !B.some(function (b) { return b.v > 0; });
      return SUBS.filter(function (s) { return U().sub[s[0]] && !(noVol && (s[0] === "vol" || s[0] === "obv" || s[0] === "mfi")) && !(s[0] === "fr" && (intraday() || !B.some(function (b) { return b.f != null; }))); }).map(function (s) { return s[0]; });
    }
    function futureTimes(n) {   // 일목균형표 구름을 26칸 앞까지 그릴 자리
      var o = [], t = B[B.length - 1].t, gap = S.unit === "m" ? S.min * 60 : DAY, i = 0;
      while (o.length < n && i++ < 200) {
        if (S.unit === "W") t += 7 * DAY; else if (S.unit === "M") { var d = new Date(t * 1000); t = Date.UTC(d.getUTCFullYear(), d.getUTCMonth() + 1, 1) / 1000; } else t += gap;
        if (S.unit === "D" && new Date(t * 1000).getUTCDay() % 6 === 0) continue;
        o.push(t);
      }
      return o;
    }
    function pts(a, ts) { var o = []; for (var i = 0; i < a.length; i++) { var t = i < B.length ? T(B[i].t) : ts && ts[i - B.length] != null ? T(ts[i - B.length]) : null; if (t == null) break; o.push(a[i] == null ? { time: t } : { time: t, value: a[i] }); } return o; }
    function volCol(i) { var b = B[i], up = S.unit === "1d" && !i ? b.c - b.o : i ? b.c - B[i - 1].c : b.c - b.o; return up > 0 ? "rgba(255,91,104,.62)" : up < 0 ? "rgba(61,149,255,.62)" : "rgba(127,147,184,.6)"; }

    function height(nSub) {
      var w = wrap.clientWidth || 600, m = w < 560 ? 270 : 330, s = w < 560 ? 78 : 92;
      if (big) { var H = Math.max(320, window.innerHeight - wrap.getBoundingClientRect().top - 40); return [H, Math.max(56, Math.min(110, (H * 0.55) / Math.max(1, nSub)))]; }
      return [m + 26 + nSub * s, s];
    }
    function draw(keep) {
      if (!LW) { say("차트를 그리는 파일을 불러오지 못했어요. 새로고침해 주세요."); return; }
      var range = keep && chart ? chart.timeScale().getVisibleLogicalRange() : null, oldN = PH.n;
      if (chart) { chart.remove(); chart = null; }
      say(""); P = {}; PH = []; PH.unit = S.unit;
      B = build(); G = calc();
      var subs = subsOn(), hs = height(subs.length), k = kind(), d = X.digits(E), narrow = wrap.clientWidth < 560;
      box.style.height = hs[0] + "px";
      chart = LW.createChart(box, {
        autoSize: false, width: box.clientWidth, height: hs[0],
        layout: { background: { type: "solid", color: "transparent" }, textColor: "#8a9bb8", fontSize: 11, fontFamily: getComputedStyle(document.body).fontFamily, attributionLogo: false, panes: { separatorColor: "#1c2c49", separatorHoverColor: "rgba(110,168,255,.18)", enableResize: true } },
        grid: { vertLines: { color: "rgba(28,44,73,.55)" }, horzLines: { color: "rgba(28,44,73,.8)" } },
        crosshair: { mode: 0, vertLine: { color: "#9fb3d6", width: 1, style: 3, labelBackgroundColor: "#24406f" }, horzLine: { color: "#9fb3d6", width: 1, style: 3, labelBackgroundColor: "#24406f" } },
        rightPriceScale: { borderColor: "#1c2c49", minimumWidth: narrow ? 56 : 66, scaleMargins: { top: 0.16, bottom: 0.08 } },
        timeScale: { borderColor: "#1c2c49", timeVisible: intraday(), secondsVisible: false, rightOffset: S.unit === "1d" ? 0 : 3, minBarSpacing: 0.4, fixLeftEdge: true, fixRightEdge: false, lockVisibleTimeRangeOnResize: true,
          tickMarkFormatter: function (t, type) { var dt = new Date(t * 1000); return S.unit === "1d" ? hm(t) : type === 0 ? String(dt.getUTCFullYear()) : type === 1 ? dt.getUTCMonth() + 1 + "월" : type === 2 ? md(t) : hm(t); } },
        localization: { timeFormatter: longT },
        handleScroll: { mouseWheel: big, pressedMouseMove: true, horzTouchDrag: true, vertTouchDrag: false },
        handleScale: { mouseWheel: big, pinch: true, axisPressedMouseMove: { time: true, price: true }, axisDoubleClickReset: true },
        kineticScroll: { touch: true, mouse: false }
      });
      var fmtP = { type: "custom", minMove: d ? Math.pow(10, -d) : 1, formatter: pf }, quiet = { lastValueVisible: false, priceLineVisible: false, crosshairMarkerVisible: false };
      function line(pane, color, w, o) { return chart.addSeries(LW.LineSeries, Object.assign({ color: color, lineWidth: w || 1, priceFormat: fmtP }, quiet, o || {}), pane); }
      // 1일: 장이 끝나는 시각까지 자리를 잡아 둬요 (장중에는 오른쪽이 비어 있어요)
      if (S.unit === "1d" && E.ses && X.isOpen(E) && E.kind !== "marketindex") {
        var fr = [], e1 = Math.min(E.ses[1], B[0].t + 8 * 3600);
        for (var t = B[0].t; t <= e1; t += step()) fr.push({ time: T(t) });
        P.frame = line(0, "transparent"); P.frame.setData(fr); PH.full = fr.length;
      }
      if (S.unit === "D" && raw.lite) {   // 건너뛴 날도 자리를 비워 둬서 날짜 간격이 고르게 보여요
        PH.slots = []; for (var q = B[0].t; q <= B[B.length - 1].t; q += DAY) if (new Date(q * 1000).getUTCDay() % 6) PH.slots.push(q);
        P.frame = line(0, "transparent"); P.frame.setData(PH.slots.map(function (x) { return { time: x }; })); PH.full = PH.slots.length;
      }
      var prev = S.unit === "1d" ? prevOf(raw, B) : null; PH.prev = prev;
      if (k === "line") {
        if (prev) P.main = chart.addSeries(LW.BaselineSeries, { baseValue: { type: "price", price: prev }, topLineColor: UP, bottomLineColor: DN, topFillColor1: "rgba(255,91,104,.26)", topFillColor2: "rgba(255,91,104,.03)", bottomFillColor1: "rgba(61,149,255,.03)", bottomFillColor2: "rgba(61,149,255,.26)", lineWidth: 2, priceFormat: fmtP, priceLineVisible: false }, 0);
        else P.main = chart.addSeries(LW.AreaSeries, { lineColor: "#6ea8ff", topColor: "rgba(110,168,255,.28)", bottomColor: "rgba(110,168,255,.02)", lineWidth: 2, priceFormat: fmtP, priceLineVisible: false }, 0);
      } else P.main = chart.addSeries(LW.CandlestickSeries, { upColor: UP, downColor: DN, borderUpColor: UP, borderDownColor: DN, wickUpColor: UP, wickDownColor: DN, priceFormat: fmtP, priceLineStyle: 2, priceLineWidth: 1 }, 0);
      if (prev) P.main.applyOptions({ autoscaleInfoProvider: function (orig) { var r = orig(); if (r && r.priceRange) { r.priceRange.minValue = Math.min(r.priceRange.minValue, prev); r.priceRange.maxValue = Math.max(r.priceRange.maxValue, prev); } return r; } });
      if (prev) P.main.createPriceLine({ price: prev, color: "#7f93b8", lineWidth: 1, lineStyle: 2, axisLabelVisible: false, title: "" });
      if (I().main.buy && E.buy) P.main.createPriceLine({ price: E.buy, color: "#ffd166", lineWidth: 1, lineStyle: 0, axisLabelVisible: true, title: "내 평단가" });
      LV = I().main.lv && !raw.lite ? X.levels(E) : null;
      if (LV) [["up", "#ff9aa3"], ["dn", "#8fc2ff"]].forEach(function (x) { if (LV[x[0]]) P.main.createPriceLine({ price: LV[x[0]][0], color: x[1], lineWidth: 1, lineStyle: 1, axisLabelVisible: true, title: (x[0] === "up" ? "저항" : "지지") + (narrow ? "" : " " + LV[x[0]][1]) }); });
      if (G.ma) I().mas.forEach(function (n) { P["ma" + n] = line(0, maCol(n), n >= 60 ? 1.5 : 1.2); });
      if (G.bb) { P.bbU = line(0, "#7dd3c8"); P.bbM = line(0, "rgba(125,211,200,.6)", 1, { lineStyle: 2 }); P.bbD = line(0, "#7dd3c8"); }
      if (G.env) { P.envU = line(0, "#e0a96d", 1, { lineStyle: 2 }); P.envD = line(0, "#e0a96d", 1, { lineStyle: 2 }); }
      if (G.ichi) { P.icT = line(0, "#ff9f5a"); P.icK = line(0, "#5ad1ff"); P.icA = line(0, "rgba(255,91,104,.55)"); P.icB = line(0, "rgba(61,149,255,.55)"); P.icL = line(0, "rgba(159,179,214,.55)", 1, { lineStyle: 1 }); }
      if (G.vwap) P.vwap = line(0, "#ffb454", 1.6);
      if (G.sar) P.sar = line(0, "#d6e2f7", 1, { lineVisible: false, pointMarkersVisible: true, pointMarkersRadius: narrow ? 1.2 : 1.6 });
      // 보조 지표 칸
      PH.panes = subs;
      subs.forEach(function (id, i) {
        var p = i + 1, f0 = { priceFormat: { type: "custom", minMove: 0.01, formatter: function (v) { return X.fmt(v, Math.abs(v) >= 1000 ? 0 : id === "fr" ? 2 : 1); } } }, fv = { priceFormat: { type: "custom", minMove: 1, formatter: X.big } };
        function guide(s, a) { a.forEach(function (y) { s.createPriceLine({ price: y, color: "rgba(127,147,184,.55)", lineWidth: 1, lineStyle: 2, axisLabelVisible: false, title: "" }); }); }
        if (id === "vol") { P.vol = chart.addSeries(LW.HistogramSeries, Object.assign({ priceFormat: fv.priceFormat, base: 0, autoscaleInfoProvider: function (orig) { var r = orig(); if (r && r.priceRange && PH.vcap) r.priceRange.maxValue = Math.min(r.priceRange.maxValue, PH.vcap); return r; } }, quiet), p); P.vma = line(p, "#f2c14e", 1, fv); }
        if (id === "macd") { var f1 = { priceFormat: { type: "custom", minMove: 0.001, formatter: function (v) { return X.fmt(v, Math.abs(v) >= 100 ? 0 : 2); } } }; P.macdH = chart.addSeries(LW.HistogramSeries, Object.assign({}, quiet, f1), p); P.macdL = line(p, "#ffb454", 1.3, f1); P.macdS = line(p, "#8fb7ff", 1.3, f1); }
        if (id === "rsi") { P.rsi = line(p, "#c79bff", 1.5, f0); guide(P.rsi, [70, 30]); }
        if (id === "sto") { P.stoK = line(p, "#ffb454", 1.3, f0); P.stoD = line(p, "#8fb7ff", 1.3, f0); guide(P.stoK, [80, 20]); }
        if (id === "obv") P.obv = line(p, "#5ad1ff", 1.5, fv);
        if (id === "dmi") { P.dmiP = line(p, UP, 1.3, f0); P.dmiM = line(p, DN, 1.3, f0); P.adx = line(p, "#f2c14e", 1.5, f0); guide(P.adx, [25]); }
        if (id === "mfi") { P.mfi = line(p, "#7be0a8", 1.5, f0); guide(P.mfi, [80, 20]); }
        if (id === "cci") { P.cci = line(p, "#ff9f5a", 1.5, f0); guide(P.cci, [100, -100]); }
        if (id === "dis") { P.dis = line(p, "#f59ac0", 1.5, f0); guide(P.dis, [100]); }
        if (id === "fr") P.fr = line(p, "#7dd3c8", 1.6, f0);
      });
      var fixed = { rsi: [0, 100], sto: [0, 100], mfi: [0, 100] };
      chart.panes().forEach(function (pn, i) {
        if (!i) { pn.setStretchFactor(hs[0] - 26 - subs.length * hs[1]); return; }
        pn.setStretchFactor(hs[1]);
        var id = subs[i - 1], sc = chart.priceScale("right", i);
        sc.applyOptions({ scaleMargins: id === "vol" ? { top: 0.24, bottom: 0 } : { top: 0.26, bottom: 0.1 } });
        if (fixed[id]) (P[id] || P.stoK).applyOptions({ autoscaleInfoProvider: function () { return { priceRange: { minValue: fixed[id][0], maxValue: fixed[id][1] } }; } });
      });
      setAll();
      P.main.attachPrimitive(overlay());
      chart.subscribeCrosshairMove(function (p) { legendAt = p && p.time != null && p.point ? find(p.time) : null; legend(); });
      chart.timeScale().subscribeVisibleLogicalRangeChange(function () { legendPos(); });
      PH.n = B.length;
      if (range && oldN) { var df = B.length - oldN; chart.timeScale().setVisibleLogicalRange({ from: range.from + df, to: range.to + df }); }
      else resetView();
      legendAt = null; legend(); topGap(); requestAnimationFrame(function () { if (chart) { legendPos(); topGap(); } });
      bar(); footer();
    }
    function find(t) {   // 그 시각이거나 바로 앞인 봉 번호
      var a = 0, z = B.length - 1, m;
      while (a < z) { m = Math.ceil((a + z) / 2); if (T(B[m].t) <= t) a = m; else z = m - 1; }
      return a;
    }
    function vis() {   // 지금 화면에 보이는 봉 [처음, 끝]
      var ts = chart.timeScale(), r;
      if (byTime()) { r = ts.getVisibleRange(); return r ? [find(r.from), find(r.to)] : null; }
      r = ts.getVisibleLogicalRange(); return r ? [Math.max(0, Math.ceil(r.from)), Math.min(B.length - 1, Math.floor(r.to)), Math.ceil(r.to)] : null;
    }
    function topGap() {   // 왼쪽 위 값 줄이 봉을 가리지 않게 그 높이만큼 비워요
      var lh = leg.querySelector('.cl[data-p="0"]'), ph = chart.panes()[0].getHeight();
      if (lh && ph && legendAt == null) chart.priceScale("right", 0).applyOptions({ scaleMargins: { top: Math.min(0.45, (lh.offsetHeight + 22) / ph), bottom: 0.08 } });
    }
    function refOf(i) {   // 등락률의 기준: 1일은 전일 종가, 일봉의 오늘 봉은 시세에 온 공식 전일 종가, 그 밖에는 앞 봉 종가
      if (S.unit === "1d") return PH.prev;
      if (raw && raw.lite && S.unit === "D" && i && i < B.length - 1 && wdays(B[i - 1].t, B[i].t) >= 3) return null;   // 며칠을 건너뛴 종가라 하루 등락률이 아니에요
      if (S.unit === "D" && i === B.length - 1 && E.time && E.kind !== "marketindex" && qDay() === B[i].t && X.prevClose(E)) return X.prevClose(E);
      return i ? B[i - 1].c : null;
    }
    function tone() {   // 현재가 이름표 색: 전일(앞 봉)보다 오르면 빨강, 내리면 파랑
      var n = B.length, ref = n ? refOf(n - 1) : null, c = !ref || !n || B[n - 1].c === ref ? "#8a9bb8" : B[n - 1].c > ref ? UP : DN;
      if (PH.tone !== c) { PH.tone = c; P.main.applyOptions({ priceLineColor: c }); }
    }
    function volCap() {   // 분봉: 동시호가처럼 한 봉만 유난히 크면 그 막대 위를 잘라서 나머지가 보이게 해요
      PH.vcap = 0; if (!intraday() || B.length < 20) return;
      var v = B.map(function (x) { return x.v; }).sort(function (a, b) { return a - b; }), q = v[Math.floor(v.length * 0.96)], m = v[v.length - 1];
      if (q > 0 && m > q * 2.5) PH.vcap = q * 1.6;
    }
    function maCol(n) { for (var i = 0; i < MAS.length; i++) if (MAS[i][0] === n) return MAS[i][1]; return "#fff"; }
    function backTo(mo) { var d = new Date(B[B.length - 1].t * 1000); return Date.UTC(d.getUTCFullYear(), d.getUTCMonth() - mo, d.getUTCDate()) / 1000; }
    function spans() {   // 받은 자료가 앞 기간에서 이미 끝나면 그 뒤 단추는 눌러도 같은 그림이라 꺼 둬요
      var ready = B.length > 1 && PH.unit === S.unit;
      return SPANS[S.unit].map(function (x, i, a) { return { name: x[0], val: x[1], mo: x[2], ok: !i || !ready || B[0].t < backTo(a[i - 1][2]) - a[i - 1][2] * 4.5 * DAY }; });
    }
    function spanNow() { var L = spans(), k = 1; L.forEach(function (x, i) { if (x.val === S["span" + S.unit]) k = i; }); while (k > 0 && !L[k].ok) k--; return L[k]; }
    function resetView() {
      var ts = chart.timeScale(), n = B.length, k = 0;
      if (S.unit === "1d") { ts.setVisibleLogicalRange({ from: -0.5, to: Math.max(PH.full || 0, B.length) - 0.5 }); return; }
      if (S.unit === "m") k = wrap.clientWidth < 560 ? 80 : 150;
      else {
        var mo = spanNow().mo, a = PH.slots || B.map(function (b) { return b.t; }), f = 0; n = a.length;
        if (mo) { var t0 = backTo(mo); while (f < n - 1 && a[f] < t0) f++; }
        k = n - f;
      }
      if (!k || k >= n) k = n;
      ts.setVisibleLogicalRange({ from: n - k - 0.5, to: n + (G.ichi ? 26 : Math.max(1, k * 0.02)) });
    }
    function mainPt(i) { var b = B[i]; return kind() === "line" ? { time: T(b.t), value: b.c } : { time: T(b.t), open: b.o, high: b.h, low: b.l, close: b.c }; }
    function serOf() {   // [시리즈, 값 배열, 색 함수, 미래 시각]
      var o = [], ft = G.ichi ? futureTimes(25) : null;
      function add(k, a, c, f) { if (P[k] && a) o.push([P[k], a, c, f]); }
      if (G.ma) I().mas.forEach(function (n) { add("ma" + n, G.ma[n]); });
      if (G.bb) { add("bbU", G.bb.up); add("bbM", G.bb.mid); add("bbD", G.bb.dn); }
      if (G.env) { add("envU", G.env.map(function (x) { return x == null ? null : x * 1.1; })); add("envD", G.env.map(function (x) { return x == null ? null : x * 0.9; })); }
      if (G.ichi) { add("icT", G.ichi.conv); add("icK", G.ichi.base); add("icA", G.ichi.a, null, ft); add("icB", G.ichi.b, null, ft); add("icL", G.ichi.lag); }
      add("vwap", G.vwap); add("sar", G.sar);
      add("vol", G.v, volCol); add("vma", G.vma);
      if (G.macd) { add("macdH", G.macd.hist, function (i) { var v = G.macd.hist[i], p = G.macd.hist[i - 1]; return v >= 0 ? (p != null && v < p ? "rgba(255,91,104,.4)" : "rgba(255,91,104,.8)") : (p != null && v > p ? "rgba(61,149,255,.4)" : "rgba(61,149,255,.8)"); }); add("macdL", G.macd.line); add("macdS", G.macd.sig); }
      add("rsi", G.rsi); if (G.sto) { add("stoK", G.sto.k); add("stoD", G.sto.d); }
      add("obv", G.obv); if (G.dmi) { add("dmiP", G.dmi.p); add("dmiM", G.dmi.m); add("adx", G.dmi.adx); }
      add("mfi", G.mfi); add("cci", G.cci); add("dis", G.dis); add("fr", G.fr);
      return o;
    }
    function setAll() {
      volCap(); P.main.setData(B.map(function (_, i) { return mainPt(i); })); tone();
      serOf().forEach(function (s) { var d = pts(s[1], s[3]); if (s[2]) d.forEach(function (p, i) { if (p.value != null) p.color = s[2](i); }); s[0].setData(d); });
    }
    function tick() {   // 시세가 바뀔 때마다 마지막 봉과 지표 끝 값만 고쳐요
      if (!chart || !raw || !E) return;
      var n = B.length; B = build();
      if (B.length < n || B.length > n + 1 || (raw !== PH.raw)) { G = calc(); PH.raw = raw; setAll(); PH.n = B.length; legend(); return; }
      G = calc();
      try {
        for (var i = Math.min(n, B.length) - 1; i < B.length; i++) {
          P.main.update(mainPt(i)); tone();
          serOf().forEach(function (s) { var v = s[1][i]; if (v == null || s[3]) return; var p = { time: T(B[i].t), value: v }; if (s[2]) p.color = s[2](i); s[0].update(p); });
        }
      } catch (x) { setAll(); }
      PH.n = B.length; legend();
    }

    // ---------- 겹쳐 그리기: 일목 구름, 볼린저 띠, 매물대, 화면 안 최고·최저
    function overlay() {
      var req = null;
      function xOf(i) { return byTime() ? chart.timeScale().timeToCoordinate(T(B[i].t)) : chart.timeScale().logicalToCoordinate(i); }
      function yOf(v) { return P.main.priceToCoordinate(v); }
      function band(c, a, b, colA, colB) {
        var i, r = vis(); if (!r) return;
        for (i = Math.max(0, r[0] - 2); i < Math.min(a.length - 1, (r[2] || r[1]) + 1); i++) {
          if (a[i] == null || b[i] == null || a[i + 1] == null || b[i + 1] == null) continue;
          var x0 = xOf(i), x1 = xOf(i + 1), ys = [yOf(a[i]), yOf(a[i + 1]), yOf(b[i + 1]), yOf(b[i])];
          if (x0 == null || x1 == null || ys.indexOf(null) >= 0) continue;
          c.fillStyle = a[i] + a[i + 1] >= b[i] + b[i + 1] ? colA : colB;
          c.beginPath(); c.moveTo(x0, ys[0]); c.lineTo(x1 + 0.5, ys[1]); c.lineTo(x1 + 0.5, ys[2]); c.lineTo(x0, ys[3]); c.closePath(); c.fill();
        }
      }
      function back(target) {
        target.useMediaCoordinateSpace(function (s) {
          if (!chart || !E || !B.length) return;
          var c = s.context, W = s.mediaSize.width, r = vis(); if (!r) return;
          if (G.bb) band(c, G.bb.up, G.bb.dn, "rgba(125,211,200,.07)", "rgba(125,211,200,.07)");
          if (G.ichi) band(c, G.ichi.a, G.ichi.b, "rgba(255,91,104,.13)", "rgba(61,149,255,.13)");
          if (U().main.vp) {
            var v = profile(r[0], r[1], W < 420 ? 16 : 20); if (!v) return;
            v.bins.forEach(function (q, i) {
              var y1 = yOf(v.lo + v.step * (i + 1)), y0 = yOf(v.lo + v.step * i); if (y1 == null || y0 == null || !q) return;
              var w = q / v.max * W * 0.3, top = i === v.top;
              c.fillStyle = top ? "rgba(242,193,78,.34)" : "rgba(127,147,184,.2)"; c.fillRect(0, y1 + 0.5, w, Math.max(1, y0 - y1 - 1));
              if (top) { c.fillStyle = "#f2c14e"; c.font = "10px " + getComputedStyle(document.body).fontFamily; c.textBaseline = "middle"; if (y0 - y1 >= 8) c.fillText("매물 " + Math.round(q / v.sum * 100) + "%", Math.max(4, w + 4), (y0 + y1) / 2); }
            });
          }
        });
      }
      function front(target) {
        target.useMediaCoordinateSpace(function (s) {
          if (!chart || !E || !B.length) return;
          var c = s.context, W = s.mediaSize.width, r = vis(); if (!r) return;
          var a = r[0], z = r[1], hi = a, lo = a, ln = kind() === "line", i;
          if (z - a < 2) return;
          for (i = a; i <= z; i++) { if ((ln ? B[i].c : B[i].h) > (ln ? B[hi].c : B[hi].h)) hi = i; if ((ln ? B[i].c : B[i].l) < (ln ? B[lo].c : B[lo].l)) lo = i; }
          if (hi === lo) return;
          c.font = "11px " + getComputedStyle(document.body).fontFamily; c.textBaseline = "middle";
          var last = B[B.length - 1].c;
          [[hi, "최고", -11, ln ? B[hi].c : B[hi].h], [lo, "최저", 11, ln ? B[lo].c : B[lo].l]].forEach(function (m) {
            var x = xOf(m[0]), y = yOf(m[3]); if (x == null || y == null) return;
            var g = (last / m[3] - 1) * 100, tx = m[1] + " " + pf(m[3]) + (S.unit === "1d" ? "" : " (" + (g > 0 ? "+" : "") + X.fmt(g, 1) + "%)"), w = c.measureText(tx).width, tag = 0;
            [[I().main.buy && E.buy, 58], [LV && LV.up && LV.up[0], W < 520 ? 34 : 116], [LV && LV.dn && LV.dn[0], W < 520 ? 34 : 116]].forEach(function (q) {   // 가격 이름표와 겹치면 왼쪽으로
              var py = q[0] ? yOf(q[0]) : null; if (py != null && Math.abs(py - y - m[2]) < 34) tag = Math.max(tag, q[1]);
            });
            var left = x + w / 2 + 6 + tag > W ? W - w - 6 - tag : Math.max(4, x - w / 2);
            c.fillStyle = "rgba(15,27,49,.72)"; c.fillRect(left - 3, y + m[2] - 7, w + 6, 14);
            c.fillStyle = m[1] === "최고" ? "#ffb3b9" : "#a9d0ff"; c.fillText(tx, left, y + m[2]);
          });
        });
      }
      var bk = { zOrder: function () { return "bottom"; }, renderer: function () { return { draw: back }; } }, fr = { zOrder: function () { return "top"; }, renderer: function () { return { draw: front }; } };
      return { attached: function (p) { req = p.requestUpdate; }, detached: function () { req = null; }, updateAllViews: function () { /* 그릴 때마다 새로 계산해요 */ }, paneViews: function () { return [bk, fr]; } };
    }
    function profile(a, z, n) {   // 매물대: 봉의 거래량을 그 봉이 지나간 가격대에 나눠 담아요
      var lo = Infinity, hi = -Infinity, i, j, sum = 0, bins = [];
      for (i = a; i <= z; i++) { lo = Math.min(lo, B[i].l); hi = Math.max(hi, B[i].h); }
      if (!(hi > lo)) return null;
      var st = (hi - lo) / n; for (j = 0; j < n; j++) bins.push(0);
      for (i = a; i <= z; i++) {
        var b = B[i], p = Math.min(n - 1, Math.floor((b.l - lo) / st)), q = Math.min(n - 1, Math.floor((b.h - lo) / st)), rg = b.h - b.l;
        for (j = p; j <= q; j++) { var part = rg > 0 ? Math.max(0, Math.min(b.h, lo + st * (j + 1)) - Math.max(b.l, lo + st * j)) / rg : 1 / (q - p + 1); bins[j] += b.v * part; }
        sum += b.v;
      }
      if (!sum) return null;
      var mx = Math.max.apply(null, bins); return { lo: lo, step: st, bins: bins, max: mx, sum: sum, top: bins.indexOf(mx) };
    }

    // ---------- 값 읽기 (십자선이 가리키는 봉, 없으면 마지막 봉)
    function sp(t, v, c) { return '<span><i style="color:' + c + '">' + t + "</i> " + v + "</span>"; }
    function f1(v, d) { return v == null ? "-" : X.fmt(v, d == null ? 1 : d); }
    function legend() {
      if (!E) return;   // 닫은 뒤에 온 마우스 움직임
      if (!chart || !B.length) { leg.innerHTML = ""; return; }
      var i = legendAt == null || legendAt >= B.length ? B.length - 1 : legendAt, b = B[i], ref = refOf(i), g = ref ? (b.c / ref - 1) * 100 : null, cl = g > 0 ? "up" : g < 0 ? "down" : "flat", h = "";
      function pv(v) { return '<b class="' + (ref == null || v === ref ? "flat" : v > ref ? "up" : "down") + '">' + pf(v) + "</b>"; }
      h = '<div class="cl" data-p="0"><div><span class="ct">' + longT(T(b.t)) + "</span>" + (kind() === "line" || wrap.clientWidth < 560 && legendAt == null ? pv(b.c) : "시 " + pv(b.o) + " 고 " + pv(b.h) + " 저 " + pv(b.l) + " 종 " + pv(b.c)) + (g != null ? ' <b class="' + cl + '">' + (g > 0 ? "+" : "") + X.fmt(g, 2) + "%</b>" : "") + "</div><div>";
      if (G.ma) h += '<span class="ct">이평</span>' + U().mas.map(function (n) { return G.ma[n][i] == null ? "" : sp(n, pf(G.ma[n][i]), maCol(n)); }).join("");
      if (G.bb && G.bb.up[i] != null) h += sp("볼린저", pf(G.bb.up[i]) + " · " + pf(G.bb.dn[i]), "#7dd3c8");
      if (G.ichi) h += sp("전환", f0(G.ichi.conv[i]), "#ff9f5a") + sp("기준", f0(G.ichi.base[i]), "#5ad1ff");
      if (G.env && G.env[i] != null) h += sp("엔벨로프", pf(G.env[i] * 1.1) + " · " + pf(G.env[i] * 0.9), "#e0a96d");
      if (G.vwap && G.vwap[i] != null) h += sp("VWAP", pf(G.vwap[i]), "#ffb454");
      if (G.sar && G.sar[i] != null) h += sp("SAR", pf(G.sar[i]), "#d6e2f7");
      h += "</div></div>";
      PH.panes.forEach(function (id, k) {
        var x = { vol: function () { return "거래량 " + X.big(b.v) + (G.vma[i] ? sp("20평균", X.big(G.vma[i]), "#f2c14e") : ""); }, macd: function () { return "MACD" + sp("선", f1(G.macd.line[i], 2), "#ffb454") + sp("시그널", f1(G.macd.sig[i], 2), "#8fb7ff"); },
          rsi: function () { return "RSI" + sp("14", f1(G.rsi[i]), "#c79bff"); }, sto: function () { return "스토캐스틱" + sp("%K", f1(G.sto.k[i]), "#ffb454") + sp("%D", f1(G.sto.d[i]), "#8fb7ff"); }, obv: function () { return "OBV " + X.big(G.obv[i]); },
          dmi: function () { return "DMI" + sp("+DI", f1(G.dmi.p[i]), UP) + sp("−DI", f1(G.dmi.m[i]), DN) + sp("ADX", f1(G.dmi.adx[i]), "#f2c14e"); }, mfi: function () { return "MFI" + sp("14", f1(G.mfi[i]), "#7be0a8"); }, cci: function () { return "CCI" + sp("20", f1(G.cci[i]), "#ff9f5a"); },
          dis: function () { return "이격도" + sp("20", f1(G.dis[i]), "#f59ac0"); }, fr: function () { return "외국인 보유율 " + (G.fr[i] == null ? "-" : X.fmt(G.fr[i], 2) + "%"); } }[id]();
        h += '<div class="cl" data-p="' + (k + 1) + '"><div>' + x + "</div></div>";
      });
      leg.innerHTML = h; legendPos();
    }
    function f0(v) { return v == null ? "-" : pf(v); }
    function legendPos() {
      if (!chart) return;
      var y = 0, ps = chart.panes();
      leg.querySelectorAll(".cl").forEach(function (el) { var k = +el.getAttribute("data-p"); y = 0; for (var i = 0; i < k; i++) y += ps[i].getHeight() + 1; el.style.top = y + 3 + "px"; el.style.right = (chart.priceScale("right", 0).width() + 4) + "px"; });
    }

    // ---------- 도구 줄 · 지표 고르기
    function bar() {
      root.querySelectorAll("[data-cu]").forEach(function (b) { b.setAttribute("aria-pressed", b.getAttribute("data-cu") === (S.unit === "1d" ? "m" : S.unit)); });
      root.querySelectorAll("[data-ct]").forEach(function (b) { b.setAttribute("aria-pressed", b.getAttribute("data-ct") === kind()); b.setAttribute("aria-disabled", !!(raw && raw.lite && b.getAttribute("data-ct") === "candle")); });
      var n = MAIN.filter(function (m) { return I().main[m[0]] && (m[0] !== "buy" || E && E.buy) && (m[0] !== "vwap" || intraday()) && (m[0] !== "ichi" || S.unit !== "1d") && !needBar(m[0]); }).length + SUBS.filter(function (m) { return I().sub[m[0]] && (m[0] !== "fr" || !intraday() && E && E.kind === "kr_stock") && !needBar(m[0]); }).length, ib = root.querySelector("[data-ci]");
      ib.querySelector("b").textContent = n; ib.setAttribute("aria-expanded", open); ib.setAttribute("aria-pressed", open);
      var bb = root.querySelector("[data-cz]"); bb.textContent = big ? "작게" : "크게"; bb.setAttribute("aria-pressed", big);
      var h = "";
      if (intraday()) h = '<div class="cseg sm">' + [0].concat(MINS).map(function (x) { return '<button type="button" data-cm="' + x + '" aria-pressed="' + (x ? S.unit === "m" && x === S.min : S.unit === "1d") + '">' + (x ? x + "분" : E && E.kind === "marketindex" ? "24시간" : "당일") + "</button>"; }).join("") + "</div>";
      else { var sel = spanNow().val; h = '<div class="cseg sm">' + spans().map(function (x) { return '<button type="button" data-cs="' + x.val + '" aria-pressed="' + (x.val === sel) + '"' + (x.ok ? "" : ' aria-disabled="true"') + ">" + x.name + "</button>"; }).join("") + "</div>"; }
      var w = [];
      if (raw && B.length && S.unit === "1d") w.push(dayWord());
      if (raw && raw.lite) w.push(liteWord());
      nowEl.hidden = !w.length; if (nowEl.innerHTML !== w.join("<br>")) nowEl.innerHTML = w.join("<br>");
      if (spanEl.innerHTML !== h) spanEl.innerHTML = h;
    }
    function liteWord() {
      if (X.isKg(E)) return '<span class="clite">' + (intraday() ? "네이버 국내 금 시세를 봇이 2분마다 받아 이은 선이에요." : "네이버가 국내 금은 날마다 종가만 알려 줘서 선으로 그려요.") + "</span>";
      var get = E.kind !== "marketindex" && noFile;
      return '<span class="clite">' + (get ? "지금은 봇이 보낸 종가만 있어서 선으로만 그려요. S20에서 <b>radar update</b> 를 하면 캔들과 3년치가 나와요." : "지금은 종가만 받을 수 있어서 선으로만 그려요. 다른 인터넷(휴대폰 데이터)에서 열면 캔들로 보여요.") + "</span>";
    }
    function dayWord() {
      if (E.kind === "marketindex" && !X.isKg(E)) return "최근 24시간";
      var a = T(B[0].t), zl = B[B.length - 1].t, z = zl + step(), cap = X.mkt(E) === "kr" ? kd(B[0].t) - KST + 15.5 * 3600 : E.ses && E.ses[0] <= zl ? E.ses[1] : 0, d = new Date(sesDay(B) * 1000), us = X.mkt(E) === "us";
      return (d.getUTCMonth() + 1) + "월 " + d.getUTCDate() + "일(" + wd(sesDay(B)) + ")" + (us ? " 현지" : "") + (X.isOpen(E) ? " · 장중" : " · 장 마감 · " + hm(a) + "~" + hm(T(cap && zl <= cap ? Math.min(z, cap) : z)));
    }
    function footer() {
      var w = [];
      w.push("시세 " + raw.src + (raw.at ? " " + raw.at : "") + (raw.src === "동방재부" && !intraday() && E.kind === "us_stock" ? " · 배당·분할 반영 주가" : ""));
      if (intraday()) w.push("한국 시간");
      if (PH.vcap && I().sub.vol) w.push("유난히 큰 거래량 막대는 위를 잘랐어요");
      w.push(big ? "끌어서 옮기고 휠·두 손가락으로 확대해요" : "끌어서 옮기고 두 손가락으로 확대해요");
      foot.innerHTML = w.join(" · ") + ' · 차트 <a href="https://www.tradingview.com/" target="_blank" rel="noopener">TradingView Lightweight Charts™ © TradingView, Inc.</a>';
    }
    function panel() {
      ind.hidden = !open; if (!open) return;
      function item(g, m, on, dis) { return '<label class="cit' + (dis ? " off" : "") + '"><input type="checkbox" data-c' + g + '="' + m[0] + '"' + (on ? " checked" : "") + (dis ? " disabled" : "") + '><span><b>' + m[1] + "</b><small>" + m[2] + "</small></span></label>"; }
      var h = '<p class="cset">' + (S.unit === "1d" ? "<b>당일 차트</b>에서 볼 지표예요. 분·일·주·월봉은 따로 기억해요." : "<b>분·일·주·월봉</b>에서 볼 지표예요. 당일 차트는 따로 기억해요.") + '</p><div class="cpre"><span>한 번에 고르기</span>' + PRESETS.map(function (p, i) { return '<button type="button" class="cbtn" data-cp="' + i + '" aria-pressed="' + same(p[1]) + '">' + p[0] + "</button>"; }).join("") + '<button type="button" class="cbtn" data-cp="x">모두 끄기</button></div>';
      h += "<h4>메인 지표 <span>가격 위에 겹쳐 봐요</span></h4><div class=\"cgrid\">" + MAIN.map(function (m) {
        var it = item("a", m, I().main[m[0]], m[0] === "buy" && !(E && E.buy) || m[0] === "ichi" && S.unit === "1d" || m[0] === "vwap" && !intraday() || needBar(m[0]));
        return m[0] === "ma" ? '<div class="cma">' + it + '<div class="cmas">' + MAS.map(function (x) { return '<label style="--c:' + x[1] + '"><input type="checkbox" data-cn="' + x[0] + '"' + (I().mas.indexOf(x[0]) >= 0 ? " checked" : "") + (I().main.ma ? "" : " disabled") + ">" + x[0] + "</label>"; }).join("") + "</div></div>" : it;
      }).join("") + "</div><h4>보조 지표 <span>차트 아래에 칸을 만들어요</span></h4><div class=\"cgrid\">" + SUBS.map(function (m) { return item("b", m, I().sub[m[0]], m[0] === "fr" && (intraday() || !(E && E.kind === "kr_stock")) || needBar(m[0])); }).join("") + "</div>";
      h += '<p class="cnote">지표는 지난 가격과 거래량을 계산한 값이라 앞날을 알려 주지는 않아요. 두세 개를 함께 보고, 뉴스·공시와 같이 판단하세요. 고른 지표는 이 기기에 저장돼요.</p>';
      ind.innerHTML = h;
    }
    function on(o) { return Object.keys(o).filter(function (k) { return o[k]; }).sort().join(); }
    function same(p) { return on(p.main) === on(I().main) && on(p.sub) === on(I().sub) && (!I().main.ma || p.mas.join() === I().mas.join()); }

    // ---------- 불러오기
    function load(fresh) {
      if (!E) return;
      var me = ++seq, u = S.unit === "m" ? "m" + S.min : S.unit, key = E.symbol + "|" + u;
      if (drawKey !== key) { note = ""; if (chart) { chart.remove(); chart = null; } leg.innerHTML = ""; B = []; say("차트를 불러오는 중이에요…"); raw = null; bar(); foot.innerHTML = ""; if (!box.style.height) box.style.height = height(1)[0] + "px"; }
      drawKey = key;
      cached(E, u).then(function (r) {
        if (me !== seq || !r) return;
        var was = raw; raw = r; tries = 0;
        if (chart && was && was.b.length && r.lite === was.lite) { PH.raw = null; tick(); bar(); footer(); } else draw(false);
      }, function () {
        if (me !== seq) return;
        if (!chart) { say(X.isKg(E) && intraday() ? "장중 흐름은 봇이 시세를 모은 만큼 보여줘요.<br>아직 모은 값이 없어요. <b>일 · 주 · 월</b>은 바로 볼 수 있어요." : X.relayOk() ? "이 종목의 차트 시세를 지금은 받을 수 없어요.<br>잠시 뒤 다시 받아 볼게요." : "이 인터넷에서는 중계 서버가 막혀 있어서<br>이 차트를 지금은 받을 수 없어요. 휴대폰 데이터로 열면 보여요."); foot.innerHTML = ""; }
      }).then(function () { clearTimeout(timer); timer = setTimeout(function () { if (visible()) load(); }, chart ? 60000 : Math.min(60000, 8000 * ++tries)); });
    }
    function visible() { return !document.hidden && root.offsetParent !== null; }

    function hint() {
      if (note) { nowEl.hidden = false; nowEl.innerHTML = '<span class="clite">' + note + "</span>" + (raw && raw.lite ? "<br>" + liteWord() : ""); note = ""; }
      nowEl.classList.remove("flash"); void nowEl.offsetWidth; nowEl.classList.add("flash");
    }
    root.addEventListener("click", function (ev) {
      var b = ev.target.closest("button"); if (!b) return;
      var u = b.getAttribute("data-cu");
      if (b.getAttribute("aria-disabled") === "true") {   // 왜 안 되는지 알려줘요
        note = b.hasAttribute("data-cs") ? "받은 자료가 " + (B.length ? Math.max(1, Math.round((B[B.length - 1].t - B[0].t) / DAY / 30.4)) + "개월치" : "모자라") + "라 " + b.textContent + " 그림은 아직 없어요." : ""; hint(); return;
      }
      if (u) { S.unit = u === "m" ? S.intra : u; save(); load(); panel(); return; }
      if (b.hasAttribute("data-ct")) { S[S.unit === "1d" ? "type1" : "type"] = b.getAttribute("data-ct"); save(); if (raw) draw(S.unit !== "1d"); return; }
      if (b.hasAttribute("data-cm")) { var mm = +b.getAttribute("data-cm"); if (mm) S.min = mm; S.unit = S.intra = mm ? "m" : "1d"; save(); load(); panel(); return; }
      if (b.hasAttribute("data-cs")) { S["span" + S.unit] = +b.getAttribute("data-cs"); save(); bar(); if (chart) resetView(); return; }
      if (b.hasAttribute("data-ci")) {
        open = !open; panel(); bar();
        if (open) for (var q = root.querySelector(".cind"), sc = q && q.parentElement; q && sc; sc = sc.parentElement) {   // 차트를 보면서 고를 수 있게 지표 칸을 화면 가운데쯤으로
          if (sc.scrollHeight > sc.clientHeight + 4 && /auto|scroll/.test(getComputedStyle(sc).overflowY)) { var dy = q.getBoundingClientRect().top - sc.getBoundingClientRect().top - sc.clientHeight * 0.56; if (dy > 0) sc.scrollBy({ top: dy, behavior: "smooth" }); break; }
        }
        return;
      }
      if (b.hasAttribute("data-cz")) { setBig(!big); return; }
      if (b.hasAttribute("data-cp")) { var p = b.getAttribute("data-cp"), v = p === "x" ? { main: {}, mas: I().mas, sub: {} } : JSON.parse(JSON.stringify(PRESETS[+p][1])); S[S.unit === "1d" ? "day" : "bars"] = v; save(); panel(); bar(); if (raw) draw(true); }
    });
    root.addEventListener("change", function (ev) {
      var t = ev.target;
      if (t.hasAttribute("data-ca")) I().main[t.getAttribute("data-ca")] = t.checked ? 1 : 0;
      else if (t.hasAttribute("data-cb")) I().sub[t.getAttribute("data-cb")] = t.checked ? 1 : 0;
      else if (t.hasAttribute("data-cn")) { var n = +t.getAttribute("data-cn"); I().mas = MAS.map(function (x) { return x[0]; }).filter(function (x) { return x === n ? t.checked : I().mas.indexOf(x) >= 0; }); }
      else return;
      save(); if (t.hasAttribute("data-ca") && t.getAttribute("data-ca") === "ma") panel();
      ind.querySelectorAll("[data-cp]").forEach(function (b) { var p = b.getAttribute("data-cp"); if (p !== "x") b.setAttribute("aria-pressed", same(PRESETS[+p][1])); });
      bar(); if (raw) draw(true);
    });
    function setBig(v) { big = v; root.classList.toggle("cbig", big); document.documentElement.classList.toggle("cbig-on", big); if (big) open = false; panel(); if (raw) draw(true); else bar(); }
    var lastW = 0, lastH = 0;
    function resize() {
      if (!chart) return;
      var w = box.clientWidth; if (!w || w === lastW && (!big || window.innerHeight === lastH)) return;
      lastW = w; lastH = window.innerHeight; var hs = height(PH.panes.length); box.style.height = hs[0] + "px"; chart.resize(w, hs[0]); if (S.unit === "1d") resetView(); legendPos(); topGap();
    }
    if (window.ResizeObserver) new ResizeObserver(function () { requestAnimationFrame(resize); }).observe(wrap);
    window.addEventListener("resize", function () { requestAnimationFrame(resize); });
    document.addEventListener("visibilitychange", function () { if (visible() && E) load(); });

    return {
      show: function (e) {   // 종목을 열거나, 시세가 바뀔 때마다 불러요
        if (!e) { E = null; return; }
        var same1 = E && E.symbol === e.symbol, newBuy = (e.buy || 0) !== buy0; E = e; buy0 = e.buy || 0;
        if (same1 && newBuy) { if (raw && chart) { draw(true); bar(); } if (open) panel(); }   // 평단가를 고쳤을 때
        if (!same1) { drawKey = ""; if (open) panel(); load(); } else if (raw && chart) { tick(); if (S.unit === "1d") bar(); } else if (!raw && !timer) load();
      },
      hide: function () { clearTimeout(timer); timer = 0; if (big) setBig(false); E = null; seq++; },
      big: function () { return big; }, setBig: setBig,
      unit: function (u, span) { S.unit = u; if (span) S["span" + u] = span; save(); if (E) load(); },
      _st: function () { return { S: S, B: B, G: G, raw: raw, chart: chart, P: P, prev: PH.prev }; }
    };
  }

  window.RadarChart = { create: create, _calc: { sma: sma, ema: ema, wilder: wilder, bands: bands, macd: macd, rsi: rsi, stoch: stoch, obv: obv, cci: cci, dmi: dmi, mfi: mfi, ichimoku: ichimoku, psar: psar, vwap: vwap, agg: agg, group: group, weekKey: weekKey, monthKey: monthKey, naverMins: naverMins, naverDays: naverDays, emRows: emRows, emTrend: emTrend, krReg: krReg } };
})();
