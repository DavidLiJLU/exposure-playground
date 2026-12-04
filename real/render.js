/* RealCam: photographic renderer for the exposure playground.
 * Classic script, no dependencies. Defines window.RealCam.
 *
 *   RealCam.create(canvas, {base}) -> Promise<renderer>
 *       base: URL prefix of the folder holding peacock.webp (default: the folder this script was loaded from).
 *       The canvas must be RealCam's own (no 2D context on it). Support is probed on a throwaway
 *       canvas and the image is loaded first, so a rejection (no WebGL2, no float render targets,
 *       image missing) leaves the canvas untouched and usable for a 2D fallback.
 *   renderer.render({ev, iso, fnum, bgBlur, bgScale, motion, shake})
 *   renderer.size = {w:800, h:1200}
 *   RealCam.eye = {x, y}            pupil centre as fractions of the frame
 *   RealCam.makeBackground(w, h)    -> canvas with the generated garden (24mm view); .glints lists the specular glints
 *   RealCam.subjectUrl              complete URL of the cut-out (script folder + peacock.webp)
 */
(function () {
  'use strict';

  var W = 800, H = 1200;            // output frame
  var BGW = 1600, BGH = 2400;       // background plane (24mm view), 2x supersampled
  var ZOOM_CX = 0.5, ZOOM_CY = 0.42; // background zooms about this point of the frame
  var NF900 = 55555, RN = 3;        // photons at linear 1.0 / ISO 100 for a 900px-tall frame; read noise (e-)
  var TONE_K = 0.6;                 // knee of the highlight roll-off
  var BG_BOOST = 3.0;               // extra lift for near-white background pixels (sky openings)
  var DIAG = Math.sqrt(W * W + H * H);

  var DEFAULTS = { ev: 0, iso: 100, fnum: 2.83, bgBlur: 0.0526, bgScale: 2.74, motion: 0, shake: 0 };

  // ------------------------------------------------------------------ utils
  function mulberry32(a) {
    return function () {
      a |= 0; a = a + 0x6D2B79F5 | 0;
      var t = Math.imul(a ^ a >>> 15, 1 | a);
      t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t;
      return ((t ^ t >>> 14) >>> 0) / 4294967296;
    };
  }
  function clamp(x, a, b) { return x < a ? a : x > b ? b : x; }
  function sstep(a, b, x) { x = clamp((x - a) / (b - a), 0, 1); return x * x * (3 - 2 * x); }
  function makeValueNoise(rnd) {
    var n = 64, t = new Float32Array(n * n), i;
    for (i = 0; i < n * n; i++) t[i] = rnd();
    return function (x, y) {
      var xi = Math.floor(x), yi = Math.floor(y), fx = x - xi, fy = y - yi;
      fx = fx * fx * (3 - 2 * fx); fy = fy * fy * (3 - 2 * fy);
      var x0 = xi & 63, x1 = (xi + 1) & 63, y0 = (yi & 63) * n, y1 = ((yi + 1) & 63) * n;
      var a = t[y0 + x0], b = t[y0 + x1], c = t[y1 + x0], d = t[y1 + x1];
      return (a + (b - a) * fx) * (1 - fy) + (c + (d - c) * fx) * fy;
    };
  }

  // ------------------------------------------------------- background art
  // Leaf colour for a light level 0..1 and hue shift -1 (blue-green) .. +1 (yellow-green)
  var LEAF_KEYS = [
    [0.00, 4, 13, 9], [0.18, 9, 32, 18], [0.36, 17, 60, 27], [0.54, 30, 94, 36],
    [0.72, 51, 131, 48], [0.86, 80, 163, 62], [1.00, 122, 194, 90]
  ];
  function leafRGB(light, hue, out) {
    light = clamp(light, 0, 1);
    var i = 0; while (i < LEAF_KEYS.length - 2 && LEAF_KEYS[i + 1][0] < light) i++;
    var a = LEAF_KEYS[i], b = LEAF_KEYS[i + 1], t = (light - a[0]) / (b[0] - a[0]);
    var r = a[1] + (b[1] - a[1]) * t, g = a[2] + (b[2] - a[2]) * t, bl = a[3] + (b[3] - a[3]) * t;
    if (hue < 0) { r *= 1 + 0.30 * hue; g *= 1 + 0.03 * hue; bl *= 1 - 0.50 * hue; }
    else { r *= 1 + 0.26 * hue; g *= 1 + 0.03 * hue; bl *= 1 - 0.35 * hue; }
    out[0] = clamp(r, 0, 255) | 0; out[1] = clamp(g, 0, 255) | 0; out[2] = clamp(bl, 0, 255) | 0;
    return out;
  }
  function css(c, a) { return 'rgba(' + c[0] + ',' + c[1] + ',' + c[2] + ',' + (a === undefined ? 1 : a) + ')'; }

  var CELL_W = 128, CELL_H = 72, LEAF_X0 = 6, LEAF_LEN = 116;
  var SHAPES = [   // half-width, control x positions, bend of the midrib
    { w: 0.30, a: 0.18, b: 0.70, bend: 0 },      // 0 ovate, pointed
    { w: 0.36, a: 0.30, b: 0.80, bend: 0 },      // 1 elliptic
    { w: 0.17, a: 0.25, b: 0.65, bend: 0.03 },   // 2 lanceolate
    { w: 0.44, a: 0.08, b: 0.62, bend: 0 },      // 3 broad, heart-like
    { w: 0.40, a: 0.35, b: 0.90, bend: 0.04 },   // 4 rounded oval
    { w: 0.28, a: 0.20, b: 0.72, bend: 0.14 },   // 5 ovate, curled
    { w: 0.16, a: 0.25, b: 0.65, bend: -0.16 },  // 6 lanceolate, arched
    { w: 0.33, a: 0.30, b: 0.80, bend: -0.12 }   // 7 elliptic, curled
  ];
  var CURLED = [5, 7, 6, 3, 4];
  var HUES = [-0.75, 0.0, 0.6];
  var LIGHTS = [0.03, 0.17, 0.32, 0.47, 0.63, 0.80, 1.0];
  var NCOL = SHAPES.length * HUES.length;
  var BACK_ROW = LIGHTS.length;        // translucent leaf lit from behind
  var SHADOW_ROW = LIGHTS.length + 1;  // soft contact shadow

  // outline of one half (side -1 upper, +1 lower) or of the whole leaf (side 0)
  function leafPath(ctx, s, side) {
    var x0 = LEAF_X0, x1 = LEAF_X0 + LEAF_LEN, m = CELL_H / 2, hw = s.w * LEAF_LEN, bd = s.bend * LEAF_LEN;
    var ya = m + bd * 0.9, yb = m + bd * 0.8, yt = m;     // midrib sags/arches between base and tip
    m = m - bd * 0.45; yt = m; ya += -bd * 0.45; yb += -bd * 0.45;
    ctx.beginPath();
    ctx.moveTo(x0, m);
    if (side <= 0) ctx.bezierCurveTo(x0 + LEAF_LEN * s.a, ya - hw, x0 + LEAF_LEN * s.b, yb - hw * 0.85, x1, yt);
    else ctx.bezierCurveTo(x0 + LEAF_LEN * 0.33, ya, x0 + LEAF_LEN * 0.66, yb, x1, yt);
    if (side >= 0) ctx.bezierCurveTo(x0 + LEAF_LEN * s.b, yb + hw * 0.85, x0 + LEAF_LEN * s.a, ya + hw, x0, m);
    else ctx.bezierCurveTo(x0 + LEAF_LEN * 0.66, yb, x0 + LEAF_LEN * 0.33, ya, x0, m);
    ctx.closePath();
  }
  function midrib(ctx, s, dy, frac) {
    var x0 = LEAF_X0, m = CELL_H / 2, bd = s.bend * LEAF_LEN, mm = m - bd * 0.45;
    ctx.beginPath(); ctx.moveTo(x0, mm + dy);
    ctx.bezierCurveTo(x0 + LEAF_LEN * 0.33, m + bd * 0.45 + dy, x0 + LEAF_LEN * 0.66, m + bd * 0.35 + dy, x0 + LEAF_LEN * frac, mm + dy + (1 - frac) * bd);
    ctx.stroke();
  }
  function buildAtlas() {
    var cv = document.createElement('canvas');
    cv.width = CELL_W * NCOL; cv.height = CELL_H * (LIGHTS.length + 2);
    var ctx = cv.getContext('2d');
    var c1 = [0, 0, 0], c2 = [0, 0, 0], c3 = [0, 0, 0], r = mulberry32(4242);
    for (var si = 0; si < SHAPES.length; si++) for (var hi = 0; hi < HUES.length; hi++) for (var li = 0; li <= SHADOW_ROW; li++) {
      var s = SHAPES[si], hue = HUES[hi];
      var ox = (si * HUES.length + hi) * CELL_W, oy = li * CELL_H, m = CELL_H / 2, g, v, bx, by, br;
      ctx.save();
      ctx.translate(ox, oy);
      if (li === SHADOW_ROW) {           // soft contact shadow cast on whatever lies behind
        for (v = 0; v < 4; v++) {
          ctx.save(); ctx.translate(CELL_W / 2, m); ctx.scale(1.0 - v * 0.06, 1.0 - v * 0.14); ctx.translate(-CELL_W / 2, -m);
          leafPath(ctx, s, 0); ctx.fillStyle = 'rgba(0,6,3,0.16)'; ctx.fill(); ctx.restore();
        }
        ctx.restore(); continue;
      }
      if (li === BACK_ROW) {             // sunlight shining through the blade: luminous yellow-green, dark veins
        var hr = 1 + 0.22 * hue, hb = 1 - 0.45 * hue;
        leafPath(ctx, s, 0);
        g = ctx.createLinearGradient(LEAF_X0, 0, LEAF_X0 + LEAF_LEN, 0);
        g.addColorStop(0, 'rgb(' + (86 * hr | 0) + ',138,' + (30 * hb | 0) + ')');
        g.addColorStop(0.5, 'rgb(' + (136 * hr | 0) + ',182,' + (48 * hb | 0) + ')');
        g.addColorStop(1, 'rgb(' + (160 * hr | 0) + ',198,' + (66 * hb | 0) + ')');
        ctx.fillStyle = g; ctx.fill(); ctx.clip();
        leafPath(ctx, s, 1); ctx.fillStyle = 'rgba(24,60,8,0.20)'; ctx.fill();
        for (v = 0; v < 8; v++) {         // shadows of other leaves falling on the back
          bx = LEAF_X0 + r() * LEAF_LEN; by = m + (r() - 0.5) * s.w * LEAF_LEN * 1.4; br = 6 + r() * 16;
          g = ctx.createRadialGradient(bx, by, 0, bx, by, br);
          g.addColorStop(0, 'rgba(20,56,10,0.34)'); g.addColorStop(1, 'rgba(20,56,10,0)');
          ctx.fillStyle = g; ctx.fillRect(bx - br, by - br, br * 2, br * 2);
        }
        ctx.lineWidth = 1; ctx.strokeStyle = 'rgba(40,86,14,0.42)';
        ctx.beginPath();
        for (v = 1; v <= 6; v++) {
          var bvx = LEAF_X0 + LEAF_LEN * (0.08 + v * 0.125), bvy = m + s.bend * LEAF_LEN * (0.45 - 1.6 * Math.abs(v / 7 - 0.55));
          ctx.moveTo(bvx, bvy); ctx.quadraticCurveTo(bvx + 10, bvy - 12, bvx + 22, bvy - 30);
          ctx.moveTo(bvx, bvy); ctx.quadraticCurveTo(bvx + 10, bvy + 12, bvx + 22, bvy + 30);
        }
        ctx.stroke();
        ctx.lineWidth = 2; ctx.strokeStyle = 'rgba(36,74,12,0.7)'; midrib(ctx, s, 0, 1);
        ctx.restore(); continue;
      }
      var L = LIGHTS[li];
      // two halves folded along the midrib: one faces the light, one turns away
      leafPath(ctx, s, -1);
      g = ctx.createLinearGradient(LEAF_X0, 0, LEAF_X0 + LEAF_LEN, 0);
      g.addColorStop(0, css(leafRGB(L * 0.80 + 0.02, hue, c1)));
      g.addColorStop(0.5, css(leafRGB(L * 1.05 + 0.05, hue, c2)));
      g.addColorStop(1, css(leafRGB(L * 1.12 + 0.08, hue + 0.15, c3)));
      ctx.fillStyle = g; ctx.fill();
      leafPath(ctx, s, 1);
      g = ctx.createLinearGradient(LEAF_X0, 0, LEAF_X0 + LEAF_LEN, 0);
      g.addColorStop(0, css(leafRGB(L * 0.50, hue - 0.15, c1)));
      g.addColorStop(0.5, css(leafRGB(L * 0.68, hue - 0.1, c2)));
      g.addColorStop(1, css(leafRGB(L * 0.82, hue, c3)));
      ctx.fillStyle = g; ctx.fill();
      leafPath(ctx, s, 0); ctx.clip();
      // shading toward the margins
      g = ctx.createLinearGradient(0, m - s.w * LEAF_LEN * 0.8, 0, m + s.w * LEAF_LEN * 0.8);
      g.addColorStop(0, 'rgba(0,0,0,0.30)'); g.addColorStop(0.28, 'rgba(0,0,0,0)');
      g.addColorStop(0.72, 'rgba(0,0,0,0)'); g.addColorStop(1, 'rgba(0,0,0,0.42)');
      ctx.fillStyle = g; ctx.fillRect(0, 0, CELL_W, CELL_H);
      // mottled surface: every real leaf is uneven (lives in the sprite, so it scales with the leaf)
      for (v = 0; v < 16; v++) {
        bx = LEAF_X0 + r() * LEAF_LEN; by = m + (r() - 0.5) * s.w * LEAF_LEN * 1.5; br = v < 9 ? 5 + r() * 14 : 2 + r() * 4;
        var dark = r() < 0.6;
        g = ctx.createRadialGradient(bx, by, 0, bx, by, br);
        if (dark) { g.addColorStop(0, 'rgba(0,10,0,' + (v < 9 ? 0.22 : 0.34) + ')'); g.addColorStop(1, 'rgba(0,0,0,0)'); }
        else { leafRGB(L * 1.2 + 0.15, hue + 0.3, c1); g.addColorStop(0, css(c1, 0.26)); g.addColorStop(1, css(c1, 0)); }
        ctx.fillStyle = g; ctx.fillRect(bx - br, by - br, br * 2, br * 2);
      }
      // side veins
      ctx.lineWidth = 1; ctx.strokeStyle = css(leafRGB(L * 1.2 + 0.1, hue + 0.2, c1), 0.22);
      ctx.beginPath();
      for (v = 1; v <= 6; v++) {
        var vx = LEAF_X0 + LEAF_LEN * (0.08 + v * 0.125), vy = m + s.bend * LEAF_LEN * (0.45 - 1.6 * Math.abs(v / 7 - 0.55));
        ctx.moveTo(vx, vy); ctx.quadraticCurveTo(vx + 10, vy - 12, vx + 22, vy - 30);
        ctx.moveTo(vx, vy); ctx.quadraticCurveTo(vx + 10, vy + 12, vx + 22, vy + 30);
      }
      ctx.stroke();
      // glossy sheen (reflected sky, so cool and desaturated) on the lit half
      if (L > 0.3) {
        var sa = Math.min(0.75, (L - 0.3) * 1.0), sy = m - s.w * LEAF_LEN * 0.34 + s.bend * LEAF_LEN * 0.2;
        g = ctx.createLinearGradient(0, sy - s.w * LEAF_LEN * 0.3, 0, sy + s.w * LEAF_LEN * 0.3);
        g.addColorStop(0, 'rgba(204,226,214,0)'); g.addColorStop(0.5, 'rgba(204,226,214,' + sa.toFixed(3) + ')');
        g.addColorStop(1, 'rgba(204,226,214,0)');
        ctx.fillStyle = g;
        ctx.beginPath(); ctx.ellipse(LEAF_X0 + LEAF_LEN * (0.40 + 0.2 * r()), sy, LEAF_LEN * (0.2 + 0.16 * r()), s.w * LEAF_LEN * 0.3, 0, 0, 6.2832); ctx.fill();
      }
      // midrib
      ctx.lineWidth = 2.2; ctx.strokeStyle = css(leafRGB(L * 0.5, hue, c1), 0.55); midrib(ctx, s, 1.2, 1);
      ctx.lineWidth = 1.3; ctx.strokeStyle = css(leafRGB(L * 1.25 + 0.12, hue + 0.3, c1), 0.75); midrib(ctx, s, 0, 0.96);
      // rim light along the upper margin of well-lit leaves
      if (L > 0.55) {
        ctx.lineWidth = 3; ctx.strokeStyle = 'rgba(226,240,200,' + ((L - 0.5) * 0.7).toFixed(3) + ')';
        leafPath(ctx, s, -1); ctx.stroke();
      }
      ctx.restore();
    }
    return cv;
  }

  var atlasCache = null;
  var EQ_K = 0.8, EQ_T = [0.018, 0.034, 0.060, 0.105];   // large-scale equalisation: strength, target linear luminance at y = 300, 640, 1000, 1385

  // The generated garden, 24mm view. Designed in a 1600 x 2400 space; other sizes are
  // covered (scaled to fill, centred). The returned canvas carries .glints, a
  // Float32Array of [x, y, area, radiance] per specular glint (x, y as fractions of the
  // design space, area in design px^2) that the WebGL renderer turns into bokeh discs.
  function makeBackground(w, h) {
    w = w || BGW; h = h || BGH;
    var cv = document.createElement('canvas'); cv.width = w; cv.height = h;
    var ctx = cv.getContext('2d');
    var u = Math.max(w / 1600, h / 2400);    // design unit
    var offX = (w - 1600 * u) / 2, offY = (h - 2400 * u) / 2;
    var rnd = mulberry32(20261204);
    var vn = makeValueNoise(mulberry32(77));
    var atlas = atlasCache || (atlasCache = buildAtlas());
    var i, k, g, c = [0, 0, 0];
    var glints = [];
    function base() { ctx.setTransform(u, 0, 0, u, offX, offY); }

    var LAWN_Y = 1385;
    // Dappled sunlight under a canopy: small soft-edged flecks. 0 = shade, 1 = sun.
    function dappleAt(x, y) {
      var wb = 0.12 + 0.33 * sstep(1000, 1260, y);      // larger patches of sun only low down, near the open lawn
      var n = wb * vn(x / 104 + 3.1, y / 84 + 9.2) + (0.80 - wb) * vn(x / 47 + 21.7, y / 40 + 4.4) + 0.20 * vn(x / 23 + 8.3, y / 20 + 31.9);
      var big = vn(x / 430 + 1.7, y / 430 + 5.5) - 0.5;
      return sstep(0.535 - 0.05 * big, 0.635 - 0.05 * big, n);
    }
    function profAt(y) { return 0.22 + 0.78 * sstep(0.20, 0.56, y / 2400); }   // deeper shade under the crowns
    function densAt(x, y) { return 0.6 * vn(x / 260 + 13.3, y / 260 + 71.9) + 0.4 * vn(x / 110 + 43.1, y / 110 + 2.9); }
    function sunAt(x, y) {
      var d = dappleAt(x, y), prof = profAt(y);
      // tops of the leaf masses face the sky, their undersides fall into shade
      var top = clamp((densAt(x - 14, y + 46) - densAt(x + 14, y - 46)) * 4.5, -0.35, 0.35);
      return clamp(d * prof * (0.80 + top) + 0.06 + 0.30 * Math.max(top, 0) * prof, 0, 1);
    }
    function speciesAt(x, y) { return vn(x / 420 + 50.5, y / 420 + 17.3); }
    function hueAt(x, y) { return vn(x / 520 + 91.5, y / 520 + 63.1); }

    base();

    // 1. deep shade base
    g = ctx.createLinearGradient(0, 0, 0, 2400);
    g.addColorStop(0, 'rgb(4,12,9)'); g.addColorStop(0.45, 'rgb(6,18,11)'); g.addColorStop(0.7, 'rgb(8,22,12)'); g.addColorStop(1, 'rgb(9,24,12)');
    ctx.fillStyle = g; ctx.fillRect(-10, -10, 1620, 2420);

    var skyList = [];

    // leaf + sprig drawing --------------------------------------------------
    var castShadow = false, glintP = 0;
    function leaf(x, y, ang, len, fore, sp, hu, li) {
      var sxl = len / LEAF_LEN, syl = sxl * fore, co = Math.cos(ang), si = Math.sin(ang);
      if (rnd() < 0.4) sp = CURLED[sp];
      if (castShadow) {
        ctx.setTransform(u * sxl * co, u * sxl * si, -u * syl * si, u * syl * co, u * (x + len * 0.07) + offX, u * (y + len * 0.13) + offY);
        ctx.drawImage(atlas, (sp * HUES.length) * CELL_W, SHADOW_ROW * CELL_H, CELL_W, CELL_H, -LEAF_X0, -CELL_H / 2, CELL_W, CELL_H);
      }
      ctx.setTransform(u * sxl * co, u * sxl * si, -u * syl * si, u * syl * co, u * x + offX, u * y + offY);
      ctx.drawImage(atlas, (sp * HUES.length + hu) * CELL_W, li * CELL_H, CELL_W, CELL_H, -LEAF_X0, -CELL_H / 2, CELL_W, CELL_H);
    }
    // the sun mirrored in a glossy leaf: a short streak on the sheen line, along the leaf
    function glint(x, y, ang, len, fore) {
      var cpos = 0.34 + 0.32 * rnd(), off = -0.10 * len * fore, co = Math.cos(ang), si = Math.sin(ang);
      var gx = x + co * cpos * len - si * off, gy = y + si * cpos * len + co * off;
      var gl = Math.max(1.6, len * (0.05 + 0.07 * rnd())), gw = 0.8 + 0.8 * rnd();
      var inView = gx > 500 && gx < 1100 && gy > 620 && gy < 1530;     // the part the 70mm framing sees
      if (inView && rnd() < 0.65) return;
      base();
      ctx.fillStyle = 'rgba(255,248,226,0.94)';
      ctx.beginPath(); ctx.ellipse(gx, gy, gl, gw, ang, 0, 6.2832); ctx.fill();
      var e = rnd();
      glints.push(gx / 1600, gy / 2400, 3.1416 * gl * gw, 1.5 + 5 * e * e * e);
    }
    // a twig with alternate leaves; gain and bias act on the sun field, cap limits the light level
    function sprig(x, y, ang, len, n, leafLen, gain, bias, cap, spOverride) {
      var bend = (rnd() - 0.5) * 1.1, spn = speciesAt(x, y), hun = hueAt(x, y);
      var sp = spOverride !== undefined ? spOverride : Math.min(4, (spn * 5.6 - 0.3) | 0);
      if (sp < 0) sp = 0;
      var hu = hun < 0.40 ? 0 : hun < 0.60 ? 1 : 2;
      if (rnd() < 0.18) hu = (rnd() * 3) | 0;
      var lenMul = 0.70 + 0.70 * vn(x / 360 + 7.7, y / 360 + 3.3);
      var px = x, py = y, t, a, j, step = len * (0.6 + 0.5 * lenMul) / n;
      for (j = 0; j < n; j++) {
        t = (j + 1) / n; a = ang + bend * t;
        px += Math.cos(a) * step; py += Math.sin(a) * step;
        var last = j === n - 1, side = (j & 1) ? 1 : -1;
        var la = last ? a + (rnd() - 0.5) * 0.5 : a + side * (0.55 + rnd() * 0.65);
        var ll = leafLen * lenMul * (0.62 + 0.38 * Math.sin(3.1416 * (0.2 + 0.7 * t))) * (0.62 + 1.0 * rnd() * rnd());
        var fore = 0.30 + 0.70 * rnd();
        // leaves facing up-left (toward the sun) catch more light
        var facing = -Math.sin(la) * 0.10 - Math.cos(la) * 0.05;
        var sun = sunAt(px, py);
        var lt = sun * gain + bias + facing + (rnd() - 0.5) * 0.26 + (fore - 0.6) * 0.12;
        if (rnd() < 0.04) lt += 0.25;                       // odd leaf catching a sunbeam
        lt = clamp(lt, 0, cap);
        var li = clamp(Math.round(lt * 6 + (rnd() - 0.5) * 0.6), 0, 6);
        var sgn = rnd() < 0.5 ? 1 : -1;
        if (cap > 0.9 && sun > 0.42 && rnd() < 0.08) li = BACK_ROW;          // seen against the light
        leaf(px, py, la, ll, sgn * fore, sp, hu, li);
        if (glintP > 0 && li >= 5 && li <= 6 && rnd() < glintP) glint(px, py, la, ll, sgn * fore);
      }
    }
    function stems(list, width, col) {
      base();
      ctx.strokeStyle = col; ctx.lineWidth = width; ctx.lineCap = 'round';
      ctx.beginPath();
      for (var q = 0; q < list.length; q += 5) {
        var x0 = list[q], y0 = list[q + 1], a = list[q + 2], L = list[q + 3];
        var back = y0 > LAWN_Y - 260 ? 0.05 : 0.5;
        ctx.moveTo(x0 - Math.cos(a) * L * back, y0 - Math.sin(a) * L * back);
        ctx.quadraticCurveTo(x0 + Math.cos(a) * L * 0.3, y0 + Math.sin(a) * L * 0.3, x0 + Math.cos(a + list[q + 4]) * L, y0 + Math.sin(a + list[q + 4]) * L);
      }
      ctx.stroke();
    }

    // 3. far canopy: small, hazy, low contrast
    var list = [];
    for (i = 0; i < 3600; i++) {
      var fx = rnd() * 1700 - 50, fy = rnd() * 1450 - 40;
      list.push(fx, fy, rnd() * 6.2832, 44 + rnd() * 60, 0);
    }
    for (k = 0; k < list.length; k += 5) sprig(list[k], list[k + 1], list[k + 2], list[k + 3], 7 + (rnd() * 4 | 0), 15 + rnd() * 11, 0.55, 0.22, 0.70);
    base();
    // aerial haze + shade over the far layer
    g = ctx.createLinearGradient(0, 0, 0, 1700);
    g.addColorStop(0, 'rgba(10,24,21,0.52)'); g.addColorStop(0.5, 'rgba(20,46,33,0.36)'); g.addColorStop(1, 'rgba(36,66,38,0.28)');
    ctx.fillStyle = g; ctx.fillRect(0, 0, 1600, 1700);

    // 2. bits of bright sky through the canopy, high in the frame: ragged clusters of small openings
    g = ctx.createLinearGradient(0, 0, 0, 420);
    g.addColorStop(0, 'rgb(250,252,255)'); g.addColorStop(1, 'rgb(206,226,246)');
    ctx.fillStyle = g;
    for (i = 0; i < 20; i++) {
      var sx = rnd() * 1600, sy = rnd() * rnd() * 380, sr = 16 + rnd() * 44;
      skyList.push(sx, sy, sr);
      ctx.beginPath();
      for (k = 0; k < 16; k++) {
        var ea = rnd() * 6.2832, ed = sr * 1.3 * Math.sqrt(rnd()), er = sr * (0.10 + 0.34 * rnd()) * (1.15 - ed / (sr * 1.3) * 0.7);
        var ex = sx + Math.cos(ea) * ed, ey = sy + Math.sin(ea) * ed * 0.75;
        ctx.moveTo(ex + er, ey); ctx.ellipse(ex, ey, er, er * (0.55 + rnd() * 0.45), rnd() * 3, 0, 6.2832);
      }
      ctx.fill();
    }

    castShadow = false;
    // dark leaves hanging in front of the sky openings, so the sky shows through as ragged chinks
    for (i = 0; i < skyList.length; i += 3) for (k = 0; k < 7; k++)
      sprig(skyList[i] + (rnd() - 0.5) * skyList[i + 2] * 3.4, skyList[i + 1] + (rnd() - 0.6) * skyList[i + 2] * 2.6, 1.5708 + (rnd() - 0.5) * 2.4, 60 + rnd() * 50, 6, 22 + rnd() * 16, 0.2, 0.05, 0.22);
    base();

    // 4. tree trunks with bark
    function trunk(x0, yBase, yTop, w0, lean, seed) {
      var r2 = mulberry32(seed), n = 24, L = [], R = [], j, t, cx, wd;
      for (j = 0; j <= n; j++) {
        t = j / n; cx = x0 + lean * t * (yBase - yTop) + Math.sin(t * 5 + seed) * 10; wd = w0 * (1 - 0.42 * t) * (1 + 0.5 * Math.pow(1 - t, 8));
        L.push(cx - wd / 2, yBase + (yTop - yBase) * t); R.push(cx + wd / 2, yBase + (yTop - yBase) * t);
      }
      ctx.save();
      ctx.beginPath(); ctx.moveTo(L[0], L[1]);
      for (j = 1; j <= n; j++) ctx.lineTo(L[j * 2], L[j * 2 + 1]);
      for (j = n; j >= 0; j--) ctx.lineTo(R[j * 2], R[j * 2 + 1]);
      ctx.closePath(); ctx.clip();
      var xm = x0 + lean * 0.5 * (yBase - yTop);
      g = ctx.createLinearGradient(xm - w0 * 0.6, 0, xm + w0 * 0.6, 0);
      g.addColorStop(0, 'rgb(58,52,43)'); g.addColorStop(0.22, 'rgb(86,78,65)'); g.addColorStop(0.5, 'rgb(52,46,38)');
      g.addColorStop(0.8, 'rgb(26,23,20)'); g.addColorStop(1, 'rgb(14,13,11)');
      ctx.fillStyle = g; ctx.fillRect(xm - w0 * 2, yTop, w0 * 4, yBase - yTop);
      // bark: fissures and ridges following the trunk
      var pass, cnt, q;
      for (pass = 0; pass < 3; pass++) {
        cnt = pass === 0 ? 190 : pass === 1 ? 140 : 70;
        ctx.strokeStyle = pass === 0 ? 'rgba(10,8,7,0.50)' : pass === 1 ? 'rgba(160,146,122,0.18)' : 'rgba(0,0,0,0.35)';
        ctx.lineWidth = pass === 0 ? 2.2 : pass === 1 ? 1.8 : 4.5;
        ctx.beginPath();
        for (q = 0; q < cnt; q++) {
          var ty = yTop + r2() * (yBase - yTop), tt = (yBase - ty) / (yBase - yTop);
          var bx = x0 + lean * tt * (yBase - yTop) + (r2() - 0.5) * w0 * (1 - 0.42 * tt), len = 30 + r2() * 170;
          ctx.moveTo(bx, ty);
          var segs = 3 + (r2() * 3 | 0);
          for (j = 1; j <= segs; j++) ctx.lineTo(bx + (r2() - 0.5) * 9 - lean * len * j / segs, ty + len * j / segs);
        }
        ctx.stroke();
      }
      // lichen / moss blotches
      for (q = 0; q < 30; q++) {
        ctx.fillStyle = r2() < 0.5 ? 'rgba(88,104,70,0.22)' : 'rgba(134,134,120,0.14)';
        var ly = yTop + r2() * (yBase - yTop), lt2 = (yBase - ly) / (yBase - yTop);
        ctx.beginPath(); ctx.ellipse(x0 + lean * lt2 * (yBase - yTop) + (r2() - 0.5) * w0 * 0.8, ly, 5 + r2() * 16, 8 + r2() * 28, r2(), 0, 6.2832); ctx.fill();
      }
      // dappled sun and leaf shadows on the bark
      for (q = 0; q < 90; q++) {
        var dy = yTop + r2() * (yBase - yTop), dt = (yBase - dy) / (yBase - yTop);
        var dx = x0 + lean * dt * (yBase - yTop) + (r2() - 0.6) * w0 * 0.9, sv = dappleAt(dx, dy) * profAt(dy), rr = 7 + r2() * 20;
        g = ctx.createRadialGradient(dx, dy, 0, dx, dy, rr);
        if (sv > 0.4) { ctx.globalCompositeOperation = 'lighter'; g.addColorStop(0, 'rgba(120,104,76,0.40)'); g.addColorStop(1, 'rgba(120,104,76,0)'); }
        else { ctx.globalCompositeOperation = 'multiply'; g.addColorStop(0, 'rgba(44,48,46,0.72)'); g.addColorStop(1, 'rgba(44,48,46,0)'); }
        ctx.fillStyle = g; ctx.beginPath(); ctx.ellipse(dx, dy, rr, rr * (0.6 + r2()), r2() * 3, 0, 6.2832); ctx.fill();
      }
      ctx.globalCompositeOperation = 'source-over';
      ctx.restore();
    }
    function branch(x, y, ang, len, wd, seed, depth) {
      depth = depth || 0;
      var r2 = mulberry32(seed), j, n = 9, px = x, py = y, a = ang;
      for (j = 0; j < n; j++) {
        var nx = px + Math.cos(a) * len / n, ny = py + Math.sin(a) * len / n, lw = wd * (1 - 0.8 * j / n);
        ctx.lineCap = 'round';
        ctx.strokeStyle = 'rgb(24,21,17)'; ctx.lineWidth = lw; ctx.beginPath(); ctx.moveTo(px, py); ctx.lineTo(nx, ny); ctx.stroke();
        ctx.strokeStyle = 'rgba(100,88,70,0.7)'; ctx.lineWidth = lw * 0.38;
        ctx.beginPath(); ctx.moveTo(px - lw * 0.2, py - lw * 0.22); ctx.lineTo(nx - lw * 0.2, ny - lw * 0.22); ctx.stroke();
        if (depth < 2 && j > 2 && r2() < 0.45) branch(nx, ny, a + (r2() < 0.5 ? -1 : 1) * (0.5 + r2() * 0.5), len * 0.45, lw * 0.6, seed + j * 7 + 1, depth + 1);
        px = nx; py = ny; a += (r2() - 0.5) * 0.5 - 0.04;
      }
    }

    // 5. lawn (drawn before the shrubs that stand on its far edge). The ground is shaded
    // per pixel in perspective: uneven turf, worn and dry patches, and the canopy's
    // shadow lying across it in foreshortened flecks.
    function lawnEdge(x) { return LAWN_Y + 20 * Math.sin(x / 170 + 1.3) + 12 * Math.sin(x / 61 + 0.4) + 7 * Math.sin(x / 23 + 2.2); }
    (function () {
      var lw = 800, lh = 536, y0 = LAWN_Y - 44;            // half-resolution ground plane
      var lc = document.createElement('canvas'); lc.width = lw; lc.height = lh;
      var lx = lc.getContext('2d'), id = lx.createImageData(lw, lh), d = id.data, x, y, o = 0;
      var hs = 0x2545F491 | 0;
      for (y = 0; y < lh; y++) {
        var yd = y0 + y * 2, t = Math.max(0, (yd - LAWN_Y) / 1015);
        var A = 1 / (t + 0.075), nz = A * 3.1;             // distance along the ground
        var edgeShade = sstep(0.0, 0.05, t);               // the hedge keeps the far strip in shade
        for (x = 0; x < lw; x++) {
          var nx = (x * 2 - 800) * A / 250;
          var s1 = 0.50 * vn(nx * 0.7 + 40.3, nz * 1.7 + 3.7) + 0.30 * vn(nx * 1.9 + 7.9, nz * 4.4 + 19.3) + 0.20 * vn(nx * 5.3 + 61.1, nz * 11.0 + 27.7);
          var sun = sstep(0.40, 0.66, s1) * edgeShade;
          var n1 = vn(nx * 0.55 + 15.5, nz * 0.55 + 81.2), n2 = vn(nx * 2.7 + 33.3, nz * 2.7 + 44.4), n3 = vn(nx * 9.1 + 5.1, nz * 9.1 + 66.6);
          hs ^= hs << 13; hs ^= hs >>> 17; hs ^= hs << 5;
          var grain = ((hs >>> 0) / 4294967296 - 0.5);
          var lum = (0.72 + 0.30 * n2 + 0.26 * n3 + 0.22 * grain) * (0.92 + 0.16 * n1);
          var dry = sstep(0.58, 0.82, 0.6 * n1 + 0.4 * n3), clover = sstep(0.62, 0.80, vn(nx * 1.6 + 71.7, nz * 1.6 + 12.1));
          // sunlit turf is a warm olive, shaded turf a cool dark green
          var r = 34 + 56 * sun, gg = 68 + 80 * sun, b = 38 + 14 * sun;
          r += dry * (26 + 20 * sun); gg += dry * (4 + 6 * sun); b += dry * 8;
          r -= clover * 12 * (0.4 + sun); gg -= clover * 6 * (0.4 + sun); b += clover * 2;
          d[o] = r * lum; d[o + 1] = gg * lum; d[o + 2] = b * lum; d[o + 3] = 255; o += 4;
        }
      }
      lx.putImageData(id, 0, 0);
      base();
      ctx.beginPath(); ctx.moveTo(0, lawnEdge(0));
      for (x = 8; x <= 1600; x += 8) ctx.lineTo(x, lawnEdge(x));
      ctx.lineTo(1600, 2400); ctx.lineTo(0, 2400); ctx.closePath();
      ctx.save(); ctx.clip();
      ctx.drawImage(lc, 0, y0, 1600, lh * 2);
      // grass blades modulate the ground instead of covering it, so the light pattern survives
      var BL = [['overlay', 'rgba(240,244,170,0.50)'], ['overlay', 'rgba(8,26,8,0.55)'], ['source-over', 'rgba(142,160,78,0.30)'],
        ['source-over', 'rgba(24,48,24,0.36)'], ['overlay', 'rgba(250,250,200,0.38)'], ['source-over', 'rgba(150,146,96,0.20)']];
      ctx.lineCap = 'round';
      for (k = 0; k < BL.length; k++) {
        ctx.globalCompositeOperation = BL[k][0]; ctx.strokeStyle = BL[k][1];
        for (var band = 0; band < 4; band++) {
          ctx.lineWidth = [0.9, 1.1, 1.5, 2.1][band];
          ctx.beginPath();
          var cntg = [4200, 3000, 1900, 900][band];
          for (i = 0; i < cntg; i++) {
            var pt2 = band === 0 ? rnd() * 0.10 : band === 1 ? 0.07 + rnd() * 0.22 : band === 2 ? 0.25 + rnd() * 0.35 : 0.55 + rnd() * 0.45;
            var gx = rnd() * 1600, gy = LAWN_Y - 10 + pt2 * 1020, gl = 3 + 40 * pt2 * pt2 + rnd() * (3 + 10 * pt2), ga = -1.5708 + (rnd() - 0.5) * 1.3;
            ctx.moveTo(gx, gy);
            ctx.quadraticCurveTo(gx + Math.cos(ga) * gl * 0.5, gy + Math.sin(ga) * gl * 0.5, gx + Math.cos(ga + (rnd() - 0.5) * 1.0) * gl, gy + Math.sin(ga) * gl);
          }
          ctx.stroke();
        }
      }
      ctx.globalCompositeOperation = 'source-over';
      // a few fallen leaves
      for (i = 0; i < 70; i++) {
        var fp = rnd(), flx = rnd() * 1600, fly = LAWN_Y + 20 + fp * fp * 980, fs = 2 + 9 * fp * fp;
        ctx.fillStyle = rnd() < 0.5 ? 'rgba(150,128,70,0.55)' : 'rgba(96,84,50,0.6)';
        ctx.beginPath(); ctx.ellipse(flx, fly, fs * (1 + rnd()), fs * 0.45, (rnd() - 0.5) * 0.8, 0, 6.2832); ctx.fill();
      }
      // shadow under the shrubs at the lawn's far edge
      g = ctx.createLinearGradient(0, LAWN_Y - 20, 0, LAWN_Y + 70);
      g.addColorStop(0, 'rgba(6,16,10,0.88)'); g.addColorStop(1, 'rgba(6,16,10,0)');
      ctx.fillStyle = g; ctx.fillRect(0, LAWN_Y - 40, 1600, 170);
      ctx.restore();
    })();

    // 6. shadowy hollows inside the shrubbery
    ctx.globalCompositeOperation = 'multiply';
    for (i = 0; i < 80; i++) {
      var hx = rnd() * 1600, hy = rnd() * 1380, hr = 70 + rnd() * 170;
      if (densAt(hx, hy) > 0.52) continue;
      g = ctx.createRadialGradient(hx, hy, 0, hx, hy, hr);
      g.addColorStop(0, 'rgba(20,34,30,0.85)'); g.addColorStop(1, 'rgba(255,255,255,0)');
      ctx.fillStyle = g; ctx.fillRect(hx - hr, hy - hr, hr * 2, hr * 2);
    }
    ctx.globalCompositeOperation = 'source-over';

    castShadow = true;
    // 7. mid shrubs, three depth sub-layers from shaded interior to sunlit outside
    for (var sub = 0; sub < 3; sub++) {
      list = [];
      var tries = [1700, 1500, 1200][sub];
      for (i = 0; i < tries; i++) {
        var mx = rnd() * 1760 - 80, my = 120 + rnd() * 1300;
        var dn = densAt(mx + sub * 37, my - sub * 53);
        if (dn < [0.38, 0.45, 0.49][sub] + 0.10 * sstep(900, 300, my)) continue;
        if (sub > 0 && my < 1250 && (Math.abs(mx - 240) < 120 || Math.abs(mx - 1015) < 100 || Math.abs(mx - 1415) < 70) && rnd() < 0.8) continue;
        if (my > LAWN_Y + 30) continue;
        var ma = -1.5708 + (rnd() - 0.5) * (my > LAWN_Y - 230 ? 1.7 : 3.6);   // mostly reaching up and out, some drooping
        list.push(mx, my, ma, 96 + rnd() * 120, (rnd() - 0.5) * 0.8);
      }
      stems(list, 2.4, sub === 0 ? 'rgba(22,24,14,0.9)' : 'rgba(48,46,28,0.9)');
      glintP = [0, 0.05, 0.10][sub];
      for (k = 0; k < list.length; k += 5)
        sprig(list[k], list[k + 1], list[k + 2], list[k + 3], 8 + (rnd() * 5 | 0), 27 + rnd() * 20, [0.6, 0.9, 1.05][sub], [0.12, 0.16, 0.20][sub], [0.68, 0.94, 1][sub]);
      if (sub === 0) {
        base();
        branch(250, 900, -0.9, 620, 34, 5); branch(240, 1150, -2.5, 380, 26, 6);
        branch(1010, 760, -2.2, 560, 30, 7); branch(1030, 1000, -0.5, 520, 28, 8);
        branch(1400, 820, -2.0, 420, 22, 9);
        trunk(232, LAWN_Y + 32, -40, 150, 0.012, 11);
        trunk(1022, LAWN_Y + 22, -40, 112, -0.008, 23);
        trunk(1405, LAWN_Y + 18, -40, 78, 0.02, 37);
      }
    }

    // 8. low border plants along the lawn edge + branches hanging in from above
    list = [];
    for (i = 0; i < 230; i++) list.push(rnd() * 1700 - 50, LAWN_Y - 70 + rnd() * 70, -1.5708 + (rnd() - 0.5) * 1.7, 80 + rnd() * 90, (rnd() - 0.5) * 0.8);
    stems(list, 2.6, 'rgba(40,44,22,0.9)');
    glintP = 0.06;
    for (k = 0; k < list.length; k += 5) sprig(list[k], list[k + 1], list[k + 2], list[k + 3], 7 + (rnd() * 4 | 0), 36 + rnd() * 22, 1.0, 0.14, 1, 2);
    list = [];
    for (i = 0; i < 40; i++) list.push(rnd() * 1600, -50 + rnd() * 200, 1.5708 + (rnd() - 0.5) * 1.7, 200 + rnd() * 200, (rnd() - 0.5) * 0.7);
    stems(list, 4.5, 'rgba(30,27,19,0.95)');
    glintP = 0;
    for (k = 0; k < list.length; k += 5) sprig(list[k], list[k + 1], list[k + 2], list[k + 3], 8 + (rnd() * 4 | 0), 60 + rnd() * 34, 0.8, 0.08, 0.62);
    base();

    // 9. sunlight as a separate light map laid over everything above the lawn: flecks
    // cut across leaves and bark with soft penumbra edges, shade is cooler than sun
    (function () {
      var mw = 400, mh = 600, sc = document.createElement('canvas'), dc = document.createElement('canvas');
      sc.width = dc.width = mw; sc.height = dc.height = mh;
      var sx2 = sc.getContext('2d'), dx2 = dc.getContext('2d');
      var si = sx2.createImageData(mw, mh), di = dx2.createImageData(mw, mh), a = si.data, b = di.data, x, y, o = 0;
      for (y = 0; y < mh; y++) {
        var yd = y * 4 + 2, pr = profAt(yd) * (1 - sstep(LAWN_Y - 40, LAWN_Y + 20, yd));
        var gnd = sstep(LAWN_Y - 40, LAWN_Y + 20, yd);
        for (x = 0; x < mw; x++) {
          var dv = dappleAt(x * 4 + 2, yd) * pr, sh = 1 - dv;
          sh *= 1 - gnd;
          a[o] = 255 - 62 * sh; a[o + 1] = 255 - 50 * sh; a[o + 2] = 255 - 36 * sh; a[o + 3] = 255;
          b[o] = 58 * dv; b[o + 1] = 62 * dv; b[o + 2] = 26 * dv; b[o + 3] = 255; o += 4;
        }
      }
      sx2.putImageData(si, 0, 0); dx2.putImageData(di, 0, 0);
      ctx.globalCompositeOperation = 'multiply'; ctx.drawImage(sc, 0, 0, 1600, 2400);
      ctx.globalCompositeOperation = 'color-dodge'; ctx.drawImage(dc, 0, 0, 1600, 2400);
      ctx.globalCompositeOperation = 'source-over';
    })();

    // 9b. even out the large-scale brightness of the hedge. Leaf-level contrast stays, but
    // clump-to-clump differences shrink toward a smooth top-dark / bottom-light profile, as
    // in a real hedge in open shade; this is what keeps the defocused view creamy.
    (function () {
      var a = document.createElement('canvas'), b = document.createElement('canvas'), c2 = document.createElement('canvas');
      a.width = 800; a.height = 1200; b.width = 400; b.height = 600; c2.width = 200; c2.height = 300;
      var ax = a.getContext('2d'), bx = b.getContext('2d'), cx = c2.getContext('2d', { willReadFrequently: true });
      ax.drawImage(cv, offX, offY, 1600 * u, 2400 * u, 0, 0, 800, 1200); bx.drawImage(a, 0, 0, 400, 600); cx.drawImage(b, 0, 0, 200, 300);
      var d = cx.getImageData(0, 0, 200, 300).data, gw2 = 50, gh2 = 75, L = new Float32Array(gw2 * gh2), T2 = new Float32Array(gw2 * gh2), x, y, j, q, o;
      for (y = 0; y < 300; y++) for (x = 0; x < 200; x++) {
        o = (y * 200 + x) * 4;
        L[(y >> 2) * gw2 + (x >> 2)] += (0.2126 * Math.pow(d[o] / 255, 2.2) + 0.7152 * Math.pow(d[o + 1] / 255, 2.2) + 0.0722 * Math.pow(d[o + 2] / 255, 2.2)) / 16;
      }
      for (j = 0; j < 1; j++) {           // 3x3 box
        for (y = 0; y < gh2; y++) for (x = 0; x < gw2; x++) {
          var sum = 0, n = 0, yy, xx;
          for (yy = y - 1; yy <= y + 1; yy++) for (xx = x - 1; xx <= x + 1; xx++) if (yy >= 0 && yy < gh2 && xx >= 0 && xx < gw2) { sum += L[yy * gw2 + xx]; n++; }
          T2[y * gw2 + x] = sum / n;
        }
        L.set(T2);
      }
      var mc = document.createElement('canvas'), dc = document.createElement('canvas');
      mc.width = dc.width = gw2; mc.height = dc.height = gh2;
      var mx2 = mc.getContext('2d'), dx2 = dc.getContext('2d'), mi = mx2.createImageData(gw2, gh2), di = dx2.createImageData(gw2, gh2);
      for (y = 0; y < gh2; y++) {
        var yd = y * 32 + 16;
        var kk = EQ_K * sstep(180, 420, yd) * (1 - 0.5 * sstep(1050, 1300, yd)) * (1 - sstep(LAWN_Y - 60, LAWN_Y, yd));
        var tgt = yd < 640 ? EQ_T[0] + (EQ_T[1] - EQ_T[0]) * clamp((yd - 300) / 340, 0, 1) : yd < 1000 ? EQ_T[1] + (EQ_T[2] - EQ_T[1]) * (yd - 640) / 360 : EQ_T[2] + (EQ_T[3] - EQ_T[2]) * clamp((yd - 1000) / 385, 0, 1);
        for (x = 0; x < gw2; x++) {
          q = y * gw2 + x; o = q * 4;
          var ge = Math.pow(Math.pow(tgt / Math.max(L[q], 0.002), kk), 1 / 2.2);
          ge = clamp(ge, 0.45, 1.9);
          var mv = ge < 1 ? 255 * ge : 255, dv = ge > 1 ? 255 * (1 - 1 / ge) : 0;
          mi.data[o] = mi.data[o + 1] = mi.data[o + 2] = mv; mi.data[o + 3] = 255;
          di.data[o] = di.data[o + 1] = di.data[o + 2] = dv; di.data[o + 3] = 255;
        }
      }
      mx2.putImageData(mi, 0, 0); dx2.putImageData(di, 0, 0);
      base(); ctx.imageSmoothingEnabled = true; ctx.imageSmoothingQuality = 'high';
      ctx.globalCompositeOperation = 'multiply'; ctx.drawImage(mc, 0, 0, 1600, 2400);
      ctx.globalCompositeOperation = 'color-dodge'; ctx.drawImage(dc, 0, 0, 1600, 2400);
      ctx.globalCompositeOperation = 'source-over';
    })();

    // small halo around the strongest glints and the sky openings (lens flare / bloom)
    ctx.globalCompositeOperation = 'lighter';
    for (i = 0; i < glints.length; i += 4) {
      if (glints[i + 3] < 8) continue;
      var hx2 = glints[i] * 1600, hy2 = glints[i + 1] * 2400;
      g = ctx.createRadialGradient(hx2, hy2, 0, hx2, hy2, 9);
      g.addColorStop(0, 'rgba(210,220,170,0.30)'); g.addColorStop(1, 'rgba(210,220,170,0)');
      ctx.fillStyle = g; ctx.fillRect(hx2 - 9, hy2 - 9, 18, 18);
    }
    for (i = 0; i < skyList.length; i += 3) {
      var hr2 = skyList[i + 2] * 1.5;
      g = ctx.createRadialGradient(skyList[i], skyList[i + 1], 0, skyList[i], skyList[i + 1], hr2);
      g.addColorStop(0, 'rgba(150,170,180,0.16)'); g.addColorStop(1, 'rgba(150,170,180,0)');
      ctx.fillStyle = g; ctx.fillRect(skyList[i] - hr2, skyList[i + 1] - hr2, hr2 * 2, hr2 * 2);
    }

    // a little veiling haze in the air between the leaves
    g = ctx.createLinearGradient(0, 0, 0, 2400);
    g.addColorStop(0, 'rgb(9,11,14)'); g.addColorStop(0.6, 'rgb(6,8,9)'); g.addColorStop(1, 'rgb(3,4,4)');
    ctx.fillStyle = g; ctx.fillRect(0, 0, 1600, 2400);
    ctx.globalCompositeOperation = 'source-over';

    // 10. overall grade: the canopy's shade deepens toward the top, open light near the lawn
    ctx.globalCompositeOperation = 'multiply';
    g = ctx.createLinearGradient(0, 0, 0, 2400);
    g.addColorStop(0, 'rgb(170,190,184)'); g.addColorStop(0.26, 'rgb(196,212,204)'); g.addColorStop(0.44, 'rgb(232,240,234)'); g.addColorStop(0.56, 'rgb(255,255,255)'); g.addColorStop(1, 'rgb(255,255,255)');
    ctx.fillStyle = g; ctx.fillRect(0, 0, 1600, 2400);
    ctx.globalCompositeOperation = 'source-over';
    ctx.setTransform(1, 0, 0, 1, 0, 0);
    cv.glints = new Float32Array(glints);
    return cv;
  }

  // ---------------------------------------------------------------- noise
  // Static sensor grain: R = fine luma grain, A = slightly clumped grain,
  // G/B = low-frequency chroma blotches. Stored as gaussian/8 + 0.5.
  function makeNoise(w, h) {
    var n = w * h, out = new Uint8Array(n * 4), s = 0x9E3779B9 | 0, i, x, y;
    function g() { // approx gaussian, unit variance (sum of 4 uniforms)
      var a = 0, k;
      for (k = 0; k < 4; k++) { s ^= s << 13; s ^= s >>> 17; s ^= s << 5; a += (s >>> 0) / 4294967296; }
      return (a - 2) * 1.7320508;
    }
    function put(i4, v) { v = v * 32 + 128; out[i4] = v < 0 ? 0 : v > 255 ? 255 : v; }
    var white = new Float32Array(n);
    for (i = 0; i < n; i++) { white[i] = g(); put(i * 4, white[i]); }
    // clumped: 3x3 tent of fresh white noise, renormalised
    var w2 = new Float32Array(n);
    for (i = 0; i < n; i++) w2[i] = g();
    for (y = 0; y < h; y++) for (x = 0; x < w; x++) {
      var xm = x ? x - 1 : w - 1, xp = x < w - 1 ? x + 1 : 0, ym = (y ? y - 1 : h - 1) * w, yp = (y < h - 1 ? y + 1 : 0) * w, yc = y * w;
      var v = (4 * w2[yc + x] + 2 * (w2[yc + xm] + w2[yc + xp] + w2[ym + x] + w2[yp + x]) + w2[ym + xm] + w2[ym + xp] + w2[yp + xm] + w2[yp + xp]) / 16;
      put((yc + x) * 4 + 3, v * 2.67);
    }
    // chroma: two octaves of coarse noise (4px and 9px cells), smooth upsampling
    for (var ch = 1; ch <= 2; ch++) {
      var acc = new Float32Array(n), oct, cell, cw, chh, grid, amp;
      for (oct = 0; oct < 2; oct++) {
        cell = oct ? 9 : 4; amp = oct ? 0.6 : 0.8;
        cw = Math.ceil(w / cell) + 2; chh = Math.ceil(h / cell) + 2; grid = new Float32Array(cw * chh);
        for (i = 0; i < cw * chh; i++) grid[i] = g();
        for (y = 0; y < h; y++) {
          var fy = y / cell, y0 = fy | 0, ty = fy - y0; ty = ty * ty * (3 - 2 * ty);
          for (x = 0; x < w; x++) {
            var fx = x / cell, x0 = fx | 0, tx = fx - x0; tx = tx * tx * (3 - 2 * tx);
            var a0 = grid[y0 * cw + x0], a1 = grid[y0 * cw + x0 + 1], b0 = grid[(y0 + 1) * cw + x0], b1 = grid[(y0 + 1) * cw + x0 + 1];
            acc[y * w + x] += amp * ((a0 + (a1 - a0) * tx) * (1 - ty) + (b0 + (b1 - b0) * tx) * ty);
          }
        }
      }
      for (i = 0; i < n; i++) put(i * 4 + ch, acc[i] * 1.45);
    }
    return out;
  }

  // -------------------------------------------------------------- shaders
  var VS = '#version 300 es\nin vec2 aPos;uniform float uFlip;out vec2 vUv;\n' +
    'void main(){vUv=aPos*0.5+0.5;gl_Position=vec4(aPos.x,aPos.y*uFlip,0.,1.);}';
  var HEAD = '#version 300 es\nprecision highp float;precision highp int;\nin vec2 vUv;out vec4 o;\n' +
    'const float K=' + TONE_K.toFixed(3) + ';\n' +
    'vec3 toneF(vec3 x){vec3 t=max(x-K,0.)/(1.-K);return mix(x,K+(1.-K)*(1.-exp(-t)),step(K,x));}\n' +
    'vec3 toneInv(vec3 y){y=min(y,0.985);vec3 t=max(y-K,0.)/(1.-K);return mix(y,K-(1.-K)*log(1.-t),step(K,y));}\n';

  // background: sRGB canvas -> scene-linear HDR (inverse tone curve); near-white pixels (sky, glints) lifted further
  var FS_PREP_BG = HEAD + 'uniform sampler2D uTex;uniform float uBoost;\n' +
    'void main(){vec3 c=texelFetch(uTex,ivec2(gl_FragCoord.xy),0).rgb;c=toneInv(c);\n' +
    'float m=min(c.r,min(c.g,c.b));float g=smoothstep(0.22,1.5,m);c*=1.+uBoost*g*g;o=vec4(c,1.);}';
  // subject: straight sRGB -> premultiplied scene-linear
  var FS_PREP_SUB = HEAD + 'uniform sampler2D uTex;\n' +
    'void main(){vec4 c=texelFetch(uTex,ivec2(gl_FragCoord.xy),0);o=vec4(toneInv(c.rgb)*c.a,c.a);}';
  // disc (bokeh) blur of the background plane: Vogel spiral gather, mip-prefiltered taps
  var FS_BOKEH = HEAD + 'uniform sampler2D uBg;uniform vec2 uCenter;uniform float uInvScale;uniform vec2 uRad;uniform float uLod;uniform int uN;uniform vec2 uCat;\n' +
    'void main(){vec2 uv=uCenter+(vUv-uCenter)*uInvScale;vec2 cd=(vUv-0.5)*2.*uCat;\n' +
    'vec3 acc=vec3(0.);float ws=0.;vec2 d=vec2(1.,0.);const mat2 R=mat2(-0.7373688,0.6754903,-0.6754903,-0.7373688);float inv=1./float(uN);\n' +
    'for(int i=0;i<160;i++){if(i>=uN)break;float r=sqrt((float(i)+0.5)*inv);vec2 q=r*d;vec2 e=q+cd;\n' +
    'float w=1.-smoothstep(0.90,1.0,dot(e,e));acc+=w*textureLod(uBg,uv+q*uRad,uLod).rgb;ws+=w;d=R*d;}\n' +
    'o=vec4(acc/max(ws,1e-4),1.);}';
  // small fill blur that hides the tap pattern of the gather pass
  var FS_FILL = HEAD + 'uniform sampler2D uSrc;uniform vec2 uRad;\n' +
    'void main(){vec3 acc=vec3(0.);vec2 d=vec2(1.,0.);const mat2 R=mat2(-0.7373688,0.6754903,-0.6754903,-0.7373688);\n' +
    'for(int i=0;i<16;i++){float r=sqrt((float(i)+0.5)/16.);acc+=texture(uSrc,vUv+r*d*uRad).rgb;d=R*d;}o=vec4(acc/16.,1.);}';
  // joins the full-resolution (small disc) and half-resolution (large disc) bokeh paths with a crossfade
  var FS_MIX = HEAD + 'uniform sampler2D uA;uniform sampler2D uB;uniform float uMix;\n' +
    'void main(){vec3 a=uMix<1.?texture(uA,vUv).rgb:vec3(0.);vec3 b=uMix>0.?texture(uB,vUv).rgb:vec3(0.);o=vec4(mix(a,b,uMix),1.);}';
  // specular glints, drawn additively as crisp aperture-shaped discs (11 rounded blades, cat's-eye toward the corners)
  var VS_SPR = '#version 300 es\nin vec2 aPos;in vec4 aG;uniform vec2 uCenter;uniform float uScale;uniform vec2 uFrame;uniform float uR;uniform float uAreaK;\n' +
    'out vec2 vL;out vec2 vP;out float vRs;out float vI;\n' +
    'void main(){vec2 uv=uCenter+(aG.xy-uCenter)*uScale;float rg2=aG.z*uAreaK/3.14159265;float Rs=sqrt(uR*uR+rg2);\n' +
    'vRs=Rs;vI=aG.w*rg2/(Rs*Rs);vL=aPos*(Rs+1.5);vP=uv+vL/uFrame;gl_Position=vec4(vP*2.-1.,0.,1.);}';
  var FS_SPR = '#version 300 es\nprecision highp float;in vec2 vL;in vec2 vP;in float vRs;in float vI;out vec4 o;uniform vec2 uCat;uniform float uPoly;uniform vec3 uCol;\n' +
    'void main(){float d=length(vL);const float SEG=0.5711987;float a=mod(atan(vL.y,vL.x)+0.3,SEG)-SEG*0.5;\n' +
    'float rp=vRs*mix(1.,cos(SEG*0.5)/cos(a),uPoly);float m=clamp(rp+0.5-d,0.,1.);\n' +
    'vec2 q=-vL/vRs;vec2 cd=(vP-0.5)*2.*uCat;float m2=clamp((0.975-length(q+cd))*vRs+0.5,0.,1.);\n' +
        'o=vec4(uCol*(vI*m*m2),0.);}';
  // composite: blurred background + sharp subject (horizontal box blur when it moves)
  var FS_COMP = HEAD + 'uniform sampler2D uBok;uniform sampler2D uSub;uniform float uMotion;uniform int uMN;uniform float uMLod;\n' +
    'void main(){vec3 bg=texture(uBok,vUv).rgb;vec4 s=vec4(0.);\n' +
    'if(uMN<=1){s=texture(uSub,vUv);}else{float inv=1./float(uMN);\n' +
    'for(int i=0;i<48;i++){if(i>=uMN)break;float t=(float(i)+0.5)*inv-0.5;vec2 p=vec2(vUv.x+t*uMotion,vUv.y);\n' +
    's+=textureLod(uSub,p,uMLod)*(1.-smoothstep(1.0,1.6,p.x));}s*=inv;}\n' +
    'o=vec4(bg*(1.-s.a)+s.rgb,1.);}';
  // camera shake: whole frame smeared along a slightly curved diagonal path
  var FS_SHAKE = HEAD + 'uniform sampler2D uSrc;uniform vec2 uDir;uniform vec2 uPerp;uniform int uN;uniform float uLod;\n' +
    'void main(){vec3 acc=vec3(0.);float inv=1./float(uN);\n' +
    'for(int i=0;i<32;i++){if(i>=uN)break;float t=(float(i)+0.5)*inv-0.5;vec2 p=vUv+uDir*t+uPerp*(t*t-0.0833);\n' +
    'acc+=textureLod(uSrc,p,uLod).rgb;}o=vec4(acc*inv,1.);}';
  // sensor + camera processing: exposure, vignetting, noise, tone curve, sRGB
  var FS_FINAL = HEAD + 'uniform sampler2D uSrc;uniform sampler2D uNoise;uniform float uGain;uniform float uVig;uniform float uShotK;uniform float uReadK;uniform float uA2;uniform ivec2 uNS;\n' +
    'void main(){vec3 c=texture(uSrc,vUv).rgb;vec2 d=(vUv-0.5)*2.;float r2=(d.x*d.x*uA2+d.y*d.y)/(uA2+1.);\n' +
    'c=max(c,0.)*uGain*exp2(-uVig*r2*sqrt(r2));\n' +
    'ivec2 ip=ivec2(gl_FragCoord.xy);\n' +
    'vec4 n0=(texelFetch(uNoise,ip%uNS,0)-0.5)*8.;vec4 n1=(texelFetch(uNoise,(ip+ivec2(211,97))%uNS,0)-0.5)*8.;vec4 n2=(texelFetch(uNoise,(ip+ivec2(89,331))%uNS,0)-0.5)*8.;\n' +
    'float gl=0.74*n0.r+0.50*n0.a;vec3 fine=vec3(n1.r,n1.a,n2.r)*0.36;\n' +
    'vec3 chroma=n0.g*vec3(0.80,-0.55,0.70)+n0.b*vec3(-0.60,-0.05,0.95);\n' +
    // sigma^2 = shot^2 + read^2 (photon noise and read noise are independent)
    'float rd2=uReadK*uReadK;vec3 vr=c*uShotK+rd2;vec3 sg=sqrt(vr);\n' +
    // chroma blotches take a larger share where read noise dominates (the shadows); total variance stays 1 per channel
    'vec3 cb=mix(vec3(0.34),vec3(0.60),rd2/vr);const vec3 CW=vec3(1.0,0.305,1.3925);\n' +
    'vec3 nz=sqrt(max(1.-cb*cb*CW,0.05)/0.9272)*(gl+fine)+cb*chroma;\n' +
    // clipping at black would lift the average of dark, noisy areas: take the expected lift out first
    'vec3 z=c/sg;c-=1.5*0.39894*sg*exp(-1.2*z-0.36*z*z);\n' +
    'c=max(c+sg*nz,0.);\n' +
    // per-channel roll-off (channels clip one after another, like a real sensor/JPEG engine) ...
    'float L=dot(c,vec3(0.2126,0.7152,0.0722));vec3 t=toneF(c);\n' +
    // ... plus a pull toward white as the pixel blows out
    'float tl=dot(t,vec3(0.2126,0.7152,0.0722));float w=smoothstep(0.9,5.0,L);t=mix(t,vec3(mix(tl,1.,w)),w*0.85);\n' +
    't=clamp(t,0.,1.);vec3 s=mix(12.92*t,1.055*pow(t,vec3(1./2.4))-0.055,step(0.0031308,t));\n' +
    'o=vec4(s+n2.a*(0.35/255.),1.);}';
  var FS_LIST = [FS_PREP_BG, FS_PREP_SUB, FS_BOKEH, FS_FILL, FS_MIX, FS_COMP, FS_SHAKE, FS_FINAL];

  // ------------------------------------------------------------- renderer
  var SUBJECT_FILE = 'peacock.webp';
  // folder this script was loaded from, so assets resolve no matter which page includes it
  var SCRIPT_BASE = (function () {
    try { var s = document.currentScript && document.currentScript.src; return s ? s.split(/[?#]/)[0].replace(/[^\/]*$/, '') : ''; } catch (e) { return ''; }
  })();
  var CTX_ATTR = { alpha: false, antialias: false, depth: false, stencil: false, premultipliedAlpha: false, preserveDrawingBuffer: false, powerPreference: 'high-performance' };

  function loadImage(url) {
    return new Promise(function (res, rej) {
      var im = new Image();
      im.onload = function () { res(im); };
      im.onerror = function () { rej(new Error('RealCam: cannot load ' + url)); };
      im.src = url;
    });
  }
  function compile(gl, type, src) {
    var s = gl.createShader(type); gl.shaderSource(s, src); gl.compileShader(s);
    if (!gl.getShaderParameter(s, gl.COMPILE_STATUS)) throw new Error('RealCam shader: ' + gl.getShaderInfoLog(s));
    return s;
  }
  function link(gl, vs, fsSrc) {
    var p = gl.createProgram();
    gl.attachShader(p, vs); gl.attachShader(p, compile(gl, gl.FRAGMENT_SHADER, fsSrc));
    gl.bindAttribLocation(p, 0, 'aPos'); gl.bindAttribLocation(p, 1, 'aG'); gl.linkProgram(p);
    if (!gl.getProgramParameter(p, gl.LINK_STATUS)) throw new Error('RealCam link: ' + gl.getProgramInfoLog(p));
    var u = {}, n = gl.getProgramParameter(p, gl.ACTIVE_UNIFORMS), i;
    for (i = 0; i < n; i++) { var info = gl.getActiveUniform(p, i); u[info.name] = gl.getUniformLocation(p, info.name); }
    return { p: p, u: u };
  }
  // Everything that can fail is tried first on a throwaway canvas, so a rejection
  // leaves the caller's canvas untouched and free for a 2D fallback.
  var probeResult = null;
  function probe() {
    if (probeResult !== null) return probeResult;
    var c = document.createElement('canvas'), gl = null, ext, i;
    c.width = c.height = 8;
    try { gl = c.getContext('webgl2', CTX_ATTR); } catch (e) { gl = null; }
    if (!gl) return (probeResult = 'RealCam: WebGL2 unavailable');
    try {
      if (!gl.getExtension('EXT_color_buffer_float') && !gl.getExtension('EXT_color_buffer_half_float')) throw new Error('RealCam: float render targets unavailable');
      var t = gl.createTexture(); gl.bindTexture(gl.TEXTURE_2D, t);
      gl.texImage2D(gl.TEXTURE_2D, 0, gl.RGBA16F, 8, 8, 0, gl.RGBA, gl.HALF_FLOAT, null);
      var f = gl.createFramebuffer(); gl.bindFramebuffer(gl.FRAMEBUFFER, f);
      gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, t, 0);
      if (gl.checkFramebufferStatus(gl.FRAMEBUFFER) !== gl.FRAMEBUFFER_COMPLETE) throw new Error('RealCam: float render targets unavailable');
      var vs = compile(gl, gl.VERTEX_SHADER, VS);
      for (i = 0; i < FS_LIST.length; i++) link(gl, vs, FS_LIST[i]);
      link(gl, compile(gl, gl.VERTEX_SHADER, VS_SPR), FS_SPR);
      probeResult = '';
    } catch (err) { probeResult = String(err && err.message || err); }
    ext = gl.getExtension('WEBGL_lose_context'); if (ext) ext.loseContext();
    return probeResult;
  }

  // NOTE: the canvas passed in must be RealCam's own. A canvas that already has a 2D
  // context cannot get a WebGL one (create rejects and leaves it alone), and once
  // create has resolved the canvas can no longer give a 2D context.
  function create(canvas, opts) {
    opts = opts || {};
    var base = (opts.base !== undefined && opts.base !== null) ? String(opts.base) : SCRIPT_BASE;
    var perr;
    try { perr = probe(); } catch (e0) { perr = 'RealCam: WebGL2 unavailable'; }
    if (perr) return Promise.reject(new Error(perr));

    return loadImage(base + SUBJECT_FILE).then(function (img) {
      var bgCanvas = opts.background || makeBackground(BGW, BGH);
      var noise = makeNoise(W, H);
      var glintData = (bgCanvas.glints && bgCanvas.glints.length >= 4) ? bgCanvas.glints : null;
      var attr = {}, ka, gl = null;
      for (ka in CTX_ATTR) attr[ka] = CTX_ATTR[ka];
      attr.preserveDrawingBuffer = !!opts.preserveDrawingBuffer;
      try { gl = canvas.getContext('webgl2', attr); } catch (e1) { gl = null; }
      if (!gl) throw new Error('RealCam: no WebGL2 context on this canvas (it needs a canvas of its own, without a 2D context)');
      canvas.width = W; canvas.height = H;
      gl.getExtension('EXT_color_buffer_float') || gl.getExtension('EXT_color_buffer_half_float');

      var R = { size: { w: W, h: H }, canvas: canvas, gl: gl, background: bgCanvas, lost: false };
      var G = null;                       // GL objects (rebuilt after context loss)
      var last = null, key = '', kBlur = -1, kScale = -1, kF = -1;
      var P = {};                         // scratch params (no per-frame allocation)

      function prog(fs, vs) { return link(gl, vs || G.vs, fs); }
      function tex(w, h, internal, format, type, data, filterMin, filterMag) {
        var t = gl.createTexture(); gl.bindTexture(gl.TEXTURE_2D, t);
        if (data && !(data instanceof Uint8Array)) gl.texImage2D(gl.TEXTURE_2D, 0, internal, format, type, data);
        else gl.texImage2D(gl.TEXTURE_2D, 0, internal, w, h, 0, format, type, data || null);
        gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MIN_FILTER, filterMin); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_MAG_FILTER, filterMag || gl.LINEAR);
        gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_S, gl.CLAMP_TO_EDGE); gl.texParameteri(gl.TEXTURE_2D, gl.TEXTURE_WRAP_T, gl.CLAMP_TO_EDGE);
        return t;
      }
      function target(w, h, mips) {
        var t = tex(w, h, gl.RGBA16F, gl.RGBA, gl.HALF_FLOAT, null, mips ? gl.LINEAR_MIPMAP_LINEAR : gl.LINEAR);
        if (mips) gl.generateMipmap(gl.TEXTURE_2D);
        var f = gl.createFramebuffer(); gl.bindFramebuffer(gl.FRAMEBUFFER, f);
        gl.framebufferTexture2D(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0, gl.TEXTURE_2D, t, 0);
        if (gl.checkFramebufferStatus(gl.FRAMEBUFFER) !== gl.FRAMEBUFFER_COMPLETE) throw new Error('RealCam: framebuffer incomplete');
        return { t: t, f: f, w: w, h: h };
      }
      function pass(pg, tgt, flip) {
        gl.bindFramebuffer(gl.FRAMEBUFFER, tgt ? tgt.f : null);
        gl.viewport(0, 0, tgt ? tgt.w : W, tgt ? tgt.h : H);
        gl.useProgram(pg.p); if (pg.u.uFlip) gl.uniform1f(pg.u.uFlip, flip ? -1 : 1);
      }
      function bind(unit, t) { gl.activeTexture(gl.TEXTURE0 + unit); gl.bindTexture(gl.TEXTURE_2D, t); }
      function draw() { gl.drawArrays(gl.TRIANGLES, 0, 3); }

      function init() {
        G = {};
        gl.disable(gl.DEPTH_TEST); gl.disable(gl.BLEND); gl.disable(gl.DITHER);
        gl.pixelStorei(gl.UNPACK_FLIP_Y_WEBGL, false);
        gl.pixelStorei(gl.UNPACK_PREMULTIPLY_ALPHA_WEBGL, false);
        gl.pixelStorei(gl.UNPACK_COLORSPACE_CONVERSION_WEBGL, gl.NONE);
        gl.pixelStorei(gl.UNPACK_ALIGNMENT, 1);
        G.vs = compile(gl, gl.VERTEX_SHADER, VS);
        var vb = gl.createBuffer();
        G.vaoSpr = gl.createVertexArray(); G.vaoFs = gl.createVertexArray();
        gl.bindVertexArray(G.vaoSpr);
        gl.bindBuffer(gl.ARRAY_BUFFER, vb);
        gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([-1, -1, 3, -1, -1, 3]), gl.STATIC_DRAW);
        gl.enableVertexAttribArray(0); gl.vertexAttribPointer(0, 2, gl.FLOAT, false, 0, 0);
        G.nGlints = 0;
        if (glintData) {
          var gb = gl.createBuffer(); gl.bindBuffer(gl.ARRAY_BUFFER, gb);
          gl.bufferData(gl.ARRAY_BUFFER, glintData, gl.STATIC_DRAW);
          gl.enableVertexAttribArray(1); gl.vertexAttribPointer(1, 4, gl.FLOAT, false, 0, 0); gl.vertexAttribDivisor(1, 1);
          G.nGlints = (glintData.length / 4) | 0;
        }
        gl.bindVertexArray(G.vaoFs);
        gl.bindBuffer(gl.ARRAY_BUFFER, vb);
        gl.enableVertexAttribArray(0); gl.vertexAttribPointer(0, 2, gl.FLOAT, false, 0, 0);
        G.pPrepBg = prog(FS_PREP_BG); G.pPrepSub = prog(FS_PREP_SUB); G.pBokeh = prog(FS_BOKEH); G.pFill = prog(FS_FILL); G.pMix = prog(FS_MIX);
        G.pComp = prog(FS_COMP); G.pShake = prog(FS_SHAKE); G.pFinal = prog(FS_FINAL);
        G.pSpr = prog(FS_SPR, compile(gl, gl.VERTEX_SHADER, VS_SPR));

        var bw = bgCanvas.width, bh = bgCanvas.height;
        // background -> HDR with mip chain
        var tb = tex(bw, bh, gl.SRGB8_ALPHA8, gl.RGBA, gl.UNSIGNED_BYTE, bgCanvas, gl.NEAREST, gl.NEAREST);
        G.bg = target(bw, bh, true);
        pass(G.pPrepBg, G.bg); bind(0, tb); gl.uniform1i(G.pPrepBg.u.uTex, 0); gl.uniform1f(G.pPrepBg.u.uBoost, BG_BOOST); draw();
        bind(0, G.bg.t); gl.generateMipmap(gl.TEXTURE_2D);
        gl.deleteTexture(tb);
        // subject -> premultiplied HDR with mip chain
        var ts = tex(W, H, gl.SRGB8_ALPHA8, gl.RGBA, gl.UNSIGNED_BYTE, img, gl.NEAREST, gl.NEAREST);
        G.sub = target(W, H, true);
        pass(G.pPrepSub, G.sub); bind(0, ts); gl.uniform1i(G.pPrepSub.u.uTex, 0); draw();
        bind(0, G.sub.t); gl.generateMipmap(gl.TEXTURE_2D);
        gl.deleteTexture(ts);
        G.noise = tex(W, H, gl.RGBA8, gl.RGBA, gl.UNSIGNED_BYTE, noise, gl.NEAREST, gl.NEAREST);
        G.bokF = target(W, H, false);                 // finished bokeh plane (cached between frames)
        G.bokA = target(W / 2, H / 2, false); G.bokB = target(W / 2, H / 2, false);   // half-res gather + fill
        G.scene = target(W, H, true);
        G.scene2 = target(W, H, false);               // shake output; also scratch for the full-res gather
        key = '';
      }

      function gather(out, N, minStep, Rpx, bgScale, cat) {
        var pg = G.pBokeh, texPerPx = (bgCanvas.height / H) / bgScale;
        var spacing = Rpx * Math.sqrt(Math.PI / N);
        var lod = Math.max(0, Math.log(Math.max(spacing * 0.85, minStep) * texPerPx) / Math.LN2);
        pass(pg, out); bind(0, G.bg.t);
        gl.uniform1i(pg.u.uBg, 0); gl.uniform2f(pg.u.uCenter, ZOOM_CX, ZOOM_CY); gl.uniform1f(pg.u.uInvScale, 1 / bgScale);
        gl.uniform2f(pg.u.uRad, Rpx / W / bgScale, Rpx / H / bgScale); gl.uniform1f(pg.u.uLod, lod); gl.uniform1i(pg.u.uN, N);
        gl.uniform2f(pg.u.uCat, cat * W / DIAG, cat * H / DIAG);
        draw();
        return spacing;
      }
      function renderBokeh(bgBlur, bgScale, fnum) {
        var Dpx = bgBlur * H, Rpx = Dpx * 0.5;
        var stops = 2 * Math.log(fnum / 2.8284) / Math.LN2;       // stops down from f/2.8
        var cat = 0.34 * clamp(1 - stops / 1.6, 0, 1);            // cat's-eye strength in the corners
        var mixT = sstep(12, 18, Dpx), pg, sp;
        // small discs at full resolution, large ones at half resolution, crossfaded in between
        if (mixT < 1) gather(G.scene2, 72, 1, Rpx, bgScale, cat);
        if (mixT > 0) {
          sp = gather(G.bokA, Dpx > 40 ? 160 : 128, 2, Rpx, bgScale, cat);
          pg = G.pFill; pass(pg, G.bokB); bind(0, G.bokA.t); gl.uniform1i(pg.u.uSrc, 0);
          var fr = Math.max(sp * 0.55, 1.0);
          gl.uniform2f(pg.u.uRad, fr / W, fr / H); draw();
        }
        pg = G.pMix; pass(pg, G.bokF); bind(0, G.scene2.t); bind(1, G.bokB.t);
        gl.uniform1i(pg.u.uA, 0); gl.uniform1i(pg.u.uB, 1); gl.uniform1f(pg.u.uMix, mixT); draw();
        // glints: crisp discs straight into the full-resolution plane
        if (G.nGlints) {
          pg = G.pSpr; pass(pg, G.bokF);
          var ak = (W / 1600) * bgScale;
          gl.uniform2f(pg.u.uCenter, ZOOM_CX, ZOOM_CY); gl.uniform1f(pg.u.uScale, bgScale); gl.uniform2f(pg.u.uFrame, W, H);
          gl.uniform1f(pg.u.uR, Rpx); gl.uniform1f(pg.u.uAreaK, ak * ak);
          gl.uniform2f(pg.u.uCat, cat * W / DIAG, cat * H / DIAG);
          gl.uniform1f(pg.u.uPoly, 0.75 * clamp(stops / 1.5, 0, 1));
          gl.uniform3f(pg.u.uCol, 1.0, 0.95, 0.80);
          gl.bindVertexArray(G.vaoSpr);
          gl.enable(gl.BLEND); gl.blendFunc(gl.ONE, gl.ONE);
          gl.drawArraysInstanced(gl.TRIANGLES, 0, 3, G.nGlints);
          gl.disable(gl.BLEND);
          gl.bindVertexArray(G.vaoFs);
        }
      }

      R.render = function (p) {
        var k;
        if (R.lost || !G) { last = last || {}; for (k in DEFAULTS) last[k] = (p && typeof p[k] === 'number' && isFinite(p[k])) ? p[k] : DEFAULTS[k]; return; }
        for (k in DEFAULTS) P[k] = (p && typeof p[k] === 'number' && isFinite(p[k])) ? p[k] : DEFAULTS[k];
        if (!last) last = {};
        for (k in DEFAULTS) last[k] = P[k];
        var bgBlur = clamp(P.bgBlur, 0, 0.25), bgScale = clamp(P.bgScale, 1, 8), fnum = clamp(P.fnum, 1, 64);
        var iso = clamp(P.iso, 25, 409600), ev = clamp(P.ev, -16, 16);
        var motion = Math.max(0, P.motion), shake = clamp(P.shake, 0, 1);

        // 1. bokeh (cached while the lens settings stay put)
        if (key === '' || bgBlur !== kBlur || bgScale !== kScale || fnum !== kF) { renderBokeh(bgBlur, bgScale, fnum); kBlur = bgBlur; kScale = bgScale; kF = fnum; key = 'ok'; }

        // 2. composite subject over background
        var pg = G.pComp, mpx = motion * H, mn = 1, mlod = 0;
        if (mpx > 0.75) { mn = clamp(Math.ceil(mpx / 1.25) + 1, 3, 48); mlod = Math.max(0, Math.log(mpx / mn) / Math.LN2 - 0.3); }
        pass(pg, G.scene); bind(0, G.bokF.t); bind(1, G.sub.t);
        gl.uniform1i(pg.u.uBok, 0); gl.uniform1i(pg.u.uSub, 1);
        gl.uniform1f(pg.u.uMotion, mpx / W); gl.uniform1i(pg.u.uMN, mn); gl.uniform1f(pg.u.uMLod, mlod);
        draw();
        var src = G.scene;

        // 3. camera shake
        var spx = shake * H;
        if (spx > 0.75) {
          var sn = clamp(Math.ceil(spx / 1.25) + 1, 3, 32), slod = Math.max(0, Math.log(spx / sn) / Math.LN2 - 0.3);
          bind(0, G.scene.t);
          if (slod > 0) gl.generateMipmap(gl.TEXTURE_2D);
          pg = G.pShake; pass(pg, G.scene2); gl.uniform1i(pg.u.uSrc, 0);
          // fixed direction about 17 degrees off horizontal, with a slight hook
          gl.uniform2f(pg.u.uDir, 0.956 * spx / W, -0.292 * spx / H);
          gl.uniform2f(pg.u.uPerp, 0.292 * spx * 0.55 / W, 0.956 * spx * 0.55 / H);
          gl.uniform1i(pg.u.uN, sn); gl.uniform1f(pg.u.uLod, slod);
          draw();
          src = G.scene2;
        }

        // 4. sensor and camera processing, to the canvas
        pg = G.pFinal; pass(pg, null, true); bind(0, src.t); bind(1, G.noise);
        gl.uniform1i(pg.u.uSrc, 0); gl.uniform1i(pg.u.uNoise, 1);
        var NFp = NF900 * (900 / H) * (900 / H);
        var st = 2 * Math.log(fnum / 2.8284) / Math.LN2;
        var vig = st <= 0 ? 0.7 : st <= 1 ? 0.7 - 0.4 * st : st <= 2 ? 0.3 * (2 - st) : 0;
        gl.uniform1f(pg.u.uGain, Math.pow(2, ev)); gl.uniform1f(pg.u.uVig, vig);
        gl.uniform1f(pg.u.uShotK, iso / (100 * NFp)); gl.uniform1f(pg.u.uReadK, RN * iso / (100 * NFp));
        gl.uniform1f(pg.u.uA2, (W / H) * (W / H)); gl.uniform2i(pg.u.uNS, W, H);
        draw();
      };

      // Block until the GPU has really finished (for timing readouts only).
      var px1 = new Uint8Array(4);
      R.finish = function () { if (!R.lost && G) { gl.bindFramebuffer(gl.FRAMEBUFFER, null); gl.readPixels(0, 0, 1, 1, gl.RGBA, gl.UNSIGNED_BYTE, px1); } };
      R.invalidate = function () { key = ''; };
      R.destroy = function () {
        canvas.removeEventListener('webglcontextlost', onLost); canvas.removeEventListener('webglcontextrestored', onRestored);
        var ext = gl.getExtension('WEBGL_lose_context'); G = null; R.lost = true; if (ext) ext.loseContext();
      };

      function onLost(e) { e.preventDefault(); R.lost = true; G = null; }
      function onRestored() {
        try {
          gl.getExtension('EXT_color_buffer_float') || gl.getExtension('EXT_color_buffer_half_float');
          init(); R.lost = false; if (last) R.render(last);
        } catch (err) { if (window.console) console.error(err); }
      }
      canvas.addEventListener('webglcontextlost', onLost, false);
      canvas.addEventListener('webglcontextrestored', onRestored, false);

      init();
      return R;
    });
  }

  var RealCam = {
    create: create,
    makeBackground: makeBackground,
    eye: { x: 0.418, y: 0.372 },
    baseUrl: SCRIPT_BASE,                       // folder of this script
    subjectFile: SUBJECT_FILE,
    subjectUrl: SCRIPT_BASE + SUBJECT_FILE,     // complete URL of the cut-out; use as is, do not prefix
    zoomCenter: { x: ZOOM_CX, y: ZOOM_CY },
    defaults: DEFAULTS,
    size: { w: W, h: H }
  };
  window.RealCam = RealCam;
})();
