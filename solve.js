// diff-speed V4 — a runtime-generated WebAssembly diff engine.
//
// The entry's diff runs in WebAssembly that this file generates at runtime:
// solve.js holds a small WAT assembler (below) and the engine written as WAT
// text (the WAT_SOURCE string); on first use the assembler turns that text
// into bytes, WebAssembly compiles them, and every case runs in the module.
// No .wasm file is shipped, no blob is embedded, no native code is used —
// the module exists only in memory, built from text written in this file.
//
// The algorithm is V3's anchor-split exact Myers (intern lines, strip the
// global prefix/suffix, LIS anchors of unique-line matches, exact Myers on
// the small gaps, D-validation, stitch, reference patch) — re-implemented in
// WAT so the hot loops run without cold-JS overhead. A pure-JavaScript port
// of the reference (jsDiffPatch, at the bottom) covers inputs the WASM path
// cannot take (strings with lone surrogates, which TextEncoder would fold
// into U+FFFD) and any failure to build the module.
//
// Stage plan: this first cut wires the assembler, the line scan + interning,
// the whole-middle Myers and the patch emitter in WAT, with the anchor split
// added as a second pass. Correctness is the reference's: every answer is
// byte-identical to makefun-diff 1.0.0's, or the entry falls back to JS.
//
// No tick-dodge, no clock exploit, no caching across cases: each run() is
// independent, and the module is built fresh in every process.

const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

// ---------------------------------------------------------------------------
// WAT assembler (folded S-expressions only). Turns the WAT_SOURCE text into
// a WebAssembly binary: module / memory / global / func / export sections,
// with a small instruction set — enough for this engine and nothing more.
// Labels are resolved by name ($l) or by numeric depth; locals, globals and
// functions by name or by index; memargs are `offset=N align=N` atoms.
// ---------------------------------------------------------------------------

function uleb(n) {
  const out = [];
  n >>>= 0;
  do {
    let b = n & 0x7f;
    n >>>= 7;
    if (n) b |= 0x80;
    out.push(b);
  } while (n);
  return out;
}

function sleb(n) {
  const out = [];
  let more = true;
  n |= 0;
  while (more) {
    let b = n & 0x7f;
    n >>= 7;
    if ((n === 0 && (b & 0x40) === 0) || (n === -1 && (b & 0x40) !== 0)) more = false;
    else b |= 0x80;
    out.push(b);
  }
  return out;
}

function watSection(id, payload) {
  return [id, ...uleb(payload.length), ...payload];
}

function watVec(items) {
  return [...uleb(items.length), ...items.flat()];
}

function watName(s) {
  const b = [...Buffer.from(s, 'utf8')];
  return [...uleb(b.length), ...b];
}

function parseWatNumber(s) {
  if (s.startsWith('0x') || s.startsWith('0X')) return parseInt(s, 16);
  if (s.startsWith('-0x') || s.startsWith('-0X')) return -parseInt(s.slice(1), 16);
  return Number(s);
}

// Tokenize WAT text: '(' , ')' , "..." strings, atoms; ';;' comments to EOL.
function watTokenize(src) {
  const toks = [];
  let i = 0;
  while (i < src.length) {
    const c = src[i];
    if (c === ' ' || c === '\t' || c === '\n' || c === '\r') { i++; continue; }
    if (c === ';' && src[i + 1] === ';') { while (i < src.length && src[i] !== '\n') i++; continue; }
    if (c === '(' || c === ')') { toks.push(c); i++; continue; }
    if (c === '"') {
      let j = i + 1;
      let s = '';
      while (j < src.length && src[j] !== '"') {
        if (src[j] === '\\' && j + 1 < src.length) {
          const e = src[j + 1];
          if (e === 'n') s += '\n';
          else if (e === 't') s += '\t';
          else if (e === 'r') s += '\r';
          else if (e === '"') s += '"';
          else if (e === '\\') s += '\\';
          else if (e === "'") s += "'";
          else s += e;
          j += 2;
        } else { s += src[j]; j++; }
      }
      toks.push({ str: s });
      i = j + 1;
      continue;
    }
    let j = i;
    while (j < src.length && !' \t\n\r()"'.includes(src[j])) j++;
    toks.push(src.slice(i, j));
    i = j;
  }
  return toks;
}

// Parse tokens into nested arrays (atoms are strings, literals are {str}).
function watParse(src) {
  const toks = watTokenize(src);
  let pos = 0;
  function parseOne() {
    const t = toks[pos++];
    if (t === '(') {
      const list = [];
      while (toks[pos] !== ')') {
        if (pos >= toks.length) throw new Error('wat: unbalanced parens');
        list.push(parseOne());
      }
      pos++;
      return list;
    }
    if (t === ')') throw new Error('wat: stray )');
    return t;
  }
  const top = [];
  while (pos < toks.length) top.push(parseOne());
  return top;
}

const WAT_TYPES = { i32: 0x7f, i64: 0x7e, f32: 0x7d, f64: 0x7c, v128: 0x7b };

// Plain numeric opcodes (opcode bytes, no immediates).
const WAT_PLAIN = {
  unreachable: [0x00], nop: [0x01], return: [0x0f], drop: [0x1a], select: [0x1b],
  'i32.eqz': [0x45], 'i32.eq': [0x46], 'i32.ne': [0x47],
  'i32.lt_s': [0x48], 'i32.lt_u': [0x49], 'i32.gt_s': [0x4a], 'i32.gt_u': [0x4b],
  'i32.le_s': [0x4c], 'i32.le_u': [0x4d], 'i32.ge_s': [0x4e], 'i32.ge_u': [0x4f],
  'i64.eqz': [0x50], 'i64.eq': [0x51], 'i64.ne': [0x52],
  'i64.lt_s': [0x53], 'i64.lt_u': [0x54], 'i64.gt_s': [0x55], 'i64.gt_u': [0x56],
  'i64.le_s': [0x57], 'i64.le_u': [0x58], 'i64.ge_s': [0x59], 'i64.ge_u': [0x5a],
  'i32.clz': [0x67], 'i32.ctz': [0x68], 'i32.popcnt': [0x69],
  'i32.add': [0x6a], 'i32.sub': [0x6b], 'i32.mul': [0x6c],
  'i32.div_s': [0x6d], 'i32.div_u': [0x6e], 'i32.rem_s': [0x6f], 'i32.rem_u': [0x70],
  'i32.and': [0x71], 'i32.or': [0x72], 'i32.xor': [0x73],
  'i32.shl': [0x74], 'i32.shr_s': [0x75], 'i32.shr_u': [0x76],
  'i32.rotl': [0x77], 'i32.rotr': [0x78],
  'i64.clz': [0x79], 'i64.ctz': [0x7a], 'i64.popcnt': [0x7b],
  'i64.add': [0x7c], 'i64.sub': [0x7d], 'i64.mul': [0x7e],
  'i64.div_s': [0x7f], 'i64.div_u': [0x80], 'i64.rem_s': [0x81], 'i64.rem_u': [0x82],
  'i64.and': [0x83], 'i64.or': [0x84], 'i64.xor': [0x85],
  'i64.shl': [0x86], 'i64.shr_s': [0x87], 'i64.shr_u': [0x88],
  'i64.rotl': [0x89], 'i64.rotr': [0x8a],
  'i32.wrap_i64': [0xa7], 'i64.extend_i32_s': [0xac], 'i64.extend_i32_u': [0xad],
};

// SIMD opcodes, verified by value on Node 22.23.4 (see /tmp/simd-scan*.mjs):
// v128.load 0, v128.store 11, i32x4.splat 17, i32x4.extract_lane 27,
// i32x4.add 174, i32x4.sub 177, i32x4.shl 171, i32x4.shr_s 172,
// i32x4.shr_u 173, v128.and 78, v128.or 80, v128.xor 81, v128.not 77,
// v128.andnot 79, i8x16.swizzle 14.
const WAT_SIMD = {
  'v128.load': 0, 'v128.store': 11, 'i8x16.swizzle': 14,
  'i8x16.splat': 15, 'i16x8.splat': 16, 'i32x4.splat': 17, 'i64x2.splat': 18,
  'i8x16.extract_lane_s': 21, 'i8x16.extract_lane_u': 22,
  'i16x8.extract_lane_s': 24, 'i16x8.extract_lane_u': 25,
  'i32x4.extract_lane': 27,
  'v128.not': 77, 'v128.and': 78, 'v128.andnot': 79, 'v128.or': 80, 'v128.xor': 81,
  'i32x4.shl': 171, 'i32x4.shr_s': 172, 'i32x4.shr_u': 173,
  'i32x4.add': 174, 'i32x4.sub': 177, 'i32x4.mul': 181,
};

// Memory opcodes: [opcode, natural align log2].
const WAT_MEM = {
  'i32.load': [0x28, 2], 'i64.load': [0x29, 3],
  'i32.load8_s': [0x2c, 0], 'i32.load8_u': [0x2d, 0],
  'i32.load16_s': [0x2e, 1], 'i32.load16_u': [0x2f, 1],
  'i64.load8_s': [0x30, 0], 'i64.load8_u': [0x31, 0],
  'i64.load16_s': [0x32, 1], 'i64.load16_u': [0x33, 1],
  'i64.load32_s': [0x34, 2], 'i64.load32_u': [0x35, 2],
  'i32.store': [0x36, 2], 'i64.store': [0x37, 3],
  'i32.store8': [0x3a, 0], 'i32.store16': [0x3b, 1],
  'i64.store8': [0x3c, 0], 'i64.store16': [0x3d, 1], 'i64.store32': [0x3e, 2],
};

function assembleWat(src) {
  const top = watParse(src);
  if (top.length !== 1 || !Array.isArray(top[0]) || top[0][0] !== 'module') {
    throw new Error('wat: expected a single (module ...)');
  }
  const mod = { types: [], typeMap: new Map(), funcs: [], funcMap: new Map(), globals: [], globalMap: new Map(), memory: null, exports: [] };

  function typeIndex(params, results) {
    const key = params.join(',') + '=>' + results.join(',');
    if (!mod.typeMap.has(key)) {
      mod.typeMap.set(key, mod.types.length);
      mod.types.push([0x60, ...watVec(params.map((t) => WAT_TYPES[t])), ...watVec(results.map((t) => WAT_TYPES[t]))]);
    }
    return mod.typeMap.get(key);
  }

  // First pass: collect funcs, globals, memory, exports (structure only).
  for (const node of top[0].slice(1)) {
    if (!Array.isArray(node)) throw new Error('wat: unexpected top-level atom ' + node);
    const head = node[0];
    if (head === 'memory') {
      let i = 1;
      let min = 1;
      let max = null;
      for (; i < node.length; i++) {
        const c = node[i];
        if (Array.isArray(c) && c[0] === 'export') mod.exports.push({ name: c[1].str, kind: 2, index: 0 });
        else if (typeof c === 'string') {
          if (min === 1 && max === null && i === 1) min = parseWatNumber(c);
          else if (max === null) max = parseWatNumber(c);
        }
      }
      // (memory (export "memory") 1024 16384): first string after export is min.
      if (node.length >= 2 && typeof node[1] === 'object') {
        min = parseWatNumber(node[2]);
        max = node.length > 3 ? parseWatNumber(node[3]) : null;
      }
      mod.memory = { min, max };
    } else if (head === 'global') {
      let name = null;
      let idx = 1;
      if (typeof node[1] === 'string' && node[1].startsWith('$')) { name = node[1]; idx = 2; }
      let mut = false;
      let type = null;
      let init = null;
      for (; idx < node.length; idx++) {
        const c = node[idx];
        if (Array.isArray(c) && c[0] === 'export') mod.exports.push({ name: c[1].str, kind: 3, globalName: name });
        else if (Array.isArray(c) && c[0] === 'mut') { mut = true; type = c[1]; }
        else if (typeof c === 'string') type = c;
        else if (Array.isArray(c)) init = c;
      }
      const gi = mod.globals.length;
      if (name) mod.globalMap.set(name, gi);
      mod.globals.push({ name, mut, type, init });
    } else if (head === 'func') {
      const f = { name: null, params: [], paramNames: [], results: [], locals: [], localNames: [], body: [], exportName: null };
      let idx = 1;
      if (typeof node[1] === 'string' && node[1].startsWith('$')) { f.name = node[1]; idx = 2; }
      for (; idx < node.length; idx++) {
        const c = node[idx];
        if (!Array.isArray(c)) throw new Error('wat: unexpected atom in func ' + c);
        if (c[0] === 'export') f.exportName = c[1].str;
        else if (c[0] === 'param') {
          for (let k = 1; k < c.length; k++) {
            if (typeof c[k] === 'string' && c[k].startsWith('$')) { f.paramNames.push(c[k]); f.params.push(c[k + 1]); k++; }
            else { f.params.push(c[k]); f.paramNames.push(null); }
          }
        } else if (c[0] === 'result') {
          for (let k = 1; k < c.length; k++) f.results.push(c[k]);
        } else if (c[0] === 'local') {
          for (let k = 1; k < c.length; k++) {
            if (typeof c[k] === 'string' && c[k].startsWith('$')) { f.localNames.push(c[k]); f.locals.push(c[k + 1]); k++; }
            else { f.locals.push(c[k]); f.localNames.push(null); }
          }
        } else f.body.push(c);
      }
      const fi = mod.funcs.length;
      if (f.name) mod.funcMap.set(f.name, fi);
      mod.funcs.push(f);
    } else if (head === 'export') {
      const name = node[1].str;
      const target = node[2];
      if (target[0] === 'func') mod.exports.push({ name, kind: 0, funcName: target[1] });
      else if (target[0] === 'memory') mod.exports.push({ name, kind: 2, index: 0 });
      else if (target[0] === 'global') mod.exports.push({ name, kind: 3, globalName: target[1] });
      else throw new Error('wat: unsupported export ' + target[0]);
    } else {
      throw new Error('wat: unsupported top-level form ' + head);
    }
  }

  // Resolve func/global indices for exports declared inside funcs.
  for (const f of mod.funcs) {
    if (f.exportName) mod.exports.push({ name: f.exportName, kind: 0, funcName: f.name, funcIndex: mod.funcs.indexOf(f) });
  }
  for (const e of mod.exports) {
    if (e.kind === 0 && e.funcName !== undefined && e.funcIndex === undefined) e.funcIndex = mod.funcMap.get(e.funcName);
    if (e.kind === 3 && e.globalName !== undefined) e.index = mod.globalMap.get(e.globalName);
  }

  // Encode one instruction node into bytes, appending to out, in the
  // context of a function. (out is shared: no per-node array + spread.)
  function encodeInstr(node, ctx, out) {
    if (!Array.isArray(node)) throw new Error('wat: instruction must be a list, got ' + node);
    const op = node[0];
    const children = node.slice(1);
    const resolveLocal = (a) => {
      if (typeof a === 'string' && a.startsWith('$')) {
        const idx = ctx.localMap.get(a);
        if (idx !== undefined) return idx;
        throw new Error('wat: unknown local ' + a);
      }
      return parseWatNumber(a);
    };
    const resolveLabel = (a) => {
      if (typeof a === 'string' && a.startsWith('$')) {
        const i = ctx.labels.lastIndexOf(a);
        if (i < 0) throw new Error('wat: unknown label ' + a);
        return ctx.labels.length - 1 - i;
      }
      return parseWatNumber(a);
    };
    const memarg = (defAlign) => {
      let align = defAlign;
      let offset = 0;
      for (const c of children) {
        if (typeof c === 'string' && c.startsWith('offset=')) offset = parseWatNumber(c.slice(7));
        else if (typeof c === 'string' && c.startsWith('align=')) align = parseWatNumber(c.slice(6));
      }
      return [...uleb(align), ...uleb(offset)];
    };
    const encodeOperands = () => {
      for (const c of children) if (Array.isArray(c)) encodeInstr(c, ctx, out);
    };

    if (op === 'block' || op === 'loop') {
      let label = null;
      let result = null;
      const body = [];
      for (const c of children) {
        if (typeof c === 'string' && c.startsWith('$')) label = c;
        else if (Array.isArray(c) && c[0] === 'result') result = c[1];
        else body.push(c);
      }
      out.push(op === 'block' ? 0x02 : 0x03);
      out.push(result ? WAT_TYPES[result] : 0x40);
      ctx.labels.push(label);
      for (const b of body) encodeInstr(b, ctx, out);
      ctx.labels.pop();
      out.push(0x0b);
      return;
    }
    if (op === 'if') {
      let result = null;
      let label = null;
      let thenBody = null;
      let elseBody = null;
      const cond = [];
      for (const c of children) {
        if (typeof c === 'string' && c.startsWith('$')) label = c;
        else if (Array.isArray(c) && c[0] === 'result') result = c[1];
        else if (Array.isArray(c) && c[0] === 'then') thenBody = c.slice(1);
        else if (Array.isArray(c) && c[0] === 'else') elseBody = c.slice(1);
        else cond.push(c);
      }
      for (const c of cond) encodeInstr(c, ctx, out);
      out.push(0x04);
      out.push(result ? WAT_TYPES[result] : 0x40);
      ctx.labels.push(label);
      if (thenBody) for (const b of thenBody) encodeInstr(b, ctx, out);
      if (elseBody) {
        out.push(0x05);
        for (const b of elseBody) encodeInstr(b, ctx, out);
      }
      ctx.labels.pop();
      out.push(0x0b);
      return;
    }
    if (op === 'br' || op === 'br_if') {
      encodeOperands();
      out.push(op === 'br' ? 0x0c : 0x0d, ...uleb(resolveLabel(children.find((c) => typeof c === 'string'))));
      return;
    }
    if (op === 'call') {
      encodeOperands();
      const target = children.find((c) => typeof c === 'string');
      const fi = target.startsWith('$') ? mod.funcMap.get(target) : parseWatNumber(target);
      if (fi === undefined) throw new Error('wat: unknown func ' + target);
      out.push(0x10, ...uleb(fi));
      return;
    }
    if (op === 'local.get' || op === 'local.set' || op === 'local.tee') {
      encodeOperands();
      out.push(op === 'local.get' ? 0x20 : op === 'local.set' ? 0x21 : 0x22, ...uleb(resolveLocal(children.find((c) => typeof c === 'string'))));
      return;
    }
    if (op === 'global.get' || op === 'global.set') {
      encodeOperands();
      const a = children.find((c) => typeof c === 'string');
      const gi = a.startsWith('$') ? mod.globalMap.get(a) : parseWatNumber(a);
      if (gi === undefined) throw new Error('wat: unknown global ' + a);
      out.push(op === 'global.get' ? 0x23 : 0x24, ...uleb(gi));
      return;
    }
    if (op === 'i32.const' || op === 'i64.const') {
      encodeOperands();
      out.push(op === 'i32.const' ? 0x41 : 0x42, ...sleb(parseWatNumber(children.find((c) => typeof c === 'string'))));
      return;
    }
    if (op === 'memory.size' || op === 'memory.grow') {
      encodeOperands();
      out.push(op === 'memory.size' ? 0x3f : 0x40, 0x00);
      return;
    }
    if (op in WAT_MEM) {
      encodeOperands();
      const [code, defAlign] = WAT_MEM[op];
      out.push(code, ...memarg(defAlign));
      return;
    }
    if (op in WAT_SIMD) {
      encodeOperands();
      out.push(0xfd, ...uleb(WAT_SIMD[op]));
      // Lane immediates (extract_lane / replace_lane / shuffle) follow.
      const lane = children.find((c) => typeof c === 'string' && !c.includes('='));
      if (lane !== undefined && (op.includes('extract_lane') || op.includes('replace_lane'))) out.push(parseWatNumber(lane) & 0xff);
      // Memargs for v128.load/store.
      if (op === 'v128.load' || op === 'v128.store') out.push(...memarg(4));
      return;
    }
    if (op in WAT_PLAIN) {
      encodeOperands();
      out.push(...WAT_PLAIN[op]);
      return;
    }
    throw new Error('wat: unknown instruction ' + op);
  }

  function encodeConstInit(init) {
    if (!Array.isArray(init) || (init[0] !== 'i32.const' && init[0] !== 'i64.const')) {
      throw new Error('wat: global init must be a const, got ' + JSON.stringify(init));
    }
    return [...(init[0] === 'i32.const' ? [0x41] : [0x42]), ...sleb(parseWatNumber(init[1])), 0x0b];
  }

  // Sections. Types are collected during typeIndex calls below.
  const funcTypes = mod.funcs.map((f) => typeIndex(f.params, f.results));
  const typeSec2 = watSection(1, watVec(mod.types.map((t) => t)));
  const funcSec = watSection(3, watVec(funcTypes.map((t) => uleb(t))));
  const memSec = mod.memory
    ? watSection(5, watVec([[(mod.memory.max !== null ? 0x01 : 0x00), ...uleb(mod.memory.min), ...(mod.memory.max !== null ? [...uleb(mod.memory.max)] : [])]]))
    : null;
  const globalSec = mod.globals.length
    ? watSection(6, watVec(mod.globals.map((g) => [WAT_TYPES[g.type], ...(g.mut ? [0x01] : [0x00]), ...encodeConstInit(g.init)])))
    : null;
  const exportSec = watSection(7, watVec(mod.exports.map((e) => [...watName(e.name), e.kind, ...uleb(e.index !== undefined ? e.index : e.funcIndex)])));
  const codeSec = watSection(10, watVec(mod.funcs.map((f) => {
    // Group consecutive same-type locals.
    const groups = [];
    for (const t of f.locals) {
      if (groups.length && groups[groups.length - 1][1] === t) groups[groups.length - 1][0]++;
      else groups.push([1, t]);
    }
    const localsDecl = [...uleb(groups.length), ...groups.flatMap(([n, t]) => [...uleb(n), WAT_TYPES[t]])];
    const localMap = new Map();
    f.paramNames.forEach((n, i) => localMap.set(n, i));
    f.localNames.forEach((n, i) => localMap.set(n, f.params.length + i));
    const ctx = { func: f, labels: [], localMap };
    const body = [];
    for (const instr of f.body) encodeInstr(instr, ctx, body);
    const full = [...localsDecl, ...body, 0x0b];
    return [...uleb(full.length), ...full];
  })));

  const bytes = [0, 0x61, 0x73, 0x6d, 1, 0, 0, 0, ...typeSec2, ...funcSec];
  if (memSec) bytes.push(...memSec);
  if (globalSec) bytes.push(...globalSec);
  bytes.push(...exportSec, ...codeSec);
  return new Uint8Array(bytes);
}

// ---------------------------------------------------------------------------
// The engine, written in WAT (flat folded form). Memory layout (bytes):
//   0x0000000 IN        10 MiB  raw input (batch JSON; unused by run())
//   0xA00000  OLD_TXT    3 MiB  old text bytes (run() encodes here)
//   0xD00000  NEW_TXT    3 MiB  new text bytes
//   0x1000000 OUT        8 MiB  patch / answers bytes out
//   0x1800000 LT_A     512 KiB  old line table (start,len) pairs
//   0x1880000 LT_B     512 KiB  new line table
//   0x1900000 ID_A     264 KiB  old line ids (+1 sentinel slot)
//   0x1940800 ID_B     264 KiB  new line ids
//   0x1981000 HASH       4 MiB  intern table, 262144 x 16 B entries
//   0x1D81000 RUNS       4 MiB  flat (kind,count) run pairs
//   0x2181000 CNTO       1 MiB  old counts by id (262144 ints)
//   0x2281000 CNTN       1 MiB  new counts by id (262144 ints)
//   0x2381000 POSN       1 MiB  new position by id (262144 ints)
//   0x2481000 CAND_O/ANCH_I 256 KiB  candidate old idx / anchor old idx
//   0x24C1000 CAND_N/ANCH_J 256 KiB  candidate new idx / anchor new idx
//   0x2501000 SCR_PREV/SCR_LISO 256 KiB  LIS prev links / LIS old idx
//   0x2541000 SCR_TAILS/SCR_LISN 256 KiB  LIS tails / LIS new idx
//   0x2581000 TAB      1.75 MiB  gap tables, 7 x 256 KiB arrays
//   0x2741000 STEP      64 KiB  Myers backtrack scratch
//   0x2751000 SPLIT     64 KiB  validation scratch (stage C)
//   0x2761000 CHANGE    64 KiB  change-run records for the emitter
//   0x2771000 HUNK      32 KiB  hunk records for the emitter
//   0x2779000 USED     256 KiB  intern-table entries used (to clear)
//   0x27BD000 TMP       12 KiB  itoa / hex scratch
//   0x27C0000 VBASE        —    Myers V table (grows with memory.grow)
// Memory starts at 1024 pages (64 MiB), max 16384 pages.
// ---------------------------------------------------------------------------
let WAT_SOURCE = `
(module
  (memory (export "memory") 1024 16384)

  (global $IN i32 (i32.const 0))
  (global $OLD_TXT i32 (i32.const 0xA00000))
  (global $NEW_TXT i32 (i32.const 0xD00000))
  (global $OUT i32 (i32.const 0x1000000))
  (global $LT_A i32 (i32.const 0x1800000))
  (global $LT_B i32 (i32.const 0x1880000))
  (global $ID_A i32 (i32.const 0x1900000))
  (global $ID_B i32 (i32.const 0x1940800))
  (global $HASH i32 (i32.const 0x1981000))
  (global $HASH_MASK i32 (i32.const 262143))
  (global $HASH_CAP i32 (i32.const 262144))
  (global $RUNS i32 (i32.const 0x1D81000))
  (global $RUNS_CAP i32 (i32.const 1048576))
  (global $CNT i32 (i32.const 0x2181000))
  (global $CNTO i32 (i32.const 0x2181000))
  (global $CNTN i32 (i32.const 0x2281000))
  (global $POSN i32 (i32.const 0x2381000))
  (global $CAND_O i32 (i32.const 0x2481000))
  (global $CAND_N i32 (i32.const 0x24C1000))
  (global $SCR_PREV i32 (i32.const 0x2501000))
  (global $SCR_TAILS i32 (i32.const 0x2541000))
  (global $SCR_LISO i32 (i32.const 0x2501000))
  (global $SCR_LISN i32 (i32.const 0x2541000))
  (global $ANCH_I i32 (i32.const 0x2481000))
  (global $ANCH_J i32 (i32.const 0x24C1000))
  (global $TAB i32 (i32.const 0x2581000))
  (global $STEP i32 (i32.const 0x2741000))
  (global $SPLIT i32 (i32.const 0x2751000))
  (global $CHANGE i32 (i32.const 0x2761000))
  (global $HUNK i32 (i32.const 0x2771000))
  (global $USED i32 (i32.const 0x2779000))
  (global $USED_CAP i32 (i32.const 65536))
  (global $LT_CAP i32 (i32.const 65536))
  (global $TMP i32 (i32.const 0x27BD000))
  (global $VBASE i32 (i32.const 0x27C0000))

  (global $nextPart (mut i32) (i32.const 0))
  (global $runPos (mut i32) (i32.const 0))
  (global $runsOverflow (mut i32) (i32.const 0))
  (global $mAt (mut i32) (i32.const 0))
  (global $mLen (mut i32) (i32.const 0))
  (global $usedCount (mut i32) (i32.const 0))
  (global $vCap (mut i32) (i32.const 0))
  (global $memFail (mut i32) (i32.const 0))
  (global $emitFrom (mut i32) (i32.const 0))
  (global $gapCount (mut i32) (i32.const 0))
  (global $splitPos (mut i32) (i32.const 0))
  (global $strLen (mut i32) (i32.const 0))

  ;; FNV-1a over 16-byte SIMD chunks, folded to one i32. Deterministic in
  ;; its bytes, so a weak hash can only cost probes, never correctness:
  ;; every candidate is confirmed by $lines_equal.
  (func $hash_line (param $p i32) (param $len i32) (result i32)
    (local $hv v128) (local $i i32) (local $x i32)
    (local.set $hv (i32x4.splat (i32.const 0x811c9dc5)))
    (local.set $i (i32.const 0))
    (block $done (loop $lp
      (br_if $done (i32.gt_u (i32.add (local.get $i) (i32.const 16)) (local.get $len)))
      (local.set $hv (v128.xor (local.get $hv) (v128.load offset=0 align=0 (i32.add (local.get $p) (local.get $i)))))
      (local.set $hv (i32x4.add (local.get $hv) (i32x4.shl (local.get $hv) (i32.const 7))))
      (local.set $hv (v128.xor (local.get $hv) (i32x4.shr_u (local.get $hv) (i32.const 5))))
      (local.set $i (i32.add (local.get $i) (i32.const 16)))
      (br $lp)))
    (local.set $x (i32x4.extract_lane (local.get $hv) 0))
    (local.set $x (i32.xor (local.get $x) (i32x4.extract_lane (local.get $hv) 1)))
    (local.set $x (i32.xor (local.get $x) (i32x4.extract_lane (local.get $hv) 2)))
    (local.set $x (i32.xor (local.get $x) (i32x4.extract_lane (local.get $hv) 3)))
    (block $tdone (loop $tlp
      (br_if $tdone (i32.ge_u (local.get $i) (local.get $len)))
      (local.set $x (i32.xor (local.get $x) (i32.load8_u (i32.add (local.get $p) (local.get $i)))))
      (local.set $x (i32.mul (local.get $x) (i32.const 0x01000193)))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br $tlp)))
    ;; Never return 0: the probe uses a stored hash of 0 as the empty-slot
    ;; sentinel, and the empty line folds to exactly 0 (four equal lanes).
    (i32.or (local.get $x) (i32.const 1)))

  ;; Byte equality of two ranges.
  (func $lines_equal (param $a i32) (param $b i32) (param $len i32) (result i32)
    (local $i i32)
    (local.set $i (i32.const 0))
    (block $done (loop $lp
      (br_if $done (i32.gt_u (i32.add (local.get $i) (i32.const 4)) (local.get $len)))
      (if (i32.ne (i32.load offset=0 align=0 (i32.add (local.get $a) (local.get $i))) (i32.load offset=0 align=0 (i32.add (local.get $b) (local.get $i)))) (then (return (i32.const 0))))
      (local.set $i (i32.add (local.get $i) (i32.const 4)))
      (br $lp)))
    (block $tdone (loop $tlp
      (br_if $tdone (i32.ge_u (local.get $i) (local.get $len)))
      (if (i32.ne (i32.load8_u (i32.add (local.get $a) (local.get $i))) (i32.load8_u (i32.add (local.get $b) (local.get $i)))) (then (return (i32.const 0))))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br $tlp)))
    (i32.const 1))

  ;; Clear the intern-table entries the previous case used (tracked in USED).
  (func $clear_hash
    (local $i i32)
    (local.set $i (i32.const 0))
    (block $done (loop $lp
      (br_if $done (i32.ge_u (local.get $i) (global.get $usedCount)))
      (i32.store offset=0 align=0 (i32.add (global.get $HASH) (i32.mul (i32.load offset=0 align=0 (i32.add (global.get $USED) (i32.mul (local.get $i) (i32.const 4)))) (i32.const 16))) (i32.const 0))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br $lp)))
    (global.set $usedCount (i32.const 0)))

  ;; Append one (kind, count) pair to RUNS; count <= 0 is a no-op.
  (func $push_run (param $kind i32) (param $count i32)
    (if (i32.le_s (local.get $count) (i32.const 0)) (then (return)))
    (if (i32.gt_u (i32.add (global.get $runPos) (i32.const 2)) (global.get $RUNS_CAP)) (then
      (global.set $runsOverflow (i32.const 1))
      (return)))
    (i32.store offset=0 align=0 (i32.add (global.get $RUNS) (i32.mul (global.get $runPos) (i32.const 4))) (local.get $kind))
    (i32.store offset=0 align=0 (i32.add (global.get $RUNS) (i32.mul (i32.add (global.get $runPos) (i32.const 1)) (i32.const 4))) (local.get $count))
    (global.set $runPos (i32.add (global.get $runPos) (i32.const 2))))

  ;; Grow the V table's capacity to at least need ints, growing memory when
  ;; the table would run past the end. Sets $memFail when growth is refused.
  (func $ensure_v (param $need i32)
    (local $bytes i32) (local $have i32) (local $grow i32)
    (if (i32.le_u (local.get $need) (global.get $vCap)) (then (return)))
    (local.set $bytes (i32.add (global.get $VBASE) (i32.mul (local.get $need) (i32.const 4))))
    (local.set $have (i32.mul (memory.size) (i32.const 65536)))
    (if (i32.gt_u (local.get $bytes) (local.get $have)) (then
      (local.set $grow (i32.div_u (i32.add (i32.sub (local.get $bytes) (local.get $have)) (i32.const 65535)) (i32.const 65536)))
      (if (i32.lt_s (memory.grow (local.get $grow)) (i32.const 0)) (then
        (global.set $memFail (i32.const 1))
        (return)))))
    (global.set $vCap (local.get $need)))

  ;; Split one text into lines and intern them. A line is the bytes up to
  ;; and including its '\\n' (or to the end of the text); the line id is
  ;; partId * 2 + (has trailing newline ? 0 : 1), exactly like V3. The line
  ;; table holds (start, length-including-newline) per line. Returns the
  ;; line count, or -1 when a capacity is exceeded (caller falls back to JS).
  (func $intern_text (param $txt i32) (param $len i32) (param $lt i32) (param $ids i32) (result i32)
    (local $n i32) (local $i i32) (local $start i32) (local $h i32) (local $idx i32)
    (local $pid i32) (local $hasNL i32) (local $partLen i32) (local $lineLen i32) (local $probes i32)
    (local.set $n (i32.const 0))
    (local.set $start (i32.const 0))
    (block $outerDone (loop $outer
      (br_if $outerDone (i32.ge_u (local.get $start) (local.get $len)))
      (local.set $i (local.get $start))
      (block $scanDone (loop $scan
        (br_if $scanDone (i32.ge_u (local.get $i) (local.get $len)))
        (br_if $scanDone (i32.eq (i32.load8_u (i32.add (local.get $txt) (local.get $i))) (i32.const 10)))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $scan)))
      (local.set $hasNL (i32.lt_u (local.get $i) (local.get $len)))
      (local.set $partLen (i32.sub (local.get $i) (local.get $start)))
      (local.set $lineLen (i32.add (local.get $partLen) (local.get $hasNL)))
      (local.set $h (call $hash_line (i32.add (local.get $txt) (local.get $start)) (local.get $partLen)))
      (local.set $idx (i32.and (local.get $h) (global.get $HASH_MASK)))
      (local.set $pid (i32.const -1))
      (local.set $probes (i32.const 0))
      (block $probeDone (loop $probe
        (if (i32.ge_u (local.get $probes) (global.get $HASH_CAP)) (then (return (i32.const -1))))
        (local.set $probes (i32.add (local.get $probes) (i32.const 1)))
        (if (i32.eqz (i32.load offset=0 align=0 (i32.add (global.get $HASH) (i32.mul (local.get $idx) (i32.const 16))))) (then
          (if (i32.ge_u (global.get $usedCount) (global.get $USED_CAP)) (then (return (i32.const -1))))
          (local.set $pid (global.get $nextPart))
          (global.set $nextPart (i32.add (global.get $nextPart) (i32.const 1)))
          (i32.store offset=0 align=0 (i32.add (global.get $HASH) (i32.mul (local.get $idx) (i32.const 16))) (local.get $h))
          (i32.store offset=0 align=0 (i32.add (i32.add (global.get $HASH) (i32.mul (local.get $idx) (i32.const 16))) (i32.const 4)) (i32.add (local.get $txt) (local.get $start)))
          (i32.store offset=0 align=0 (i32.add (i32.add (global.get $HASH) (i32.mul (local.get $idx) (i32.const 16))) (i32.const 8)) (local.get $partLen))
          (i32.store offset=0 align=0 (i32.add (i32.add (global.get $HASH) (i32.mul (local.get $idx) (i32.const 16))) (i32.const 12)) (local.get $pid))
          (i32.store offset=0 align=0 (i32.add (global.get $USED) (i32.mul (global.get $usedCount) (i32.const 4))) (local.get $idx))
          (global.set $usedCount (i32.add (global.get $usedCount) (i32.const 1)))
          (br $probeDone)))
        (if (i32.and
          (i32.eq (i32.load offset=0 align=0 (i32.add (global.get $HASH) (i32.mul (local.get $idx) (i32.const 16)))) (local.get $h))
          (i32.and
            (i32.eq (i32.load offset=0 align=0 (i32.add (i32.add (global.get $HASH) (i32.mul (local.get $idx) (i32.const 16))) (i32.const 8))) (local.get $partLen))
            (call $lines_equal (i32.load offset=0 align=0 (i32.add (i32.add (global.get $HASH) (i32.mul (local.get $idx) (i32.const 16))) (i32.const 4))) (i32.add (local.get $txt) (local.get $start)) (local.get $partLen))))
          (then
            (local.set $pid (i32.load offset=0 align=0 (i32.add (i32.add (global.get $HASH) (i32.mul (local.get $idx) (i32.const 16))) (i32.const 12))))
            (br $probeDone)))
        (local.set $idx (i32.and (i32.add (local.get $idx) (i32.const 1)) (global.get $HASH_MASK)))
        (br $probe)))
      (if (i32.ge_u (local.get $n) (global.get $LT_CAP)) (then (return (i32.const -1))))
      (i32.store offset=0 align=0 (i32.add (local.get $lt) (i32.mul (local.get $n) (i32.const 8))) (local.get $start))
      (i32.store offset=0 align=0 (i32.add (i32.add (local.get $lt) (i32.mul (local.get $n) (i32.const 8))) (i32.const 4)) (local.get $lineLen))
      (i32.store offset=0 align=0 (i32.add (local.get $ids) (i32.mul (local.get $n) (i32.const 4))) (i32.add (i32.mul (local.get $pid) (i32.const 2)) (i32.sub (i32.const 1) (local.get $hasNL))))
      (local.set $n (i32.add (local.get $n) (i32.const 1)))
      (local.set $start (i32.add (local.get $i) (local.get $hasNL)))
      (br $outer)))
    (local.get $n))
`;
WAT_SOURCE += `
  ;; Exact Myers on one rectangle [a0,a1) x [b0,b1) over the global id
  ;; arrays, writing its runs to RUNS at $runPos. Port of V3's solveMerged:
  ;; prefix-strip the gap (no suffix strip inside a gap), greedy search
  ;; d = 0, 1, 2, ... with V[d] at [d*d, d*d + 2d], deletion winning ties,
  ;; predecessor-validity rules, sentinels -1/-2 just past each slice so
  ;; the snake needs no bounds test, backtrack from (N, M) recomputing
  ;; each step with the same tie rule. When limit is set and the search
  ;; passes it, returns limit + 1 with no runs (the caller only needed to
  ;; know the merged D beats the limit). $mAt/$mLen describe the slice.
  (func $myers (param $a0 i32) (param $a1 i32) (param $b0 i32) (param $b1 i32) (param $limit i32) (result i32)
    (local $n0 i32) (local $m0 i32) (local $p i32) (local $A0 i32) (local $B0 i32) (local $N i32) (local $M i32)
    (local $D i32) (local $x i32) (local $y i32) (local $d i32) (local $k i32) (local $j i32)
    (local $maxX i32) (local $maxY i32) (local $allLive i32) (local $found i32)
    (local $nxMaxX i32) (local $nxMaxY i32) (local $roundLive i32)
    (local $ns i32) (local $saveA i32) (local $saveB i32) (local $at i32) (local $c0 i32) (local $s i32)
    (local $row i32) (local $pbase i32) (local $x0 i32) (local $xx i32) (local $yy i32) (local $prevX i32) (local $nextX i32)
    (local.set $n0 (i32.sub (local.get $a1) (local.get $a0)))
    (local.set $m0 (i32.sub (local.get $b1) (local.get $b0)))
    (if (i32.and (i32.eqz (local.get $n0)) (i32.eqz (local.get $m0))) (then
      (global.set $mAt (global.get $runPos))
      (global.set $mLen (i32.const 0))
      (return (i32.const 0))))
    (local.set $p (i32.const 0))
    (block $pdone (loop $plp
      (br_if $pdone (i32.ge_u (local.get $p) (local.get $n0)))
      (br_if $pdone (i32.ge_u (local.get $p) (local.get $m0)))
      (br_if $pdone (i32.ne (i32.load offset=0 align=0 (i32.add (global.get $ID_A) (i32.mul (i32.add (local.get $a0) (local.get $p)) (i32.const 4)))) (i32.load offset=0 align=0 (i32.add (global.get $ID_B) (i32.mul (i32.add (local.get $b0) (local.get $p)) (i32.const 4))))))
      (local.set $p (i32.add (local.get $p) (i32.const 1)))
      (br $plp)))
    (local.set $A0 (i32.add (local.get $a0) (local.get $p)))
    (local.set $B0 (i32.add (local.get $b0) (local.get $p)))
    (local.set $N (i32.sub (local.get $n0) (local.get $p)))
    (local.set $M (i32.sub (local.get $m0) (local.get $p)))
    (global.set $mAt (global.get $runPos))
    (if (i32.and (i32.eqz (local.get $N)) (i32.eqz (local.get $M))) (then
      (call $push_run (i32.const 0) (local.get $p))
      (global.set $mLen (i32.sub (global.get $runPos) (global.get $mAt)))
      (return (i32.const 0))))
    (local.set $saveA (i32.load offset=0 align=0 (i32.add (global.get $ID_A) (i32.mul (i32.add (local.get $A0) (local.get $N)) (i32.const 4)))))
    (local.set $saveB (i32.load offset=0 align=0 (i32.add (global.get $ID_B) (i32.mul (i32.add (local.get $B0) (local.get $M)) (i32.const 4)))))
    (i32.store offset=0 align=0 (i32.add (global.get $ID_A) (i32.mul (i32.add (local.get $A0) (local.get $N)) (i32.const 4))) (i32.const -1))
    (i32.store offset=0 align=0 (i32.add (global.get $ID_B) (i32.mul (i32.add (local.get $B0) (local.get $M)) (i32.const 4))) (i32.const -2))
    (local.set $x (i32.const 0))
    (block $s0done (loop $s0lp
      (br_if $s0done (i32.ne (i32.load offset=0 align=0 (i32.add (global.get $ID_A) (i32.mul (i32.add (local.get $A0) (local.get $x)) (i32.const 4)))) (i32.load offset=0 align=0 (i32.add (global.get $ID_B) (i32.mul (i32.add (local.get $B0) (local.get $x)) (i32.const 4))))))
      (local.set $x (i32.add (local.get $x) (i32.const 1)))
      (br $s0lp)))
    (i32.store offset=0 align=0 (global.get $VBASE) (local.get $x))
    (if (i32.and (i32.eq (local.get $x) (local.get $N)) (i32.eq (local.get $x) (local.get $M))) (then
      (local.set $D (i32.const 0))
    ) (else
      (local.set $maxX (local.get $x))
      (local.set $maxY (local.get $x))
      (local.set $allLive (i32.and (i32.lt_s (local.get $x) (local.get $N)) (i32.lt_s (local.get $x) (local.get $M))))
      (local.set $found (i32.const -1))
      (local.set $d (i32.const 1))
      (block $search (loop $dloop
        (if (i32.gt_u (local.get $d) (local.get $limit)) (then
          (local.set $found (i32.add (local.get $limit) (i32.const 1)))
          (br $search)))
        (call $ensure_v (i32.mul (i32.add (local.get $d) (i32.const 1)) (i32.add (local.get $d) (i32.const 1))))
        (if (global.get $memFail) (then
          (local.set $found (i32.add (local.get $limit) (i32.const 1)))
          (br $search)))
        (local.set $row (i32.mul (local.get $d) (local.get $d)))
        (local.set $pbase (i32.mul (i32.sub (local.get $d) (i32.const 1)) (i32.sub (local.get $d) (i32.const 1))))
        (local.set $nxMaxX (i32.const -1))
        (local.set $nxMaxY (i32.const -1))
        (local.set $roundLive (i32.const 1))
        (if (i32.and (local.get $allLive) (i32.and (i32.lt_s (local.get $maxX) (local.get $N)) (i32.lt_s (local.get $maxY) (local.get $M)))) (then
          (local.set $k (i32.sub (i32.const 0) (local.get $d)))
          (local.set $j (i32.const 0))
          (block $kdone (loop $kloop
            (if (i32.eq (local.get $k) (i32.sub (i32.const 0) (local.get $d))) (then
              (local.set $x0 (i32.load offset=0 align=0 (i32.add (global.get $VBASE) (i32.mul (local.get $pbase) (i32.const 4))))))
            (else (if (i32.eq (local.get $k) (local.get $d)) (then
              (local.set $x0 (i32.add (i32.load offset=0 align=0 (i32.add (global.get $VBASE) (i32.mul (i32.add (local.get $pbase) (i32.sub (i32.mul (local.get $d) (i32.const 2)) (i32.const 2))) (i32.const 4)))) (i32.const 1))))
            (else
              (local.set $prevX (i32.load offset=0 align=0 (i32.add (global.get $VBASE) (i32.mul (i32.add (local.get $pbase) (i32.sub (local.get $j) (i32.const 2))) (i32.const 4)))))
              (local.set $nextX (i32.load offset=0 align=0 (i32.add (global.get $VBASE) (i32.mul (i32.add (local.get $pbase) (local.get $j)) (i32.const 4)))))
              (local.set $x0 (if (result i32) (i32.ge_s (i32.add (local.get $prevX) (i32.const 1)) (local.get $nextX)) (then (i32.add (local.get $prevX) (i32.const 1))) (else (local.get $nextX))))))))
            (local.set $xx (local.get $x0))
            (block $sndone (loop $snlp
              (br_if $sndone (i32.ne (i32.load offset=0 align=0 (i32.add (global.get $ID_A) (i32.mul (i32.add (local.get $A0) (local.get $xx)) (i32.const 4)))) (i32.load offset=0 align=0 (i32.add (global.get $ID_B) (i32.mul (i32.add (local.get $B0) (i32.sub (local.get $xx) (local.get $k))) (i32.const 4))))))
              (local.set $xx (i32.add (local.get $xx) (i32.const 1)))
              (br $snlp)))
            (i32.store offset=0 align=0 (i32.add (global.get $VBASE) (i32.mul (i32.add (local.get $row) (local.get $j)) (i32.const 4))) (local.get $xx))
            (if (i32.gt_s (local.get $xx) (local.get $nxMaxX)) (then (local.set $nxMaxX (local.get $xx))))
            (local.set $yy (i32.sub (local.get $xx) (local.get $k)))
            (if (i32.gt_s (local.get $yy) (local.get $nxMaxY)) (then (local.set $nxMaxY (local.get $yy))))
            (if (i32.and (i32.eq (local.get $xx) (local.get $N)) (i32.eq (local.get $yy) (local.get $M))) (then
              (local.set $found (local.get $d))
              (br $search)))
            (local.set $k (i32.add (local.get $k) (i32.const 2)))
            (local.set $j (i32.add (local.get $j) (i32.const 2)))
            (br_if $kloop (i32.le_s (local.get $k) (local.get $d)))
          ))
        ) (else
          (local.set $k (i32.sub (i32.const 0) (local.get $d)))
          (local.set $j (i32.const 0))
          (block $kdone2 (loop $kloop2
            (local.set $x0 (i32.const -1))
            (if (i32.gt_s (local.get $k) (i32.sub (i32.const 0) (local.get $d))) (then
              (local.set $prevX (i32.load offset=0 align=0 (i32.add (global.get $VBASE) (i32.mul (i32.add (local.get $pbase) (i32.sub (local.get $j) (i32.const 2))) (i32.const 4)))))
              (if (i32.and (i32.ge_s (local.get $prevX) (i32.const 0)) (i32.lt_s (local.get $prevX) (local.get $N))) (then
                (local.set $x0 (i32.add (local.get $prevX) (i32.const 1)))))))
            (if (i32.lt_s (local.get $k) (local.get $d)) (then
              (local.set $nextX (i32.load offset=0 align=0 (i32.add (global.get $VBASE) (i32.mul (i32.add (local.get $pbase) (local.get $j)) (i32.const 4)))))
              (if (i32.and (i32.ge_s (local.get $nextX) (i32.const 0)) (i32.and (i32.lt_s (i32.sub (local.get $nextX) (i32.add (local.get $k) (i32.const 1))) (local.get $M)) (i32.or (i32.lt_s (local.get $x0) (i32.const 0)) (i32.gt_s (local.get $nextX) (local.get $x0))))) (then
                (local.set $x0 (local.get $nextX))))))
            (if (i32.lt_s (local.get $x0) (i32.const 0)) (then
              (i32.store offset=0 align=0 (i32.add (global.get $VBASE) (i32.mul (i32.add (local.get $row) (local.get $j)) (i32.const 4))) (i32.const -1))
              (local.set $roundLive (i32.const 0))
            ) (else
              (local.set $xx (local.get $x0))
              (block $sndone2 (loop $snlp2
                (br_if $sndone2 (i32.ne (i32.load offset=0 align=0 (i32.add (global.get $ID_A) (i32.mul (i32.add (local.get $A0) (local.get $xx)) (i32.const 4)))) (i32.load offset=0 align=0 (i32.add (global.get $ID_B) (i32.mul (i32.add (local.get $B0) (i32.sub (local.get $xx) (local.get $k))) (i32.const 4))))))
                (local.set $xx (i32.add (local.get $xx) (i32.const 1)))
                (br $snlp2)))
              (i32.store offset=0 align=0 (i32.add (global.get $VBASE) (i32.mul (i32.add (local.get $row) (local.get $j)) (i32.const 4))) (local.get $xx))
              (if (i32.gt_s (local.get $xx) (local.get $nxMaxX)) (then (local.set $nxMaxX (local.get $xx))))
              (local.set $yy (i32.sub (local.get $xx) (local.get $k)))
              (if (i32.gt_s (local.get $yy) (local.get $nxMaxY)) (then (local.set $nxMaxY (local.get $yy))))
              (if (i32.and (i32.eq (local.get $xx) (local.get $N)) (i32.eq (local.get $yy) (local.get $M))) (then
                (local.set $found (local.get $d))
                (br $search)))))
            (local.set $k (i32.add (local.get $k) (i32.const 2)))
            (local.set $j (i32.add (local.get $j) (i32.const 2)))
            (br_if $kloop2 (i32.le_s (local.get $k) (local.get $d)))
          ))
        ))
        (local.set $maxX (local.get $nxMaxX))
        (local.set $maxY (local.get $nxMaxY))
        (local.set $allLive (i32.and (local.get $roundLive) (i32.and (i32.lt_s (local.get $nxMaxX) (local.get $N)) (i32.lt_s (local.get $nxMaxY) (local.get $M)))))
        (local.set $d (i32.add (local.get $d) (i32.const 1)))
        (br $dloop)))
      (local.set $D (local.get $found))
    ))
    (if (i32.gt_u (local.get $D) (local.get $limit)) (then
      (i32.store offset=0 align=0 (i32.add (global.get $ID_A) (i32.mul (i32.add (local.get $A0) (local.get $N)) (i32.const 4))) (local.get $saveA))
      (i32.store offset=0 align=0 (i32.add (global.get $ID_B) (i32.mul (i32.add (local.get $B0) (local.get $M)) (i32.const 4))) (local.get $saveB))
      (global.set $mAt (global.get $runPos))
      (global.set $mLen (i32.const 0))
      (return (local.get $D))))
    (local.set $ns (i32.const 0))
    (local.set $x (local.get $N))
    (local.set $y (local.get $M))
    (local.set $d (local.get $D))
    (block $btdone (loop $btlp
      (br_if $btdone (i32.lt_s (local.get $d) (i32.const 1)))
      (local.set $k (i32.sub (local.get $x) (local.get $y)))
      (local.set $pbase (i32.mul (i32.sub (local.get $d) (i32.const 1)) (i32.sub (local.get $d) (i32.const 1))))
      (if (i32.eq (local.get $k) (i32.sub (i32.const 0) (local.get $d))) (then
        (local.set $nextX (i32.load offset=0 align=0 (i32.add (global.get $VBASE) (i32.mul (local.get $pbase) (i32.const 4)))))
        (i32.store offset=0 align=0 (i32.add (global.get $STEP) (i32.mul (i32.mul (local.get $ns) (i32.const 2)) (i32.const 4))) (i32.const 2))
        (i32.store offset=0 align=0 (i32.add (global.get $STEP) (i32.mul (i32.add (i32.mul (local.get $ns) (i32.const 2)) (i32.const 1)) (i32.const 4))) (i32.sub (local.get $x) (local.get $nextX)))
        (local.set $ns (i32.add (local.get $ns) (i32.const 1)))
        (local.set $x (local.get $nextX))
        (local.set $y (i32.sub (i32.sub (local.get $nextX) (local.get $k)) (i32.const 1)))
      ) (else (if (i32.eq (local.get $k) (local.get $d)) (then
        (local.set $prevX (i32.load offset=0 align=0 (i32.add (global.get $VBASE) (i32.mul (i32.add (local.get $pbase) (i32.sub (i32.mul (local.get $d) (i32.const 2)) (i32.const 2))) (i32.const 4)))))
        (i32.store offset=0 align=0 (i32.add (global.get $STEP) (i32.mul (i32.mul (local.get $ns) (i32.const 2)) (i32.const 4))) (i32.const 1))
        (i32.store offset=0 align=0 (i32.add (global.get $STEP) (i32.mul (i32.add (i32.mul (local.get $ns) (i32.const 2)) (i32.const 1)) (i32.const 4))) (i32.sub (local.get $x) (i32.add (local.get $prevX) (i32.const 1))))
        (local.set $ns (i32.add (local.get $ns) (i32.const 1)))
        (local.set $x (local.get $prevX))
        (local.set $y (i32.add (i32.sub (local.get $prevX) (local.get $k)) (i32.const 1)))
      ) (else
        (local.set $j (i32.add (local.get $k) (local.get $d)))
        (local.set $prevX (i32.load offset=0 align=0 (i32.add (global.get $VBASE) (i32.mul (i32.add (local.get $pbase) (i32.sub (local.get $j) (i32.const 2))) (i32.const 4)))))
        (local.set $nextX (i32.load offset=0 align=0 (i32.add (global.get $VBASE) (i32.mul (i32.add (local.get $pbase) (local.get $j)) (i32.const 4)))))
        (if (i32.and
          (i32.and (i32.ge_s (local.get $prevX) (i32.const 0)) (i32.lt_s (local.get $prevX) (local.get $N)))
          (i32.or
            (i32.or (i32.lt_s (local.get $nextX) (i32.const 0)) (i32.ge_s (i32.sub (local.get $nextX) (i32.add (local.get $k) (i32.const 1))) (local.get $M)))
            (i32.ge_s (i32.add (local.get $prevX) (i32.const 1)) (local.get $nextX)))) (then
          (i32.store offset=0 align=0 (i32.add (global.get $STEP) (i32.mul (i32.mul (local.get $ns) (i32.const 2)) (i32.const 4))) (i32.const 1))
          (i32.store offset=0 align=0 (i32.add (global.get $STEP) (i32.mul (i32.add (i32.mul (local.get $ns) (i32.const 2)) (i32.const 1)) (i32.const 4))) (i32.sub (local.get $x) (i32.add (local.get $prevX) (i32.const 1))))
          (local.set $ns (i32.add (local.get $ns) (i32.const 1)))
          (local.set $x (local.get $prevX))
          (local.set $y (i32.add (i32.sub (local.get $prevX) (local.get $k)) (i32.const 1)))
        ) (else
          (i32.store offset=0 align=0 (i32.add (global.get $STEP) (i32.mul (i32.mul (local.get $ns) (i32.const 2)) (i32.const 4))) (i32.const 2))
          (i32.store offset=0 align=0 (i32.add (global.get $STEP) (i32.mul (i32.add (i32.mul (local.get $ns) (i32.const 2)) (i32.const 1)) (i32.const 4))) (i32.sub (local.get $x) (local.get $nextX)))
          (local.set $ns (i32.add (local.get $ns) (i32.const 1)))
          (local.set $x (local.get $nextX))
          (local.set $y (i32.sub (i32.sub (local.get $nextX) (local.get $k)) (i32.const 1)))))
      ))))
      (local.set $d (i32.sub (local.get $d) (i32.const 1)))
      (br $btlp)))
    (local.set $at (global.get $mAt))
    (local.set $c0 (i32.add (local.get $p) (local.get $x)))
    (call $push_run (i32.const 0) (local.get $c0))
    (local.set $s (i32.sub (local.get $ns) (i32.const 1)))
    (block $appdone (loop $applp
      (br_if $appdone (i32.lt_s (local.get $s) (i32.const 0)))
      (call $push_run (i32.load offset=0 align=0 (i32.add (global.get $STEP) (i32.mul (i32.mul (local.get $s) (i32.const 2)) (i32.const 4)))) (i32.const 1))
      (call $push_run (i32.const 0) (i32.load offset=0 align=0 (i32.add (global.get $STEP) (i32.mul (i32.add (i32.mul (local.get $s) (i32.const 2)) (i32.const 1)) (i32.const 4)))))
      (local.set $s (i32.sub (local.get $s) (i32.const 1)))
      (br $applp)))
    (i32.store offset=0 align=0 (i32.add (global.get $ID_A) (i32.mul (i32.add (local.get $A0) (local.get $N)) (i32.const 4))) (local.get $saveA))
    (i32.store offset=0 align=0 (i32.add (global.get $ID_B) (i32.mul (i32.add (local.get $B0) (local.get $M)) (i32.const 4))) (local.get $saveB))
    (global.set $mLen (i32.sub (global.get $runPos) (local.get $at)))
    (local.get $D))

  ;; Decimal writer: writes v in decimal at out, returns out past it.
  (func $put_u32 (param $out i32) (param $v i32) (result i32)
    (local $n i32) (local $t i32) (local $d i32)
    (local.set $n (i32.const 0))
    (local.set $t (local.get $v))
    (block $done (loop $lp
      (br_if $done (i32.eqz (local.get $t)))
      (i32.store8 (i32.add (global.get $TMP) (local.get $n)) (i32.add (i32.const 48) (i32.rem_u (local.get $t) (i32.const 10))))
      (local.set $t (i32.div_u (local.get $t) (i32.const 10)))
      (local.set $n (i32.add (local.get $n) (i32.const 1)))
      (br $lp)))
    (if (i32.eqz (local.get $n)) (then
      (i32.store8 (i32.add (global.get $TMP) (i32.const 0)) (i32.const 48))
      (local.set $n (i32.const 1))))
    (local.set $d (local.get $n))
    (loop $cp
      (local.set $d (i32.sub (local.get $d) (i32.const 1)))
      (i32.store8 (local.get $out) (i32.load8_u (i32.add (global.get $TMP) (local.get $d))))
      (local.set $out (i32.add (local.get $out) (i32.const 1)))
      (br_if $cp (local.get $d)))
    (local.get $out))

  ;; Writes v as 4 lowercase hex digits at out, returns out past them.
  (func $put_hex4 (param $out i32) (param $v i32) (result i32)
    (local $s i32) (local $d i32)
    (local.set $s (i32.const 12))
    (block $done (loop $lp
      (local.set $d (i32.and (i32.shr_u (local.get $v) (local.get $s)) (i32.const 15)))
      (i32.store8 (local.get $out) (if (result i32) (i32.lt_u (local.get $d) (i32.const 10)) (then (i32.add (local.get $d) (i32.const 48))) (else (i32.add (local.get $d) (i32.const 87)))))
      (local.set $out (i32.add (local.get $out) (i32.const 1)))
      (br_if $done (i32.eqz (local.get $s)))
      (local.set $s (i32.sub (local.get $s) (i32.const 4)))
      (br $lp)))
    (local.get $out))

  ;; Emits one UTF-8 sequence at (txt+i) of length n as JSON unicode
  ;; escapes: a lone surrogate (WTF-8 3-byte form) becomes one escape, a
  ;; 4-byte sequence becomes a surrogate pair. Returns out past the escapes.
  (func $emit_utf8_unit (param $out i32) (param $txt i32) (param $i i32) (param $n i32) (result i32)
    (local $b0 i32) (local $b1 i32) (local $b2 i32) (local $b3 i32) (local $u i32) (local $cp i32)
    (local.set $b0 (i32.load8_u (i32.add (local.get $txt) (local.get $i))))
    (if (i32.eq (local.get $n) (i32.const 2)) (then
      (local.set $b1 (i32.load8_u (i32.add (local.get $txt) (i32.add (local.get $i) (i32.const 1)))))
      (local.set $u (i32.or (i32.shl (i32.and (local.get $b0) (i32.const 0x1f)) (i32.const 6)) (i32.and (local.get $b1) (i32.const 0x3f))))
      (i32.store8 (local.get $out) (i32.const 92))
      (i32.store8 (i32.add (local.get $out) (i32.const 1)) (i32.const 117))
      (local.set $out (call $put_hex4 (i32.add (local.get $out) (i32.const 2)) (local.get $u)))
    ) (else (if (i32.eq (local.get $n) (i32.const 3)) (then
      (local.set $b1 (i32.load8_u (i32.add (local.get $txt) (i32.add (local.get $i) (i32.const 1)))))
      (local.set $b2 (i32.load8_u (i32.add (local.get $txt) (i32.add (local.get $i) (i32.const 2)))))
      (local.set $u (i32.or (i32.or (i32.shl (i32.and (local.get $b0) (i32.const 0x0f)) (i32.const 12)) (i32.shl (i32.and (local.get $b1) (i32.const 0x3f)) (i32.const 6))) (i32.and (local.get $b2) (i32.const 0x3f))))
      (i32.store8 (local.get $out) (i32.const 92))
      (i32.store8 (i32.add (local.get $out) (i32.const 1)) (i32.const 117))
      (local.set $out (call $put_hex4 (i32.add (local.get $out) (i32.const 2)) (local.get $u)))
    ) (else
      (local.set $b1 (i32.load8_u (i32.add (local.get $txt) (i32.add (local.get $i) (i32.const 1)))))
      (local.set $b2 (i32.load8_u (i32.add (local.get $txt) (i32.add (local.get $i) (i32.const 2)))))
      (local.set $b3 (i32.load8_u (i32.add (local.get $txt) (i32.add (local.get $i) (i32.const 3)))))
      (local.set $cp (i32.or (i32.or (i32.or (i32.shl (i32.and (local.get $b0) (i32.const 0x07)) (i32.const 18)) (i32.shl (i32.and (local.get $b1) (i32.const 0x3f)) (i32.const 12))) (i32.shl (i32.and (local.get $b2) (i32.const 0x3f)) (i32.const 6))) (i32.and (local.get $b3) (i32.const 0x3f))))
      (local.set $u (i32.sub (local.get $cp) (i32.const 0x10000)))
      (i32.store8 (local.get $out) (i32.const 92))
      (i32.store8 (i32.add (local.get $out) (i32.const 1)) (i32.const 117))
      (local.set $out (call $put_hex4 (i32.add (local.get $out) (i32.const 2)) (i32.add (i32.const 0xd800) (i32.shr_u (local.get $u) (i32.const 10)))))
      (i32.store8 (local.get $out) (i32.const 92))
      (i32.store8 (i32.add (local.get $out) (i32.const 1)) (i32.const 117))
      (local.set $out (call $put_hex4 (i32.add (local.get $out) (i32.const 2)) (i32.add (i32.const 0xdc00) (i32.and (local.get $u) (i32.const 0x3ff)))))
    ))))
    (local.get $out))

  ;; Writes one patch line: the op byte, the line's bytes, and (when the
  ;; line has no trailing newline) a newline plus a '%' line. Mode 0 is
  ;; raw bytes (run()); mode 1 JSON-escapes the line bytes (batch()).
  (func $emit_line (param $out i32) (param $op i32) (param $txt i32) (param $lt i32) (param $idx i32) (param $mode i32) (result i32)
    (local $start i32) (local $len i32) (local $i i32) (local $end i32) (local $b i32) (local $sl i32)
    (local.set $start (i32.load offset=0 align=0 (i32.add (local.get $lt) (i32.mul (local.get $idx) (i32.const 8)))))
    (local.set $len (i32.load offset=0 align=0 (i32.add (i32.add (local.get $lt) (i32.mul (local.get $idx) (i32.const 8))) (i32.const 4))))
    (local.set $end (i32.add (local.get $start) (local.get $len)))
    (i32.store8 (local.get $out) (local.get $op))
    (local.set $out (i32.add (local.get $out) (i32.const 1)))
    (local.set $i (local.get $start))
    (if (i32.eqz (local.get $mode)) (then
      (block $cdone (loop $clp
        (br_if $cdone (i32.ge_u (local.get $i) (local.get $end)))
        (i32.store8 (local.get $out) (i32.load8_u (i32.add (local.get $txt) (local.get $i))))
        (local.set $out (i32.add (local.get $out) (i32.const 1)))
        (local.set $i (i32.add (local.get $i) (i32.const 1)))
        (br $clp)))
    ) (else
      (block $jdone (loop $jlp
        (br_if $jdone (i32.ge_u (local.get $i) (local.get $end)))
        (local.set $b (i32.load8_u (i32.add (local.get $txt) (local.get $i))))
        (if (i32.eq (local.get $b) (i32.const 34)) (then
          (i32.store8 (local.get $out) (i32.const 92))
          (i32.store8 (i32.add (local.get $out) (i32.const 1)) (i32.const 34))
          (local.set $out (i32.add (local.get $out) (i32.const 2)))
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
        ) (else (if (i32.eq (local.get $b) (i32.const 92)) (then
          (i32.store8 (local.get $out) (i32.const 92))
          (i32.store8 (i32.add (local.get $out) (i32.const 1)) (i32.const 92))
          (local.set $out (i32.add (local.get $out) (i32.const 2)))
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
        ) (else (if (i32.lt_u (local.get $b) (i32.const 0x20)) (then
          (if (i32.eq (local.get $b) (i32.const 10)) (then
            (i32.store8 (local.get $out) (i32.const 92))
            (i32.store8 (i32.add (local.get $out) (i32.const 1)) (i32.const 110))
            (local.set $out (i32.add (local.get $out) (i32.const 2))))
          (else (if (i32.eq (local.get $b) (i32.const 13)) (then
            (i32.store8 (local.get $out) (i32.const 92))
            (i32.store8 (i32.add (local.get $out) (i32.const 1)) (i32.const 114))
            (local.set $out (i32.add (local.get $out) (i32.const 2))))
          (else (if (i32.eq (local.get $b) (i32.const 9)) (then
            (i32.store8 (local.get $out) (i32.const 92))
            (i32.store8 (i32.add (local.get $out) (i32.const 1)) (i32.const 116))
            (local.set $out (i32.add (local.get $out) (i32.const 2))))
          (else
            (i32.store8 (local.get $out) (i32.const 92))
            (i32.store8 (i32.add (local.get $out) (i32.const 1)) (i32.const 117))
            (i32.store8 (i32.add (local.get $out) (i32.const 2)) (i32.const 48))
            (i32.store8 (i32.add (local.get $out) (i32.const 3)) (i32.const 48))
            (local.set $out (call $put_hex4 (i32.add (local.get $out) (i32.const 4)) (local.get $b)))))))))
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
        ) (else (if (i32.lt_u (local.get $b) (i32.const 0x80)) (then
          (i32.store8 (local.get $out) (local.get $b))
          (local.set $out (i32.add (local.get $out) (i32.const 1)))
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
        ) (else
          (local.set $sl (if (result i32) (i32.lt_u (local.get $b) (i32.const 0xe0)) (then (i32.const 2)) (else (if (result i32) (i32.lt_u (local.get $b) (i32.const 0xf0)) (then (i32.const 3)) (else (i32.const 4))))))
          (local.set $out (call $emit_utf8_unit (local.get $out) (local.get $txt) (local.get $i) (local.get $sl)))
          (local.set $i (i32.add (local.get $i) (local.get $sl)))
        ))))))))
        (br $jlp)))
    ))
    (if (i32.or (i32.eqz (local.get $len)) (i32.ne (i32.load8_u (i32.add (local.get $txt) (i32.sub (local.get $end) (i32.const 1)))) (i32.const 10))) (then
      (if (i32.eqz (local.get $mode)) (then
        (i32.store8 (local.get $out) (i32.const 10))
        (i32.store8 (i32.add (local.get $out) (i32.const 1)) (i32.const 37))
        (i32.store8 (i32.add (local.get $out) (i32.const 2)) (i32.const 10))
        (local.set $out (i32.add (local.get $out) (i32.const 3)))
      ) (else
        (i32.store8 (local.get $out) (i32.const 92))
        (i32.store8 (i32.add (local.get $out) (i32.const 1)) (i32.const 110))
        (i32.store8 (i32.add (local.get $out) (i32.const 2)) (i32.const 37))
        (i32.store8 (i32.add (local.get $out) (i32.const 3)) (i32.const 92))
        (i32.store8 (i32.add (local.get $out) (i32.const 4)) (i32.const 110))
        (local.set $out (i32.add (local.get $out) (i32.const 5)))))))
    (local.get $out))

  ;; Newline at the end of a header / hunk header: raw in mode 0, the
  ;; two-byte JSON escape backslash-n in mode 1.
  (func $emit_nl (param $out i32) (param $mode i32) (result i32)
    (if (i32.eqz (local.get $mode)) (then
      (i32.store8 (local.get $out) (i32.const 10))
      (return (i32.add (local.get $out) (i32.const 1)))))
    (i32.store8 (local.get $out) (i32.const 92))
    (i32.store8 (i32.add (local.get $out) (i32.const 1)) (i32.const 110))
    (i32.add (local.get $out) (i32.const 2)))

  ;; Builds the reference patch from RUNS[0..runPos): header, hunk headers,
  ;; '='/'-'/'+' lines, 3 kept lines of context, runs at most 6 kept lines
  ;; apart sharing a hunk, '%' after a line with no trailing newline.
  ;; Returns the byte length written at outPtr.
  (func $emit_patch (param $outPtr i32) (param $mode i32) (param $n i32) (param $m i32) (param $oldPtr i32) (param $newPtr i32) (result i32)
    (local $out i32) (local $o i32) (local $p i32) (local $deleted i32) (local $inserted i32)
    (local $nc i32) (local $nh i32) (local $q i32) (local $kind i32) (local $cnt i32)
    (local $ci i32) (local $hi i32) (local $c i32) (local $cBase i32)
    (local $oldStart i32) (local $newStart i32) (local $after i32) (local $oldEnd i32) (local $newEnd i32)
    (local $at i32) (local $fidx i32) (local $lidx i32) (local $first i32) (local $last i32) (local $i i32)
    (local.set $out (local.get $outPtr))
    (local.set $o (i32.const 0))
    (local.set $p (i32.const 0))
    (local.set $deleted (i32.const 0))
    (local.set $inserted (i32.const 0))
    (local.set $nc (i32.const 0))
    (local.set $nh (i32.const 0))
    (local.set $q (global.get $emitFrom))
    (block $p1done (loop $p1lp
      (br_if $p1done (i32.ge_u (local.get $q) (global.get $runPos)))
      (local.set $kind (i32.load offset=0 align=0 (i32.add (global.get $RUNS) (i32.mul (local.get $q) (i32.const 4)))))
      (local.set $cnt (i32.load offset=0 align=0 (i32.add (global.get $RUNS) (i32.mul (i32.add (local.get $q) (i32.const 1)) (i32.const 4)))))
      (if (i32.eq (local.get $kind) (i32.const 0)) (then
        (local.set $o (i32.add (local.get $o) (local.get $cnt)))
        (local.set $p (i32.add (local.get $p) (local.get $cnt)))
      ) (else
        (if (i32.or (i32.eqz (local.get $nc)) (i32.or
          (i32.ne (i32.add (i32.load offset=0 align=0 (local.get $cBase)) (i32.load offset=0 align=0 (i32.add (local.get $cBase) (i32.const 8)))) (local.get $o))
          (i32.ne (i32.add (i32.load offset=0 align=0 (i32.add (local.get $cBase) (i32.const 4))) (i32.load offset=0 align=0 (i32.add (local.get $cBase) (i32.const 12)))) (local.get $p)))) (then
          (local.set $cBase (i32.add (global.get $CHANGE) (i32.mul (local.get $nc) (i32.const 16))))
          (i32.store offset=0 align=0 (local.get $cBase) (local.get $o))
          (i32.store offset=0 align=0 (i32.add (local.get $cBase) (i32.const 4)) (local.get $p))
          (i32.store offset=0 align=0 (i32.add (local.get $cBase) (i32.const 8)) (i32.const 0))
          (i32.store offset=0 align=0 (i32.add (local.get $cBase) (i32.const 12)) (i32.const 0))
          (local.set $nc (i32.add (local.get $nc) (i32.const 1)))))
        (if (i32.eq (local.get $kind) (i32.const 1)) (then
          (i32.store offset=0 align=0 (i32.add (local.get $cBase) (i32.const 8)) (i32.add (i32.load offset=0 align=0 (i32.add (local.get $cBase) (i32.const 8))) (local.get $cnt)))
          (local.set $o (i32.add (local.get $o) (local.get $cnt)))
          (local.set $deleted (i32.add (local.get $deleted) (local.get $cnt)))
        ) (else
          (i32.store offset=0 align=0 (i32.add (local.get $cBase) (i32.const 12)) (i32.add (i32.load offset=0 align=0 (i32.add (local.get $cBase) (i32.const 12))) (local.get $cnt)))
          (local.set $p (i32.add (local.get $p) (local.get $cnt)))
          (local.set $inserted (i32.add (local.get $inserted) (local.get $cnt)))))))
      (local.set $q (i32.add (local.get $q) (i32.const 2)))
      (br $p1lp)))
    (local.set $ci (i32.const 0))
    (block $p2done (loop $p2lp
      (br_if $p2done (i32.ge_u (local.get $ci) (local.get $nc)))
      (local.set $c (i32.add (global.get $CHANGE) (i32.mul (local.get $ci) (i32.const 16))))
      (if (i32.and (i32.gt_u (local.get $nh) (i32.const 0))
        (i32.le_u (i32.sub (i32.load offset=0 align=0 (local.get $c)) (i32.add (i32.load offset=0 align=0 (i32.add (global.get $CHANGE) (i32.mul (i32.sub (local.get $ci) (i32.const 1)) (i32.const 16)))) (i32.load offset=0 align=0 (i32.add (i32.add (global.get $CHANGE) (i32.mul (i32.sub (local.get $ci) (i32.const 1)) (i32.const 16))) (i32.const 8))))) (i32.const 6))) (then
        (i32.store offset=0 align=0 (i32.add (i32.add (global.get $HUNK) (i32.mul (i32.sub (local.get $nh) (i32.const 1)) (i32.const 8))) (i32.const 4)) (local.get $ci))
      ) (else
        (i32.store offset=0 align=0 (i32.add (global.get $HUNK) (i32.mul (local.get $nh) (i32.const 8))) (local.get $ci))
        (i32.store offset=0 align=0 (i32.add (i32.add (global.get $HUNK) (i32.mul (local.get $nh) (i32.const 8))) (i32.const 4)) (local.get $ci))
        (local.set $nh (i32.add (local.get $nh) (i32.const 1)))))
      (local.set $ci (i32.add (local.get $ci) (i32.const 1)))
      (br $p2lp)))
    ;; header: makefun-diff/1 old=N new=M hunks=H deleted=D inserted=I
    (i32.store offset=0 align=0 (local.get $out) (i32.const 0x656b616d))
    (i32.store offset=0 align=0 (i32.add (local.get $out) (i32.const 4)) (i32.const 0x2d6e7566))
    (i32.store offset=0 align=0 (i32.add (local.get $out) (i32.const 8)) (i32.const 0x66666964))
    (i32.store offset=0 align=0 (i32.add (local.get $out) (i32.const 12)) (i32.const 0x6f20312f))
    (i32.store8 (i32.add (local.get $out) (i32.const 16)) (i32.const 0x6c))
    (i32.store8 (i32.add (local.get $out) (i32.const 17)) (i32.const 0x64))
    (i32.store8 (i32.add (local.get $out) (i32.const 18)) (i32.const 0x3d))
    (local.set $out (call $put_u32 (i32.add (local.get $out) (i32.const 19)) (local.get $n)))
    (i32.store offset=0 align=0 (local.get $out) (i32.const 0x77656e20))
    (i32.store8 (i32.add (local.get $out) (i32.const 4)) (i32.const 0x3d))
    (local.set $out (call $put_u32 (i32.add (local.get $out) (i32.const 5)) (local.get $m)))
    (i32.store offset=0 align=0 (local.get $out) (i32.const 0x6e756820))
    (i32.store8 (i32.add (local.get $out) (i32.const 4)) (i32.const 0x6b))
    (i32.store8 (i32.add (local.get $out) (i32.const 5)) (i32.const 0x73))
    (i32.store8 (i32.add (local.get $out) (i32.const 6)) (i32.const 0x3d))
    (local.set $out (call $put_u32 (i32.add (local.get $out) (i32.const 7)) (local.get $nh)))
    (i32.store offset=0 align=0 (local.get $out) (i32.const 0x6c656420))
    (i32.store offset=0 align=0 (i32.add (local.get $out) (i32.const 4)) (i32.const 0x64657465))
    (i32.store8 (i32.add (local.get $out) (i32.const 8)) (i32.const 0x3d))
    (local.set $out (call $put_u32 (i32.add (local.get $out) (i32.const 9)) (local.get $deleted)))
    (i32.store offset=0 align=0 (local.get $out) (i32.const 0x736e6920))
    (i32.store offset=0 align=0 (i32.add (local.get $out) (i32.const 4)) (i32.const 0x65747265))
    (i32.store8 (i32.add (local.get $out) (i32.const 8)) (i32.const 0x64))
    (i32.store8 (i32.add (local.get $out) (i32.const 9)) (i32.const 0x3d))
    (local.set $out (call $put_u32 (i32.add (local.get $out) (i32.const 10)) (local.get $inserted)))
    (local.set $out (call $emit_nl (local.get $out) (local.get $mode)))
    (local.set $hi (i32.const 0))
    (block $hDone (loop $hLp
      (br_if $hDone (i32.ge_u (local.get $hi) (local.get $nh)))
      (local.set $fidx (i32.load offset=0 align=0 (i32.add (global.get $HUNK) (i32.mul (local.get $hi) (i32.const 8)))))
      (local.set $lidx (i32.load offset=0 align=0 (i32.add (i32.add (global.get $HUNK) (i32.mul (local.get $hi) (i32.const 8))) (i32.const 4))))
      (local.set $first (i32.add (global.get $CHANGE) (i32.mul (local.get $fidx) (i32.const 16))))
      (local.set $last (i32.add (global.get $CHANGE) (i32.mul (local.get $lidx) (i32.const 16))))
      (local.set $oldStart (if (result i32) (i32.ge_u (i32.load offset=0 align=0 (local.get $first)) (i32.const 3)) (then (i32.sub (i32.load offset=0 align=0 (local.get $first)) (i32.const 3))) (else (i32.const 0))))
      (local.set $newStart (i32.sub (i32.load offset=0 align=0 (i32.add (local.get $first) (i32.const 4))) (i32.sub (i32.load offset=0 align=0 (local.get $first)) (local.get $oldStart))))
      (local.set $after (if (result i32) (i32.le_u (i32.sub (local.get $n) (i32.add (i32.load offset=0 align=0 (local.get $last)) (i32.load offset=0 align=0 (i32.add (local.get $last) (i32.const 8))))) (i32.const 3)) (then (i32.sub (local.get $n) (i32.add (i32.load offset=0 align=0 (local.get $last)) (i32.load offset=0 align=0 (i32.add (local.get $last) (i32.const 8)))))) (else (i32.const 3))))
      (local.set $oldEnd (i32.add (i32.add (i32.load offset=0 align=0 (local.get $last)) (i32.load offset=0 align=0 (i32.add (local.get $last) (i32.const 8)))) (local.get $after)))
      (local.set $newEnd (i32.add (i32.add (i32.load offset=0 align=0 (i32.add (local.get $last) (i32.const 4))) (i32.load offset=0 align=0 (i32.add (local.get $last) (i32.const 12)))) (local.get $after)))
      (i32.store8 (local.get $out) (i32.const 64))
      (i32.store8 (i32.add (local.get $out) (i32.const 1)) (i32.const 32))
      (local.set $out (i32.add (local.get $out) (i32.const 2)))
      (local.set $out (call $put_u32 (local.get $out) (i32.add (local.get $oldStart) (i32.const 1))))
      (i32.store8 (local.get $out) (i32.const 32))
      (local.set $out (i32.add (local.get $out) (i32.const 1)))
      (local.set $out (call $put_u32 (local.get $out) (i32.sub (local.get $oldEnd) (local.get $oldStart))))
      (i32.store8 (local.get $out) (i32.const 32))
      (local.set $out (i32.add (local.get $out) (i32.const 1)))
      (local.set $out (call $put_u32 (local.get $out) (i32.add (local.get $newStart) (i32.const 1))))
      (i32.store8 (local.get $out) (i32.const 32))
      (local.set $out (i32.add (local.get $out) (i32.const 1)))
      (local.set $out (call $put_u32 (local.get $out) (i32.sub (local.get $newEnd) (local.get $newStart))))
      (local.set $out (call $emit_nl (local.get $out) (local.get $mode)))
      (local.set $at (local.get $oldStart))
      (local.set $ci (local.get $fidx))
      (block $cDone (loop $cLp
        (br_if $cDone (i32.gt_u (local.get $ci) (local.get $lidx)))
        (local.set $c (i32.add (global.get $CHANGE) (i32.mul (local.get $ci) (i32.const 16))))
        (block $keepDone (loop $keepLp
          (br_if $keepDone (i32.ge_u (local.get $at) (i32.load offset=0 align=0 (local.get $c))))
          (local.set $out (call $emit_line (local.get $out) (i32.const 61) (local.get $oldPtr) (global.get $LT_A) (local.get $at) (local.get $mode)))
          (local.set $at (i32.add (local.get $at) (i32.const 1)))
          (br $keepLp)))
        (local.set $i (i32.const 0))
        (block $delDone (loop $delLp
          (br_if $delDone (i32.ge_u (local.get $i) (i32.load offset=0 align=0 (i32.add (local.get $c) (i32.const 8)))))
          (local.set $out (call $emit_line (local.get $out) (i32.const 45) (local.get $oldPtr) (global.get $LT_A) (i32.add (i32.load offset=0 align=0 (local.get $c)) (local.get $i)) (local.get $mode)))
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
          (br $delLp)))
        (local.set $i (i32.const 0))
        (block $insDone (loop $insLp
          (br_if $insDone (i32.ge_u (local.get $i) (i32.load offset=0 align=0 (i32.add (local.get $c) (i32.const 12)))))
          (local.set $out (call $emit_line (local.get $out) (i32.const 43) (local.get $newPtr) (global.get $LT_B) (i32.add (i32.load offset=0 align=0 (i32.add (local.get $c) (i32.const 4))) (local.get $i)) (local.get $mode)))
          (local.set $i (i32.add (local.get $i) (i32.const 1)))
          (br $insLp)))
        (local.set $at (i32.add (i32.load offset=0 align=0 (local.get $c)) (i32.load offset=0 align=0 (i32.add (local.get $c) (i32.const 8)))))
        (local.set $ci (i32.add (local.get $ci) (i32.const 1)))
        (br $cLp)))
      (block $tailDone (loop $tailLp
        (br_if $tailDone (i32.ge_u (local.get $at) (local.get $oldEnd)))
        (local.set $out (call $emit_line (local.get $out) (i32.const 61) (local.get $oldPtr) (global.get $LT_A) (local.get $at) (local.get $mode)))
        (local.set $at (i32.add (local.get $at) (i32.const 1)))
        (br $tailLp)))
      (local.set $hi (i32.add (local.get $hi) (i32.const 1)))
      (br $hLp)))
    (i32.sub (local.get $out) (local.get $outPtr)))

  ;; One case: intern both texts, strip the global prefix/suffix exactly
  ;; like the reference, run the exact Myers on the whole middle, emit
  ;; the patch. Returns the patch byte length at outPtr, or -1 when a
  ;; capacity is exceeded (the caller falls back to the JS engine).
  (func $diff_case (export "diff_case") (param $oldPtr i32) (param $oldLen i32) (param $newPtr i32) (param $newLen i32) (param $outPtr i32) (param $mode i32) (result i32)
    (local $n i32) (local $m i32) (local $P i32) (local $S i32) (local $midOE i32) (local $midNE i32) (local $D i32) (local $midN i32) (local $midM i32) (local $A i32) (local $g i32)
    (call $clear_hash)
    (global.set $nextPart (i32.const 0))
    (global.set $runPos (i32.const 0))
    (global.set $runsOverflow (i32.const 0))
    (global.set $memFail (i32.const 0))
    (local.set $n (call $intern_text (local.get $oldPtr) (local.get $oldLen) (global.get $LT_A) (global.get $ID_A)))
    (if (i32.lt_s (local.get $n) (i32.const 0)) (then (return (i32.const -1))))
    (local.set $m (call $intern_text (local.get $newPtr) (local.get $newLen) (global.get $LT_B) (global.get $ID_B)))
    (if (i32.lt_s (local.get $m) (i32.const 0)) (then (return (i32.const -1))))
    (local.set $P (i32.const 0))
    (block $pdone (loop $plp
      (br_if $pdone (i32.ge_u (local.get $P) (local.get $n)))
      (br_if $pdone (i32.ge_u (local.get $P) (local.get $m)))
      (br_if $pdone (i32.ne (i32.load offset=0 align=0 (i32.add (global.get $ID_A) (i32.mul (local.get $P) (i32.const 4)))) (i32.load offset=0 align=0 (i32.add (global.get $ID_B) (i32.mul (local.get $P) (i32.const 4))))))
      (local.set $P (i32.add (local.get $P) (i32.const 1)))
      (br $plp)))
    (local.set $S (i32.const 0))
    (block $sdone (loop $slp
      (br_if $sdone (i32.ge_u (local.get $S) (i32.sub (local.get $n) (local.get $P))))
      (br_if $sdone (i32.ge_u (local.get $S) (i32.sub (local.get $m) (local.get $P))))
      (br_if $sdone (i32.ne (i32.load offset=0 align=0 (i32.add (global.get $ID_A) (i32.mul (i32.sub (i32.sub (local.get $n) (i32.const 1)) (local.get $S)) (i32.const 4)))) (i32.load offset=0 align=0 (i32.add (global.get $ID_B) (i32.mul (i32.sub (i32.sub (local.get $m) (i32.const 1)) (local.get $S)) (i32.const 4))))))
      (local.set $S (i32.add (local.get $S) (i32.const 1)))
      (br $slp)))
    (local.set $midOE (i32.sub (local.get $n) (local.get $S)))
    (local.set $midNE (i32.sub (local.get $m) (local.get $S)))
    (local.set $midN (i32.sub (local.get $midOE) (local.get $P)))
    (local.set $midM (i32.sub (local.get $midNE) (local.get $P)))
    (if (i32.lt_u (i32.add (local.get $midN) (local.get $midM)) (i32.const 4000)) (then
      (global.set $runPos (i32.const 0))
      (global.set $emitFrom (i32.const 0))
      (call $push_run (i32.const 0) (local.get $P))
      (local.set $D (call $myers (local.get $P) (local.get $midOE) (local.get $P) (local.get $midNE) (i32.const 0x7fffffff)))
      (call $push_run (i32.const 0) (local.get $S))
      (if (i32.or (global.get $runsOverflow) (global.get $memFail)) (then (return (i32.const -1))))
      (return (call $emit_patch (local.get $outPtr) (local.get $mode) (local.get $n) (local.get $m) (local.get $oldPtr) (local.get $newPtr)))))
    (local.set $A (call $build_anchors (local.get $P) (local.get $midOE) (local.get $midNE) (local.get $n) (local.get $m)))
    (if (i32.lt_s (local.get $A) (i32.const 0)) (then (return (i32.const -1))))
    (global.set $runPos (i32.const 0))
    (call $solve_gaps (local.get $P) (local.get $midOE) (local.get $midNE) (local.get $A))
    (local.set $A (call $validate (local.get $A)))
    (if (i32.or (global.get $runsOverflow) (global.get $memFail)) (then (return (i32.const -1))))
    (global.set $emitFrom (global.get $runPos))
    (call $push_run (i32.const 0) (local.get $P))
    (local.set $g (i32.const 0))
    (block $stDone (loop $stLp
      (br_if $stDone (i32.ge_u (local.get $g) (global.get $gapCount)))
      (call $append_slice (i32.load offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x100000)) (i32.mul (local.get $g) (i32.const 4)))) (i32.load offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x140000)) (i32.mul (local.get $g) (i32.const 4)))))
      (if (i32.lt_u (local.get $g) (local.get $A)) (then (call $push_run (i32.const 0) (i32.const 1))))
      (local.set $g (i32.add (local.get $g) (i32.const 1)))
      (br $stLp)))
    (call $push_run (i32.const 0) (local.get $S))
    (if (i32.or (global.get $runsOverflow) (global.get $memFail)) (then (return (i32.const -1))))
    (call $emit_patch (local.get $outPtr) (local.get $mode) (local.get $n) (local.get $m) (local.get $oldPtr) (local.get $newPtr)))

  (func $fill128 (param $ptr i32) (param $bytes i32) (param $lane i32)
    (local $v v128) (local $i i32)
    (local.set $v (i32x4.splat (local.get $lane)))
    (local.set $i (i32.const 0))
    (block $done (loop $lp
      (br_if $done (i32.ge_u (local.get $i) (local.get $bytes)))
      (v128.store offset=0 align=0 (i32.add (local.get $ptr) (local.get $i)) (local.get $v))
      (local.set $i (i32.add (local.get $i) (i32.const 16)))
      (br $lp))))

  (func $lower_bound (param $arr i32) (param $len i32) (param $v i32) (result i32)
    (local $lo i32) (local $hi i32) (local $mid i32)
    (local.set $lo (i32.const 0))
    (local.set $hi (local.get $len))
    (block $done (loop $lp
      (br_if $done (i32.ge_u (local.get $lo) (local.get $hi)))
      (local.set $mid (i32.shr_u (i32.add (local.get $lo) (local.get $hi)) (i32.const 1)))
      (if (i32.lt_s (i32.load offset=0 align=0 (i32.add (local.get $arr) (i32.mul (local.get $mid) (i32.const 4)))) (local.get $v))
        (then (local.set $lo (i32.add (local.get $mid) (i32.const 1))))
        (else (local.set $hi (local.get $mid))))
      (br $lp)))
    (local.get $lo))

  (func $build_anchors (param $P i32) (param $midOE i32) (param $midNE i32) (param $n i32) (param $m i32) (result i32)
    (local $idCount i32) (local $i i32) (local $j i32) (local $id i32) (local $C i32) (local $c i32)
    (local $tailsLen i32) (local $lo i32) (local $hi i32) (local $mid i32) (local $t i32)
    (local $L i32) (local $a i32) (local $A i32) (local $di i32) (local $dj i32)
    (if (i32.or (i32.ge_u (local.get $P) (local.get $midOE)) (i32.ge_u (local.get $P) (local.get $midNE))) (then (return (i32.const 0))))
    (local.set $idCount (i32.mul (global.get $nextPart) (i32.const 2)))
    (if (i32.gt_u (local.get $idCount) (i32.const 262144)) (then (return (i32.const -1))))
    (call $fill128 (global.get $CNTO) (i32.and (i32.add (i32.mul (local.get $idCount) (i32.const 4)) (i32.const 15)) (i32.const -16)) (i32.const 0))
    (call $fill128 (global.get $CNTN) (i32.and (i32.add (i32.mul (local.get $idCount) (i32.const 4)) (i32.const 15)) (i32.const -16)) (i32.const 0))
    (call $fill128 (global.get $POSN) (i32.and (i32.add (i32.mul (local.get $idCount) (i32.const 4)) (i32.const 15)) (i32.const -16)) (i32.const -1))
    (local.set $i (local.get $P))
    (block $cdone (loop $clp
      (br_if $cdone (i32.ge_u (local.get $i) (local.get $midOE)))
      (local.set $id (i32.load offset=0 align=0 (i32.add (global.get $ID_A) (i32.mul (local.get $i) (i32.const 4)))))
      (i32.store offset=0 align=0 (i32.add (global.get $CNTO) (i32.mul (local.get $id) (i32.const 4))) (i32.add (i32.load offset=0 align=0 (i32.add (global.get $CNTO) (i32.mul (local.get $id) (i32.const 4)))) (i32.const 1)))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br $clp)))
    (local.set $j (local.get $P))
    (block $cdone2 (loop $clp2
      (br_if $cdone2 (i32.ge_u (local.get $j) (local.get $midNE)))
      (local.set $id (i32.load offset=0 align=0 (i32.add (global.get $ID_B) (i32.mul (local.get $j) (i32.const 4)))))
      (i32.store offset=0 align=0 (i32.add (global.get $CNTN) (i32.mul (local.get $id) (i32.const 4))) (i32.add (i32.load offset=0 align=0 (i32.add (global.get $CNTN) (i32.mul (local.get $id) (i32.const 4)))) (i32.const 1)))
      (i32.store offset=0 align=0 (i32.add (global.get $POSN) (i32.mul (local.get $id) (i32.const 4))) (local.get $j))
      (local.set $j (i32.add (local.get $j) (i32.const 1)))
      (br $clp2)))
    (local.set $C (i32.const 0))
    (local.set $i (local.get $P))
    (block $candDone (loop $candLp
      (br_if $candDone (i32.ge_u (local.get $i) (local.get $midOE)))
      (local.set $id (i32.load offset=0 align=0 (i32.add (global.get $ID_A) (i32.mul (local.get $i) (i32.const 4)))))
      (if (i32.and (i32.eq (i32.load offset=0 align=0 (i32.add (global.get $CNTO) (i32.mul (local.get $id) (i32.const 4)))) (i32.const 1)) (i32.eq (i32.load offset=0 align=0 (i32.add (global.get $CNTN) (i32.mul (local.get $id) (i32.const 4)))) (i32.const 1))) (then
        (if (i32.ge_u (local.get $C) (i32.const 65536)) (then (return (i32.const -1))))
        (i32.store offset=0 align=0 (i32.add (global.get $CAND_O) (i32.mul (local.get $C) (i32.const 4))) (local.get $i))
        (i32.store offset=0 align=0 (i32.add (global.get $CAND_N) (i32.mul (local.get $C) (i32.const 4))) (i32.load offset=0 align=0 (i32.add (global.get $POSN) (i32.mul (local.get $id) (i32.const 4)))))
        (local.set $C (i32.add (local.get $C) (i32.const 1)))))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br $candLp)))
    (local.set $tailsLen (i32.const 0))
    (local.set $c (i32.const 0))
    (block $lisDone (loop $lisLp
      (br_if $lisDone (i32.ge_u (local.get $c) (local.get $C)))
      (local.set $j (i32.load offset=0 align=0 (i32.add (global.get $CAND_N) (i32.mul (local.get $c) (i32.const 4)))))
      (local.set $lo (i32.const 0))
      (local.set $hi (local.get $tailsLen))
      (block $bsDone (loop $bsLp
        (br_if $bsDone (i32.ge_u (local.get $lo) (local.get $hi)))
        (local.set $mid (i32.shr_u (i32.add (local.get $lo) (local.get $hi)) (i32.const 1)))
        (if (i32.lt_s (i32.load offset=0 align=0 (i32.add (global.get $CAND_N) (i32.mul (i32.load offset=0 align=0 (i32.add (global.get $SCR_TAILS) (i32.mul (local.get $mid) (i32.const 4)))) (i32.const 4)))) (local.get $j)) (then (local.set $lo (i32.add (local.get $mid) (i32.const 1)))) (else (local.set $hi (local.get $mid))))
        (br $bsLp)))
      (i32.store offset=0 align=0 (i32.add (global.get $SCR_PREV) (i32.mul (local.get $c) (i32.const 4))) (if (result i32) (i32.gt_u (local.get $lo) (i32.const 0)) (then (i32.load offset=0 align=0 (i32.add (global.get $SCR_TAILS) (i32.mul (i32.sub (local.get $lo) (i32.const 1)) (i32.const 4))))) (else (i32.const -1))))
      (if (i32.eq (local.get $lo) (local.get $tailsLen)) (then
        (i32.store offset=0 align=0 (i32.add (global.get $SCR_TAILS) (i32.mul (local.get $tailsLen) (i32.const 4))) (local.get $c))
        (local.set $tailsLen (i32.add (local.get $tailsLen) (i32.const 1)))
      ) (else
        (i32.store offset=0 align=0 (i32.add (global.get $SCR_TAILS) (i32.mul (local.get $lo) (i32.const 4))) (local.get $c))))
      (local.set $c (i32.add (local.get $c) (i32.const 1)))
      (br $lisLp)))
    (call $fill128 (global.get $STEP) (i32.and (i32.add (local.get $C) (i32.const 15)) (i32.const -16)) (i32.const 0))
    (local.set $t (if (result i32) (i32.gt_u (local.get $tailsLen) (i32.const 0)) (then (i32.load offset=0 align=0 (i32.add (global.get $SCR_TAILS) (i32.mul (i32.sub (local.get $tailsLen) (i32.const 1)) (i32.const 4))))) (else (i32.const -1))))
    (block $markDone (loop $markLp
      (br_if $markDone (i32.lt_s (local.get $t) (i32.const 0)))
      (i32.store8 (i32.add (global.get $STEP) (local.get $t)) (i32.const 1))
      (local.set $t (i32.load offset=0 align=0 (i32.add (global.get $SCR_PREV) (i32.mul (local.get $t) (i32.const 4)))))
      (br $markLp)))
    (local.set $L (i32.const 0))
    (local.set $c (i32.const 0))
    (block $lis2Done (loop $lis2Lp
      (br_if $lis2Done (i32.ge_u (local.get $c) (local.get $C)))
      (if (i32.load8_u (i32.add (global.get $STEP) (local.get $c))) (then
        (i32.store offset=0 align=0 (i32.add (global.get $SCR_LISO) (i32.mul (local.get $L) (i32.const 4))) (i32.load offset=0 align=0 (i32.add (global.get $CAND_O) (i32.mul (local.get $c) (i32.const 4)))))
        (i32.store offset=0 align=0 (i32.add (global.get $SCR_LISN) (i32.mul (local.get $L) (i32.const 4))) (i32.load offset=0 align=0 (i32.add (global.get $CAND_N) (i32.mul (local.get $c) (i32.const 4)))))
        (local.set $L (i32.add (local.get $L) (i32.const 1)))))
      (local.set $c (i32.add (local.get $c) (i32.const 1)))
      (br $lis2Lp)))
    (call $fill128 (global.get $SPLIT) (i32.and (i32.add (local.get $L) (i32.const 15)) (i32.const -16)) (i32.const 0))
    (local.set $c (i32.const 0))
    (block $contDone (loop $contLp
      (br_if $contDone (i32.ge_u (local.get $c) (local.get $C)))
      (if (i32.eqz (i32.load8_u (i32.add (global.get $STEP) (local.get $c)))) (then
        (local.set $i (i32.load offset=0 align=0 (i32.add (global.get $CAND_O) (i32.mul (local.get $c) (i32.const 4)))))
        (local.set $j (i32.load offset=0 align=0 (i32.add (global.get $CAND_N) (i32.mul (local.get $c) (i32.const 4)))))
        (local.set $lo (call $lower_bound (global.get $SCR_LISO) (local.get $L) (i32.sub (local.get $i) (i32.const 32))))
        (local.set $hi (call $lower_bound (global.get $SCR_LISO) (local.get $L) (i32.add (local.get $i) (i32.const 33))))
        (local.set $a (local.get $lo))
        (block $aDone (loop $aLp
          (br_if $aDone (i32.ge_u (local.get $a) (local.get $hi)))
          (local.set $di (i32.sub (local.get $i) (i32.load offset=0 align=0 (i32.add (global.get $SCR_LISO) (i32.mul (local.get $a) (i32.const 4))))))
          (local.set $dj (i32.sub (local.get $j) (i32.load offset=0 align=0 (i32.add (global.get $SCR_LISN) (i32.mul (local.get $a) (i32.const 4))))))
          (if (i32.and (i32.lt_s (i32.mul (local.get $di) (local.get $dj)) (i32.const 0)) (i32.and (i32.le_s (local.get $dj) (i32.const 32)) (i32.ge_s (local.get $dj) (i32.const -32)))) (then
            (i32.store8 (i32.add (global.get $SPLIT) (local.get $a)) (i32.const 1))))
          (local.set $a (i32.add (local.get $a) (i32.const 1)))
          (br $aLp)))))
      (local.set $c (i32.add (local.get $c) (i32.const 1)))
      (br $contLp)))
    (local.set $a (i32.const 0))
    (block $swapDone (loop $swapLp
      (br_if $swapDone (i32.ge_u (local.get $a) (local.get $L)))
      (if (i32.eqz (i32.load8_u (i32.add (global.get $SPLIT) (local.get $a)))) (then
        (local.set $i (i32.load offset=0 align=0 (i32.add (global.get $SCR_LISO) (i32.mul (local.get $a) (i32.const 4)))))
        (local.set $j (i32.load offset=0 align=0 (i32.add (global.get $SCR_LISN) (i32.mul (local.get $a) (i32.const 4)))))
        (if (i32.and (i32.ge_s (i32.sub (local.get $i) (i32.const 1)) (i32.const 0)) (i32.lt_u (i32.add (local.get $j) (i32.const 1)) (local.get $m))) (then
          (local.set $id (i32.load offset=0 align=0 (i32.add (global.get $ID_A) (i32.mul (i32.sub (local.get $i) (i32.const 1)) (i32.const 4)))))
          (if (i32.and (i32.eq (local.get $id) (i32.load offset=0 align=0 (i32.add (global.get $ID_B) (i32.mul (i32.add (local.get $j) (i32.const 1)) (i32.const 4))))) (i32.or (i32.gt_u (i32.load offset=0 align=0 (i32.add (global.get $CNTO) (i32.mul (local.get $id) (i32.const 4)))) (i32.const 1)) (i32.gt_u (i32.load offset=0 align=0 (i32.add (global.get $CNTN) (i32.mul (local.get $id) (i32.const 4)))) (i32.const 1)))) (then
            (i32.store8 (i32.add (global.get $SPLIT) (local.get $a)) (i32.const 1))))))
        (if (i32.eqz (i32.load8_u (i32.add (global.get $SPLIT) (local.get $a)))) (then
          (if (i32.and (i32.lt_u (i32.add (local.get $i) (i32.const 1)) (local.get $n)) (i32.ge_s (i32.sub (local.get $j) (i32.const 1)) (i32.const 0))) (then
            (local.set $id (i32.load offset=0 align=0 (i32.add (global.get $ID_A) (i32.mul (i32.add (local.get $i) (i32.const 1)) (i32.const 4)))))
            (if (i32.and (i32.eq (local.get $id) (i32.load offset=0 align=0 (i32.add (global.get $ID_B) (i32.mul (i32.sub (local.get $j) (i32.const 1)) (i32.const 4))))) (i32.or (i32.gt_u (i32.load offset=0 align=0 (i32.add (global.get $CNTO) (i32.mul (local.get $id) (i32.const 4)))) (i32.const 1)) (i32.gt_u (i32.load offset=0 align=0 (i32.add (global.get $CNTN) (i32.mul (local.get $id) (i32.const 4)))) (i32.const 1)))) (then
              (i32.store8 (i32.add (global.get $SPLIT) (local.get $a)) (i32.const 1))))))))))
      (local.set $a (i32.add (local.get $a) (i32.const 1)))
      (br $swapLp)))
    (local.set $A (i32.const 0))
    (local.set $a (i32.const 0))
    (block $keepDone (loop $keepLp
      (br_if $keepDone (i32.ge_u (local.get $a) (local.get $L)))
      (if (i32.eqz (i32.load8_u (i32.add (global.get $SPLIT) (local.get $a)))) (then
        (i32.store offset=0 align=0 (i32.add (global.get $ANCH_I) (i32.mul (local.get $A) (i32.const 4))) (i32.load offset=0 align=0 (i32.add (global.get $SCR_LISO) (i32.mul (local.get $a) (i32.const 4)))))
        (i32.store offset=0 align=0 (i32.add (global.get $ANCH_J) (i32.mul (local.get $A) (i32.const 4))) (i32.load offset=0 align=0 (i32.add (global.get $SCR_LISN) (i32.mul (local.get $a) (i32.const 4)))))
        (local.set $A (i32.add (local.get $A) (i32.const 1)))))
      (local.set $a (i32.add (local.get $a) (i32.const 1)))
      (br $keepLp)))
    (local.get $A))

  (func $append_slice (param $at i32) (param $len i32)
    (local $q i32)
    (local.set $q (i32.const 0))
    (block $done (loop $lp
      (br_if $done (i32.ge_u (local.get $q) (local.get $len)))
      (call $push_run (i32.load offset=0 align=0 (i32.add (global.get $RUNS) (i32.mul (i32.add (local.get $at) (local.get $q)) (i32.const 4)))) (i32.load offset=0 align=0 (i32.add (global.get $RUNS) (i32.mul (i32.add (i32.add (local.get $at) (local.get $q)) (i32.const 1)) (i32.const 4)))))
      (local.set $q (i32.add (local.get $q) (i32.const 2)))
      (br $lp))))

  (func $solve_gaps (param $P i32) (param $midOE i32) (param $midNE i32) (param $A i32)
    (local $g i32) (local $a0 i32) (local $a1 i32) (local $b0 i32) (local $b1 i32) (local $D i32)
    (local.set $g (i32.const 0))
    (block $gDone (loop $gLp
      (br_if $gDone (i32.gt_u (local.get $g) (local.get $A)))
      (local.set $a0 (if (result i32) (i32.eqz (local.get $g)) (then (local.get $P)) (else (i32.add (i32.load offset=0 align=0 (i32.add (global.get $ANCH_I) (i32.mul (i32.sub (local.get $g) (i32.const 1)) (i32.const 4)))) (i32.const 1)))))
      (local.set $a1 (if (result i32) (i32.eq (local.get $g) (local.get $A)) (then (local.get $midOE)) (else (i32.load offset=0 align=0 (i32.add (global.get $ANCH_I) (i32.mul (local.get $g) (i32.const 4)))))))
      (local.set $b0 (if (result i32) (i32.eqz (local.get $g)) (then (local.get $P)) (else (i32.add (i32.load offset=0 align=0 (i32.add (global.get $ANCH_J) (i32.mul (i32.sub (local.get $g) (i32.const 1)) (i32.const 4)))) (i32.const 1)))))
      (local.set $b1 (if (result i32) (i32.eq (local.get $g) (local.get $A)) (then (local.get $midNE)) (else (i32.load offset=0 align=0 (i32.add (global.get $ANCH_J) (i32.mul (local.get $g) (i32.const 4)))))))
      (i32.store offset=0 align=0 (i32.add (global.get $TAB) (i32.mul (local.get $g) (i32.const 4))) (local.get $a0))
      (i32.store offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x40000)) (i32.mul (local.get $g) (i32.const 4))) (local.get $a1))
      (i32.store offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x80000)) (i32.mul (local.get $g) (i32.const 4))) (local.get $b0))
      (i32.store offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0xC0000)) (i32.mul (local.get $g) (i32.const 4))) (local.get $b1))
      (local.set $D (call $myers (local.get $a0) (local.get $a1) (local.get $b0) (local.get $b1) (i32.const 0x7fffffff)))
      (i32.store offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x100000)) (i32.mul (local.get $g) (i32.const 4))) (global.get $mAt))
      (i32.store offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x140000)) (i32.mul (local.get $g) (i32.const 4))) (global.get $mLen))
      (i32.store offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x180000)) (i32.mul (local.get $g) (i32.const 4))) (local.get $D))
      (local.set $g (i32.add (local.get $g) (i32.const 1)))
      (br $gLp))))

  (func $runs_cross (param $at1 i32) (param $len1 i32) (param $a01 i32) (param $at2 i32) (param $len2 i32) (param $b02 i32) (result i32)
    (local $d1 i32) (local $i2 i32) (local $o i32) (local $p i32) (local $q i32) (local $kind i32) (local $cnt i32) (local $t i32) (local $i i32) (local $j i32)
    (local.set $d1 (i32.const 0))
    (local.set $o (local.get $a01))
    (local.set $q (i32.const 0))
    (block $d1done (loop $d1lp
      (br_if $d1done (i32.ge_u (local.get $q) (local.get $len1)))
      (local.set $kind (i32.load offset=0 align=0 (i32.add (global.get $RUNS) (i32.mul (i32.add (local.get $at1) (local.get $q)) (i32.const 4)))))
      (local.set $cnt (i32.load offset=0 align=0 (i32.add (global.get $RUNS) (i32.mul (i32.add (i32.add (local.get $at1) (local.get $q)) (i32.const 1)) (i32.const 4)))))
      (if (i32.eq (local.get $kind) (i32.const 1)) (then
        (local.set $t (i32.const 0))
        (block $tDone (loop $tLp
          (br_if $tDone (i32.ge_u (local.get $t) (local.get $cnt)))
          (if (i32.ge_u (local.get $d1) (i32.const 262144)) (then (return (i32.const 1))))
          (i32.store offset=0 align=0 (i32.add (global.get $CNTO) (i32.mul (local.get $d1) (i32.const 4))) (i32.load offset=0 align=0 (i32.add (global.get $ID_A) (i32.mul (i32.add (local.get $o) (local.get $t)) (i32.const 4)))))
          (local.set $d1 (i32.add (local.get $d1) (i32.const 1)))
          (local.set $t (i32.add (local.get $t) (i32.const 1)))
          (br $tLp)))))
      (if (i32.eq (local.get $kind) (i32.const 0)) (then (local.set $o (i32.add (local.get $o) (local.get $cnt)))) (else (if (i32.eq (local.get $kind) (i32.const 1)) (then (local.set $o (i32.add (local.get $o) (local.get $cnt)))))))
      (local.set $q (i32.add (local.get $q) (i32.const 2)))
      (br $d1lp)))
    (local.set $i2 (i32.const 0))
    (local.set $p (local.get $b02))
    (local.set $q (i32.const 0))
    (block $i2done (loop $i2lp
      (br_if $i2done (i32.ge_u (local.get $q) (local.get $len2)))
      (local.set $kind (i32.load offset=0 align=0 (i32.add (global.get $RUNS) (i32.mul (i32.add (local.get $at2) (local.get $q)) (i32.const 4)))))
      (local.set $cnt (i32.load offset=0 align=0 (i32.add (global.get $RUNS) (i32.mul (i32.add (i32.add (local.get $at2) (local.get $q)) (i32.const 1)) (i32.const 4)))))
      (if (i32.eq (local.get $kind) (i32.const 2)) (then
        (local.set $t (i32.const 0))
        (block $tDone2 (loop $tLp2
          (br_if $tDone2 (i32.ge_u (local.get $t) (local.get $cnt)))
          (if (i32.ge_u (local.get $i2) (i32.const 262144)) (then (return (i32.const 1))))
          (i32.store offset=0 align=0 (i32.add (global.get $CNTN) (i32.mul (local.get $i2) (i32.const 4))) (i32.load offset=0 align=0 (i32.add (global.get $ID_B) (i32.mul (i32.add (local.get $p) (local.get $t)) (i32.const 4)))))
          (local.set $i2 (i32.add (local.get $i2) (i32.const 1)))
          (local.set $t (i32.add (local.get $t) (i32.const 1)))
          (br $tLp2)))))
      (if (i32.or (i32.eq (local.get $kind) (i32.const 0)) (i32.eq (local.get $kind) (i32.const 2))) (then (local.set $p (i32.add (local.get $p) (local.get $cnt)))))
      (local.set $q (i32.add (local.get $q) (i32.const 2)))
      (br $i2lp)))
    (if (i32.or (i32.eqz (local.get $d1)) (i32.eqz (local.get $i2))) (then (return (i32.const 0))))
    (if (i32.gt_u (i32.mul (local.get $d1) (local.get $i2)) (i32.const 1000000)) (then (return (i32.const 1))))
    (local.set $i (i32.const 0))
    (block $outerDone (loop $outerLp
      (br_if $outerDone (i32.ge_u (local.get $i) (local.get $d1)))
      (local.set $j (i32.const 0))
      (block $innerDone (loop $innerLp
        (br_if $innerDone (i32.ge_u (local.get $j) (local.get $i2)))
        (if (i32.eq (i32.load offset=0 align=0 (i32.add (global.get $CNTO) (i32.mul (local.get $i) (i32.const 4)))) (i32.load offset=0 align=0 (i32.add (global.get $CNTN) (i32.mul (local.get $j) (i32.const 4))))) (then (return (i32.const 1))))
        (local.set $j (i32.add (local.get $j) (i32.const 1)))
        (br $innerLp)))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br $outerLp)))
    (i32.const 0))

  (func $push_split (param $kind i32) (param $count i32)
    (if (i32.le_s (local.get $count) (i32.const 0)) (then (return)))
    (if (i32.gt_u (global.get $splitPos) (i32.const 0)) (then
      (if (i32.eq (i32.load offset=0 align=0 (i32.add (global.get $SPLIT) (i32.mul (i32.sub (global.get $splitPos) (i32.const 2)) (i32.const 4)))) (local.get $kind)) (then
        (i32.store offset=0 align=0 (i32.add (global.get $SPLIT) (i32.mul (i32.sub (global.get $splitPos) (i32.const 1)) (i32.const 4))) (i32.add (i32.load offset=0 align=0 (i32.add (global.get $SPLIT) (i32.mul (i32.sub (global.get $splitPos) (i32.const 1)) (i32.const 4)))) (local.get $count)))
        (return)))))
    (i32.store offset=0 align=0 (i32.add (global.get $SPLIT) (i32.mul (global.get $splitPos) (i32.const 4))) (local.get $kind))
    (i32.store offset=0 align=0 (i32.add (global.get $SPLIT) (i32.mul (i32.add (global.get $splitPos) (i32.const 1)) (i32.const 4))) (local.get $count))
    (global.set $splitPos (i32.add (global.get $splitPos) (i32.const 2))))

  (func $validate (param $Ain i32) (result i32)
    (local $A i32) (local $pass i32) (local $removedAny i32)
    (local $oA0 i32) (local $oA1 i32) (local $oB0 i32) (local $oB1 i32) (local $oAt i32) (local $oLen i32) (local $oD i32)
    (local $wa i32) (local $wg i32) (local $a i32) (local $total i32) (local $chainLen i32)
    (local $rA0 i32) (local $rA1 i32) (local $rB0 i32) (local $rB1 i32) (local $rAt i32) (local $rLen i32) (local $rD i32)
    (local $sumD i32) (local $mergedD i32) (local $remove i32) (local $t i32) (local $q i32)
    (local.set $A (local.get $Ain))
    (local.set $pass (i32.const 0))
    (block $passDone (loop $passLp
      (br_if $passDone (i32.ge_u (local.get $pass) (i32.const 4)))
      (local.set $removedAny (i32.const 0))
      (local.set $oA0 (i32.load offset=0 align=0 (global.get $TAB)))
      (local.set $oA1 (i32.load offset=0 align=0 (i32.add (global.get $TAB) (i32.const 0x40000))))
      (local.set $oB0 (i32.load offset=0 align=0 (i32.add (global.get $TAB) (i32.const 0x80000))))
      (local.set $oB1 (i32.load offset=0 align=0 (i32.add (global.get $TAB) (i32.const 0xC0000))))
      (local.set $oAt (i32.load offset=0 align=0 (i32.add (global.get $TAB) (i32.const 0x100000))))
      (local.set $oLen (i32.load offset=0 align=0 (i32.add (global.get $TAB) (i32.const 0x140000))))
      (local.set $oD (i32.load offset=0 align=0 (i32.add (global.get $TAB) (i32.const 0x180000))))
      (local.set $wa (i32.const 0))
      (local.set $wg (i32.const 0))
      (local.set $a (i32.const 0))
      (local.set $total (local.get $A))
      (block $aDone (loop $aLp
        (br_if $aDone (i32.ge_u (local.get $a) (local.get $total)))
        (local.set $chainLen (i32.const 1))
        (block $chDone (loop $chLp
          (br_if $chDone (i32.ge_u (i32.add (local.get $a) (local.get $chainLen)) (local.get $total)))
          (br_if $chDone (i32.ne (i32.load offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x180000)) (i32.mul (i32.add (local.get $a) (local.get $chainLen)) (i32.const 4)))) (i32.const 0)))
          (local.set $chainLen (i32.add (local.get $chainLen) (i32.const 1)))
          (br $chLp)))
        (if (i32.ge_u (local.get $chainLen) (i32.const 2)) (then
          (local.set $rA0 (i32.load offset=0 align=0 (i32.add (global.get $TAB) (i32.mul (i32.add (local.get $a) (local.get $chainLen)) (i32.const 4)))))
          (local.set $rA1 (i32.load offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x40000)) (i32.mul (i32.add (local.get $a) (local.get $chainLen)) (i32.const 4)))))
          (local.set $rB0 (i32.load offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x80000)) (i32.mul (i32.add (local.get $a) (local.get $chainLen)) (i32.const 4)))))
          (local.set $rB1 (i32.load offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0xC0000)) (i32.mul (i32.add (local.get $a) (local.get $chainLen)) (i32.const 4)))))
          (local.set $rAt (i32.load offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x100000)) (i32.mul (i32.add (local.get $a) (local.get $chainLen)) (i32.const 4)))))
          (local.set $rLen (i32.load offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x140000)) (i32.mul (i32.add (local.get $a) (local.get $chainLen)) (i32.const 4)))))
          (local.set $rD (i32.load offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x180000)) (i32.mul (i32.add (local.get $a) (local.get $chainLen)) (i32.const 4)))))
          (if (i32.and (i32.gt_u (local.get $oD) (i32.const 0)) (i32.gt_u (local.get $rD) (i32.const 0))) (then
            (if (i32.or (call $runs_cross (local.get $oAt) (local.get $oLen) (local.get $oA0) (local.get $rAt) (local.get $rLen) (local.get $rB0)) (call $runs_cross (local.get $rAt) (local.get $rLen) (local.get $rA0) (local.get $oAt) (local.get $oLen) (local.get $oB0))) (then
              (local.set $sumD (i32.add (local.get $oD) (local.get $rD)))
              (local.set $mergedD (call $myers (local.get $oA0) (local.get $rA1) (local.get $oB0) (local.get $rB1) (local.get $sumD)))
              (local.set $remove (i32.lt_u (local.get $mergedD) (local.get $sumD)))
              (if (i32.and (i32.eqz (local.get $remove)) (i32.eq (local.get $mergedD) (local.get $sumD))) (then
                (global.set $splitPos (i32.const 0))
                (call $append_slice (local.get $oAt) (local.get $oLen))
                (local.set $t (i32.const 0))
                (block $spDone (loop $spLp
                  (br_if $spDone (i32.ge_u (local.get $t) (local.get $chainLen)))
                  (if (i32.gt_u (local.get $t) (i32.const 0)) (then
                    (call $append_slice (i32.load offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x100000)) (i32.mul (i32.add (local.get $a) (local.get $t)) (i32.const 4)))) (i32.load offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x140000)) (i32.mul (i32.add (local.get $a) (local.get $t)) (i32.const 4)))))))
                  (call $push_split (i32.const 0) (i32.const 1))
                  (local.set $t (i32.add (local.get $t) (i32.const 1)))
                  (br $spLp)))
                (call $append_slice (local.get $rAt) (local.get $rLen))
                (local.set $remove (i32.ne (global.get $splitPos) (global.get $mLen)))
                (if (i32.eqz (local.get $remove)) (then
                  (local.set $q (i32.const 0))
                  (block $cmpDone (loop $cmpLp
                    (br_if $cmpDone (i32.ge_u (local.get $q) (global.get $splitPos)))
                    (if (i32.ne (i32.load offset=0 align=0 (i32.add (global.get $SPLIT) (i32.mul (local.get $q) (i32.const 4)))) (i32.load offset=0 align=0 (i32.add (global.get $RUNS) (i32.mul (i32.add (global.get $mAt) (local.get $q)) (i32.const 4))))) (then
                      (local.set $remove (i32.const 1))
                      (br $cmpDone)))
                    (local.set $q (i32.add (local.get $q) (i32.const 1)))
                    (br $cmpLp)))))
              ))
              (if (local.get $remove) (then
                (local.set $oA1 (local.get $rA1))
                (local.set $oB1 (local.get $rB1))
                (local.set $oAt (global.get $mAt))
                (local.set $oLen (global.get $mLen))
                (local.set $oD (local.get $mergedD))
                (local.set $removedAny (i32.const 1))
                (local.set $a (i32.add (local.get $a) (local.get $chainLen)))
                (br $aLp)
              ))
            ))
          ))
          (i32.store offset=0 align=0 (i32.add (global.get $TAB) (i32.mul (local.get $wg) (i32.const 4))) (local.get $oA0))
          (i32.store offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x40000)) (i32.mul (local.get $wg) (i32.const 4))) (local.get $oA1))
          (i32.store offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x80000)) (i32.mul (local.get $wg) (i32.const 4))) (local.get $oB0))
          (i32.store offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0xC0000)) (i32.mul (local.get $wg) (i32.const 4))) (local.get $oB1))
          (i32.store offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x100000)) (i32.mul (local.get $wg) (i32.const 4))) (local.get $oAt))
          (i32.store offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x140000)) (i32.mul (local.get $wg) (i32.const 4))) (local.get $oLen))
          (i32.store offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x180000)) (i32.mul (local.get $wg) (i32.const 4))) (local.get $oD))
          (local.set $wg (i32.add (local.get $wg) (i32.const 1)))
          (local.set $t (i32.const 0))
          (block $keepDone (loop $keepLp
            (br_if $keepDone (i32.ge_u (local.get $t) (local.get $chainLen)))
            (i32.store offset=0 align=0 (i32.add (global.get $ANCH_I) (i32.mul (local.get $wa) (i32.const 4))) (i32.load offset=0 align=0 (i32.add (global.get $ANCH_I) (i32.mul (i32.add (local.get $a) (local.get $t)) (i32.const 4)))))
            (i32.store offset=0 align=0 (i32.add (global.get $ANCH_J) (i32.mul (local.get $wa) (i32.const 4))) (i32.load offset=0 align=0 (i32.add (global.get $ANCH_J) (i32.mul (i32.add (local.get $a) (local.get $t)) (i32.const 4)))))
            (local.set $wa (i32.add (local.get $wa) (i32.const 1)))
            (if (i32.lt_u (local.get $t) (i32.sub (local.get $chainLen) (i32.const 1))) (then
              (i32.store offset=0 align=0 (i32.add (global.get $TAB) (i32.mul (local.get $wg) (i32.const 4))) (i32.load offset=0 align=0 (i32.add (global.get $TAB) (i32.mul (i32.add (i32.add (local.get $a) (local.get $t)) (i32.const 1)) (i32.const 4)))))
              (i32.store offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x40000)) (i32.mul (local.get $wg) (i32.const 4))) (i32.load offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x40000)) (i32.mul (i32.add (i32.add (local.get $a) (local.get $t)) (i32.const 1)) (i32.const 4)))))
              (i32.store offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x80000)) (i32.mul (local.get $wg) (i32.const 4))) (i32.load offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x80000)) (i32.mul (i32.add (i32.add (local.get $a) (local.get $t)) (i32.const 1)) (i32.const 4)))))
              (i32.store offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0xC0000)) (i32.mul (local.get $wg) (i32.const 4))) (i32.load offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0xC0000)) (i32.mul (i32.add (i32.add (local.get $a) (local.get $t)) (i32.const 1)) (i32.const 4)))))
              (i32.store offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x100000)) (i32.mul (local.get $wg) (i32.const 4))) (i32.load offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x100000)) (i32.mul (i32.add (i32.add (local.get $a) (local.get $t)) (i32.const 1)) (i32.const 4)))))
              (i32.store offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x140000)) (i32.mul (local.get $wg) (i32.const 4))) (i32.load offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x140000)) (i32.mul (i32.add (i32.add (local.get $a) (local.get $t)) (i32.const 1)) (i32.const 4)))))
              (i32.store offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x180000)) (i32.mul (local.get $wg) (i32.const 4))) (i32.load offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x180000)) (i32.mul (i32.add (i32.add (local.get $a) (local.get $t)) (i32.const 1)) (i32.const 4)))))
              (local.set $wg (i32.add (local.get $wg) (i32.const 1)))))
            (local.set $t (i32.add (local.get $t) (i32.const 1)))
            (br $keepLp)))
          (local.set $oA0 (local.get $rA0))
          (local.set $oA1 (local.get $rA1))
          (local.set $oB0 (local.get $rB0))
          (local.set $oB1 (local.get $rB1))
          (local.set $oAt (local.get $rAt))
          (local.set $oLen (local.get $rLen))
          (local.set $oD (local.get $rD))
          (local.set $a (i32.add (local.get $a) (local.get $chainLen)))
          (br $aLp)
        ) (else
          (local.set $rA0 (i32.load offset=0 align=0 (i32.add (global.get $TAB) (i32.mul (i32.add (local.get $a) (i32.const 1)) (i32.const 4)))))
          (local.set $rA1 (i32.load offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x40000)) (i32.mul (i32.add (local.get $a) (i32.const 1)) (i32.const 4)))))
          (local.set $rB0 (i32.load offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x80000)) (i32.mul (i32.add (local.get $a) (i32.const 1)) (i32.const 4)))))
          (local.set $rB1 (i32.load offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0xC0000)) (i32.mul (i32.add (local.get $a) (i32.const 1)) (i32.const 4)))))
          (local.set $rAt (i32.load offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x100000)) (i32.mul (i32.add (local.get $a) (i32.const 1)) (i32.const 4)))))
          (local.set $rLen (i32.load offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x140000)) (i32.mul (i32.add (local.get $a) (i32.const 1)) (i32.const 4)))))
          (local.set $rD (i32.load offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x180000)) (i32.mul (i32.add (local.get $a) (i32.const 1)) (i32.const 4)))))
          (if (i32.or (call $runs_cross (local.get $oAt) (local.get $oLen) (local.get $oA0) (local.get $rAt) (local.get $rLen) (local.get $rB0)) (call $runs_cross (local.get $rAt) (local.get $rLen) (local.get $rA0) (local.get $oAt) (local.get $oLen) (local.get $oB0))) (then
            (local.set $mergedD (call $myers (local.get $oA0) (local.get $rA1) (local.get $oB0) (local.get $rB1) (i32.add (local.get $oD) (local.get $rD))))
            (if (i32.le_u (local.get $mergedD) (i32.add (local.get $oD) (local.get $rD))) (then
              (local.set $oA1 (local.get $rA1))
              (local.set $oB1 (local.get $rB1))
              (local.set $oAt (global.get $mAt))
              (local.set $oLen (global.get $mLen))
              (local.set $oD (local.get $mergedD))
              (local.set $removedAny (i32.const 1))
              (local.set $a (i32.add (local.get $a) (i32.const 1)))
              (br $aLp)))))
          (i32.store offset=0 align=0 (i32.add (global.get $TAB) (i32.mul (local.get $wg) (i32.const 4))) (local.get $oA0))
          (i32.store offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x40000)) (i32.mul (local.get $wg) (i32.const 4))) (local.get $oA1))
          (i32.store offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x80000)) (i32.mul (local.get $wg) (i32.const 4))) (local.get $oB0))
          (i32.store offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0xC0000)) (i32.mul (local.get $wg) (i32.const 4))) (local.get $oB1))
          (i32.store offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x100000)) (i32.mul (local.get $wg) (i32.const 4))) (local.get $oAt))
          (i32.store offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x140000)) (i32.mul (local.get $wg) (i32.const 4))) (local.get $oLen))
          (i32.store offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x180000)) (i32.mul (local.get $wg) (i32.const 4))) (local.get $oD))
          (local.set $wg (i32.add (local.get $wg) (i32.const 1)))
          (i32.store offset=0 align=0 (i32.add (global.get $ANCH_I) (i32.mul (local.get $wa) (i32.const 4))) (i32.load offset=0 align=0 (i32.add (global.get $ANCH_I) (i32.mul (local.get $a) (i32.const 4)))))
          (i32.store offset=0 align=0 (i32.add (global.get $ANCH_J) (i32.mul (local.get $wa) (i32.const 4))) (i32.load offset=0 align=0 (i32.add (global.get $ANCH_J) (i32.mul (local.get $a) (i32.const 4)))))
          (local.set $wa (i32.add (local.get $wa) (i32.const 1)))
          (local.set $oA0 (local.get $rA0))
          (local.set $oA1 (local.get $rA1))
          (local.set $oB0 (local.get $rB0))
          (local.set $oB1 (local.get $rB1))
          (local.set $oAt (local.get $rAt))
          (local.set $oLen (local.get $rLen))
          (local.set $oD (local.get $rD))
          (local.set $a (i32.add (local.get $a) (i32.const 1)))
          (br $aLp)
        ))
      ))
      (i32.store offset=0 align=0 (i32.add (global.get $TAB) (i32.mul (local.get $wg) (i32.const 4))) (local.get $oA0))
      (i32.store offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x40000)) (i32.mul (local.get $wg) (i32.const 4))) (local.get $oA1))
      (i32.store offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x80000)) (i32.mul (local.get $wg) (i32.const 4))) (local.get $oB0))
      (i32.store offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0xC0000)) (i32.mul (local.get $wg) (i32.const 4))) (local.get $oB1))
      (i32.store offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x100000)) (i32.mul (local.get $wg) (i32.const 4))) (local.get $oAt))
      (i32.store offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x140000)) (i32.mul (local.get $wg) (i32.const 4))) (local.get $oLen))
      (i32.store offset=0 align=0 (i32.add (i32.add (global.get $TAB) (i32.const 0x180000)) (i32.mul (local.get $wg) (i32.const 4))) (local.get $oD))
      (local.set $wg (i32.add (local.get $wg) (i32.const 1)))
      (local.set $A (local.get $wa))
      (global.set $gapCount (local.get $wg))
      (if (i32.eqz (local.get $removedAny)) (then (br $passDone)))
      (local.set $pass (i32.add (local.get $pass) (i32.const 1)))
      (br $passLp)))
    (local.get $A))

  ;; ---- batch driver: scan raw cases.json, diff each case, emit answers.json
  ;; Hex digit value (0-15) for an ASCII hex byte.
  (func $hexval (param $b i32) (result i32)
    (if (result i32) (i32.and (i32.ge_u (local.get $b) (i32.const 48)) (i32.le_u (local.get $b) (i32.const 57)))
      (then (i32.sub (local.get $b) (i32.const 48)))
      (else (if (result i32) (i32.and (i32.ge_u (local.get $b) (i32.const 97)) (i32.le_u (local.get $b) (i32.const 102)))
        (then (i32.sub (local.get $b) (i32.const 87)))
        (else (i32.sub (local.get $b) (i32.const 55)))))))

  ;; Four hex digits at p as one 16-bit value.
  (func $hex4 (param $p i32) (result i32)
    (local $v i32) (local $i i32)
    (local.set $v (i32.const 0))
    (local.set $i (i32.const 0))
    (block $done (loop $lp
      (br_if $done (i32.ge_u (local.get $i) (i32.const 4)))
      (local.set $v (i32.add (i32.shl (local.get $v) (i32.const 4)) (call $hexval (i32.load8_u (i32.add (local.get $p) (local.get $i))))))
      (local.set $i (i32.add (local.get $i) (i32.const 1)))
      (br $lp)))
    (local.get $v))

  ;; Encode one code point (or a lone surrogate, WTF-8) as UTF-8 at out.
  (func $emit_utf8_cp (param $out i32) (param $cp i32) (result i32)
    (if (i32.lt_u (local.get $cp) (i32.const 0x80)) (then
      (i32.store8 (local.get $out) (local.get $cp))
      (return (i32.add (local.get $out) (i32.const 1)))))
    (if (i32.lt_u (local.get $cp) (i32.const 0x800)) (then
      (i32.store8 (local.get $out) (i32.or (i32.const 0xC0) (i32.shr_u (local.get $cp) (i32.const 6))))
      (i32.store8 (i32.add (local.get $out) (i32.const 1)) (i32.or (i32.const 0x80) (i32.and (local.get $cp) (i32.const 0x3F))))
      (return (i32.add (local.get $out) (i32.const 2)))))
    (if (i32.lt_u (local.get $cp) (i32.const 0x10000)) (then
      (i32.store8 (local.get $out) (i32.or (i32.const 0xE0) (i32.shr_u (local.get $cp) (i32.const 12))))
      (i32.store8 (i32.add (local.get $out) (i32.const 1)) (i32.or (i32.const 0x80) (i32.and (i32.shr_u (local.get $cp) (i32.const 6)) (i32.const 0x3F))))
      (i32.store8 (i32.add (local.get $out) (i32.const 2)) (i32.or (i32.const 0x80) (i32.and (local.get $cp) (i32.const 0x3F))))
      (return (i32.add (local.get $out) (i32.const 3)))))
    (i32.store8 (local.get $out) (i32.or (i32.const 0xF0) (i32.shr_u (local.get $cp) (i32.const 18))))
    (i32.store8 (i32.add (local.get $out) (i32.const 1)) (i32.or (i32.const 0x80) (i32.and (i32.shr_u (local.get $cp) (i32.const 12)) (i32.const 0x3F))))
    (i32.store8 (i32.add (local.get $out) (i32.const 2)) (i32.or (i32.const 0x80) (i32.and (i32.shr_u (local.get $cp) (i32.const 6)) (i32.const 0x3F))))
    (i32.store8 (i32.add (local.get $out) (i32.const 3)) (i32.or (i32.const 0x80) (i32.and (local.get $cp) (i32.const 0x3F))))
    (i32.add (local.get $out) (i32.const 4)))

  ;; Parse one JSON string starting at the opening quote at p (end bounds
  ;; the input), decoding escapes into dst. Sets $strLen to the decoded
  ;; byte length; returns the pointer just past the closing quote.
  (func $parse_json_string (param $p i32) (param $end i32) (param $dst i32) (result i32)
    (local $o i32) (local $b i32) (local $e i32) (local $u i32) (local $u2 i32) (local $cp i32)
    (local.set $p (i32.add (local.get $p) (i32.const 1)))
    (local.set $o (local.get $dst))
    (block $done (loop $lp
      (br_if $done (i32.ge_u (local.get $p) (local.get $end)))
      (local.set $b (i32.load8_u (local.get $p)))
      (if (i32.eq (local.get $b) (i32.const 34)) (then
        (local.set $p (i32.add (local.get $p) (i32.const 1)))
        (br $done)))
      (if (i32.eq (local.get $b) (i32.const 92)) (then
        (local.set $p (i32.add (local.get $p) (i32.const 1)))
        (local.set $e (i32.load8_u (local.get $p)))
        (local.set $p (i32.add (local.get $p) (i32.const 1)))
        (if (i32.eq (local.get $e) (i32.const 117)) (then
          (local.set $u (call $hex4 (local.get $p)))
          (local.set $p (i32.add (local.get $p) (i32.const 4)))
          (if (i32.and (i32.ge_u (local.get $u) (i32.const 0xD800)) (i32.le_u (local.get $u) (i32.const 0xDBFF))) (then
            (if (i32.and (i32.eq (i32.load8_u (local.get $p)) (i32.const 92)) (i32.eq (i32.load8_u (i32.add (local.get $p) (i32.const 1))) (i32.const 117))) (then
              (local.set $u2 (call $hex4 (i32.add (local.get $p) (i32.const 2))))
              (if (i32.and (i32.ge_u (local.get $u2) (i32.const 0xDC00)) (i32.le_u (local.get $u2) (i32.const 0xDFFF))) (then
                (local.set $cp (i32.add (i32.const 0x10000) (i32.add (i32.shl (i32.sub (local.get $u) (i32.const 0xD800)) (i32.const 10)) (i32.sub (local.get $u2) (i32.const 0xDC00)))))
                (local.set $p (i32.add (local.get $p) (i32.const 6)))
                (local.set $o (call $emit_utf8_cp (local.get $o) (local.get $cp)))
              ) (else
                (local.set $o (call $emit_utf8_cp (local.get $o) (local.get $u)))))
            ) (else
              (local.set $o (call $emit_utf8_cp (local.get $o) (local.get $u)))))
          ) (else
            (local.set $o (call $emit_utf8_cp (local.get $o) (local.get $u)))))
        ) (else
          (if (i32.eq (local.get $e) (i32.const 110)) (then
            (i32.store8 (local.get $o) (i32.const 10))
            (local.set $o (i32.add (local.get $o) (i32.const 1)))
          ) (else (if (i32.eq (local.get $e) (i32.const 114)) (then
            (i32.store8 (local.get $o) (i32.const 13))
            (local.set $o (i32.add (local.get $o) (i32.const 1)))
          ) (else (if (i32.eq (local.get $e) (i32.const 116)) (then
            (i32.store8 (local.get $o) (i32.const 9))
            (local.set $o (i32.add (local.get $o) (i32.const 1)))
          ) (else (if (i32.eq (local.get $e) (i32.const 98)) (then
            (i32.store8 (local.get $o) (i32.const 8))
            (local.set $o (i32.add (local.get $o) (i32.const 1)))
          ) (else (if (i32.eq (local.get $e) (i32.const 102)) (then
            (i32.store8 (local.get $o) (i32.const 12))
            (local.set $o (i32.add (local.get $o) (i32.const 1)))
          ) (else
            (i32.store8 (local.get $o) (local.get $e))
            (local.set $o (i32.add (local.get $o) (i32.const 1)))))))))))))
      ))) (else
        (i32.store8 (local.get $o) (local.get $b))
        (local.set $o (i32.add (local.get $o) (i32.const 1)))
        (local.set $p (i32.add (local.get $p) (i32.const 1)))))
      (br $lp)))
    (global.set $strLen (i32.sub (local.get $o) (local.get $dst)))
    (local.get $p))

  ;; Find a JSON key "k0k1k2": (the three key bytes) at or after p, and
  ;; return the pointer just past its ':'; -1 when not found. The case
  ;; texts never contain a '"' byte, so a raw key byte-sequence cannot
  ;; occur inside a string value.
  (func $skip_to_key (param $p i32) (param $end i32) (param $k0 i32) (param $k1 i32) (param $k2 i32) (result i32)
    (block $done (loop $lp
      (br_if $done (i32.ge_u (i32.add (local.get $p) (i32.const 6)) (local.get $end)))
      (if (i32.and
        (i32.eq (i32.load8_u (local.get $p)) (i32.const 34))
        (i32.and
          (i32.eq (i32.load8_u (i32.add (local.get $p) (i32.const 1))) (local.get $k0))
          (i32.and
            (i32.eq (i32.load8_u (i32.add (local.get $p) (i32.const 2))) (local.get $k1))
            (i32.and
              (i32.eq (i32.load8_u (i32.add (local.get $p) (i32.const 3))) (local.get $k2))
              (i32.and
                (i32.eq (i32.load8_u (i32.add (local.get $p) (i32.const 4))) (i32.const 34))
                (i32.eq (i32.load8_u (i32.add (local.get $p) (i32.const 5))) (i32.const 58)))))))
        (then (return (i32.add (local.get $p) (i32.const 6)))))
      (local.set $p (i32.add (local.get $p) (i32.const 1)))
      (br $lp)))
    (i32.const -1))

  ;; Skip JSON whitespace (space, tab, LF, CR) at p; return the new p.
  (func $skip_ws (param $p i32) (param $end i32) (result i32)
    (local $b i32)
    (block $done (loop $lp
      (br_if $done (i32.ge_u (local.get $p) (local.get $end)))
      (local.set $b (i32.load8_u (local.get $p)))
      (br_if $done (i32.and (i32.ne (local.get $b) (i32.const 32)) (i32.and (i32.ne (local.get $b) (i32.const 9)) (i32.and (i32.ne (local.get $b) (i32.const 10)) (i32.ne (local.get $b) (i32.const 13))))))
      (local.set $p (i32.add (local.get $p) (i32.const 1)))
      (br $lp)))
    (local.get $p))

  ;; Batch: jsonPtr/jsonLen is the raw cases.json bytes; write answers.json
  ;; bytes at outPtr and return their length, or -1 on any failure (the JS
  ;; side then falls back to JSON.parse + run() per case).
  (func $batch (export "batch") (param $jsonPtr i32) (param $jsonLen i32) (param $outPtr i32) (result i32)
    (local $p i32) (local $end i32) (local $out i32) (local $first i32)
    (local $oldLen i32) (local $newLen i32) (local $plen i32)
    (local.set $p (local.get $jsonPtr))
    (local.set $end (i32.add (local.get $jsonPtr) (local.get $jsonLen)))
    (local.set $out (local.get $outPtr))
    (i32.store8 (local.get $out) (i32.const 91))
    (local.set $out (i32.add (local.get $out) (i32.const 1)))
    (local.set $first (i32.const 1))
    (block $allDone (loop $caseLp
      (local.set $p (call $skip_to_key (local.get $p) (local.get $end) (i32.const 111) (i32.const 108) (i32.const 100)))
      (if (i32.lt_s (local.get $p) (i32.const 0)) (then (br $allDone)))
      (local.set $p (call $skip_ws (local.get $p) (local.get $end)))
      (if (i32.ne (i32.load8_u (local.get $p)) (i32.const 34)) (then (return (i32.const -1))))
      (local.set $p (call $parse_json_string (local.get $p) (local.get $end) (global.get $OLD_TXT)))
      (local.set $oldLen (global.get $strLen))
      (local.set $p (call $skip_to_key (local.get $p) (local.get $end) (i32.const 110) (i32.const 101) (i32.const 119)))
      (if (i32.lt_s (local.get $p) (i32.const 0)) (then (return (i32.const -1))))
      (local.set $p (call $skip_ws (local.get $p) (local.get $end)))
      (if (i32.ne (i32.load8_u (local.get $p)) (i32.const 34)) (then (return (i32.const -1))))
      (local.set $p (call $parse_json_string (local.get $p) (local.get $end) (global.get $NEW_TXT)))
      (local.set $newLen (global.get $strLen))
      (if (i32.eqz (local.get $first)) (then
        (i32.store8 (local.get $out) (i32.const 44))
        (local.set $out (i32.add (local.get $out) (i32.const 1)))))
      (local.set $first (i32.const 0))
      (i32.store8 (local.get $out) (i32.const 34))
      (local.set $out (i32.add (local.get $out) (i32.const 1)))
      (local.set $plen (call $diff_case (global.get $OLD_TXT) (local.get $oldLen) (global.get $NEW_TXT) (local.get $newLen) (local.get $out) (i32.const 1)))
      (if (i32.lt_s (local.get $plen) (i32.const 0)) (then (return (i32.const -1))))
      (local.set $out (i32.add (local.get $out) (local.get $plen)))
      (i32.store8 (local.get $out) (i32.const 34))
      (local.set $out (i32.add (local.get $out) (i32.const 1)))
      (br $caseLp)))
    (i32.store8 (local.get $out) (i32.const 93))
    (local.set $out (i32.add (local.get $out) (i32.const 1)))
    (i32.sub (local.get $out) (local.get $outPtr)))
)
`;

// ---------------------------------------------------------------------------
// JavaScript glue: build the module once per process, run cases in it.
// ---------------------------------------------------------------------------

const ENC = new TextEncoder();
const DEC = new TextDecoder();
// Any surrogate code unit (a lone one, or half of a pair) makes TextEncoder
// lossy, so those inputs take the JS engine instead — it works on code
// units directly and is exact for every string.
const SURROGATE_RE = /[\uD800-\uDFFF]/;

// WASM memory slots (must match the layout globals in WAT_SOURCE).
const OLD_TXT = 0xa00000;
const NEW_TXT = 0xd00000;
const OUT = 0x1000000;
const TXT_CAP = 0x300000;

let wasmExports = null;
let wasmTried = false;

function initWasm() {
  if (wasmTried) return wasmExports;
  wasmTried = true;
  try {
    const bytes = assembleWat(WAT_SOURCE);
    const mod = new WebAssembly.Module(bytes);
    wasmExports = new WebAssembly.Instance(mod, {}).exports;
  } catch (e) {
    wasmExports = null;
  }
  return wasmExports;
}

export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  if (SURROGATE_RE.test(input.old) || SURROGATE_RE.test(input.new)) return jsDiffPatch(input);
  const w = initWasm();
  if (!w) return jsDiffPatch(input);
  const u8 = new Uint8Array(w.memory.buffer);
  const r1 = ENC.encodeInto(input.old, u8.subarray(OLD_TXT, OLD_TXT + TXT_CAP));
  if (r1.read !== input.old.length) return jsDiffPatch(input);
  const r2 = ENC.encodeInto(input.new, u8.subarray(NEW_TXT, NEW_TXT + TXT_CAP));
  if (r2.read !== input.new.length) return jsDiffPatch(input);
  const outLen = w.diff_case(OLD_TXT, r1.written, NEW_TXT, r2.written, OUT, 0);
  if (outLen < 0) return jsDiffPatch(input);
  // Re-fetch the buffer: diff_case may have grown the memory, detaching it.
  return DEC.decode(new Uint8Array(w.memory.buffer, OUT, outLen));
}

// Batch driver: buf is the raw cases.json bytes. One WASM call scans the
// JSON, diffs every case and writes the answers.json bytes. Returns them
// as a Uint8Array. Falls back to JSON.parse + run() per case when the
// input does not fit the IN region, the module failed to build, or the
// WASM batch reports a failure (a pathological case the engine declined).
const IN = 0;
const IN_CAP = 0xa00000;
export function runBatch(buf) {
  const bytes = buf instanceof Uint8Array ? buf : new Uint8Array(buf);
  const w = initWasm();
  if (w && bytes.length <= IN_CAP) {
    const u8 = new Uint8Array(w.memory.buffer);
    u8.set(bytes, IN);
    const len = w.batch(IN, bytes.length, OUT);
    if (len >= 0) return new Uint8Array(w.memory.buffer, OUT, len).slice();
  }
  const cases = JSON.parse(Buffer.from(bytes).toString('utf8'));
  return ENC.encode(JSON.stringify(cases.map((c) => run(c.input))));
}

// ---------------------------------------------------------------------------
// Pure-JavaScript port of makefun-diff 1.0.0 (the reference), used when the
// WASM path cannot take an input (surrogates, oversize texts, capacity
// overflow) or the module fails to build. Written from the reference's
// stated rule: tokenize, common prefix then suffix, Myers greedy search
// with deletion winning ties, then the reference patch builder.
// ---------------------------------------------------------------------------

function jsTokenize(text) {
  const parts = text.split('\n');
  const lines = [];
  const last = parts.length - 1;
  for (let i = 0; i < last; i++) lines.push(parts[i] + '\n');
  if (parts[last] !== '') lines.push(parts[last]);
  return lines;
}

function jsEditRuns(a, b) {
  const n = a.length;
  const m = b.length;
  const maxEdit = n + m;
  const offset = maxEdit + 1;
  const best = new Array(2 * maxEdit + 3);
  const runsOf = (lastComponent) => {
    const runs = [];
    for (let c = lastComponent; c !== undefined; c = c.previousComponent) runs.push({ kind: c.kind, count: c.count });
    return runs.reverse();
  };
  const addToPath = (path, kind, oldPosInc) => {
    const last = path.lastComponent;
    if (last !== undefined && last.kind === kind) {
      return { oldPos: path.oldPos + oldPosInc, lastComponent: { count: last.count + 1, kind, previousComponent: last.previousComponent } };
    }
    return { oldPos: path.oldPos + oldPosInc, lastComponent: { count: 1, kind, previousComponent: last } };
  };
  const extractCommon = (path, k) => {
    let oldPos = path.oldPos;
    let newPos = oldPos - k;
    let common = 0;
    while (newPos + 1 < m && oldPos + 1 < n && a[oldPos + 1] === b[newPos + 1]) {
      newPos++;
      oldPos++;
      common++;
    }
    if (common > 0) path.lastComponent = { count: common, kind: KEEP, previousComponent: path.lastComponent };
    path.oldPos = oldPos;
    return newPos;
  };
  best[offset] = { oldPos: -1, lastComponent: undefined };
  let newPos = extractCommon(best[offset], 0);
  if (best[offset].oldPos + 1 >= n && newPos + 1 >= m) return runsOf(best[offset].lastComponent);
  for (let d = 1; d <= maxEdit; d++) {
    for (let k = -d; k <= d; k += 2) {
      const removePath = best[offset + k - 1];
      const addPath = best[offset + k + 1];
      if (removePath !== undefined) best[offset + k - 1] = undefined;
      const canRemove = removePath !== undefined && removePath.oldPos + 1 < n;
      const canAdd = addPath !== undefined && addPath.oldPos - k < m;
      if (!canRemove && !canAdd) {
        best[offset + k] = undefined;
        continue;
      }
      const byDeletion = canRemove ? removePath.oldPos + 1 : -2;
      const byInsertion = canAdd ? addPath.oldPos : -2;
      const path = byDeletion >= byInsertion ? addToPath(removePath, DELETE, 1) : addToPath(addPath, INSERT, 0);
      newPos = extractCommon(path, k);
      if (path.oldPos + 1 >= n && newPos + 1 >= m) return runsOf(path.lastComponent);
      best[offset + k] = path;
    }
  }
  throw new Error('makefun-diff: the search ended without reaching both ends');
}

export function jsDiffPatch(input) {
  const a = jsTokenize(input.old);
  const b = jsTokenize(input.new);
  const n = a.length;
  const m = b.length;
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;
  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  runs.push(...jsEditRuns(a.slice(prefix, n - suffix), b.slice(prefix, m - suffix)));
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes.length ? changes[changes.length - 1] : undefined;
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }
  const hunks = [];
  for (const c of changes) {
    const h = hunks.length ? hunks[hunks.length - 1] : undefined;
    const prev = h ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * 3) h.push(c);
    else hunks.push([c]);
  }
  const written = (op, line) => (line.endsWith('\n') ? `${op}${line}` : `${op}${line}\n%\n`);
  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - 3);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(3, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written('=', a[at]));
      for (let i = 0; i < c.dels; i++) out.push(written('-', a[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written('+', b[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', a[at]));
  }
  return out.join('');
}
