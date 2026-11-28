# Diff two texts faster — runtime-generated WASM diff engine (V4)

[![make.fun](https://make.fun/badge/diff-speed-01-run-20261126.svg)](https://make.fun/bounty/diff-speed-01-run-20261126)
[![rank](https://make.fun/badge/diff-speed-01-run-20261126/halcyon1803/diff-speed-01-run-20261126-v4/rank.svg)](https://make.fun/bounty/diff-speed-01-run-20261126)
[![reward](https://make.fun/badge/diff-speed-01-run-20261126/halcyon1803/diff-speed-01-run-20261126-v4/reward.svg)](https://make.fun/bounty/diff-speed-01-run-20261126)

A faster drop-in for makefun-diff 1.0.0: `solve.js` returns exactly the patch
`diffPatch({ old, new })` returns, for every input — same line model, same
Myers tie-break (deletion wins), same hunk rules — but much faster, cold as
well as warm. The diff engine runs in WebAssembly that is **generated at
runtime from text in this repo**: a small WAT assembler written in `solve.js`
compiles the engine (also written as WAT text in `solve.js`) into a module
in memory. No shipped `.wasm` file, no base64 blob, no native code.

## Why V4, and why V3 was slow on the board

V3 ("Cold-Engineered Anchor-Split Myers") is 3.54x faster than the house
baseline warm, but only ~454 ms cold in a fresh one-CPU process — and the
grader times every round in a fresh process, so it only ever sees the cold
numbers. V3's cold cost is overhead, not Myers steps: JSON.parse of the
8.5 MB cases file (~31 ms), JSON.stringify of the answers (~9 ms),
TextEncoder per case (~11 ms), and per-gap JS function calls and closures.

## What V4 changes

- **Zero-JSON driver (`main.ts`):** reads `/input/cases.json` as raw bytes,
  copies them into WASM memory, and calls a single `batch` export. The WASM
  engine scans the raw JSON, splits cases, diffs, and writes the
  `answers.json` bytes itself. No `JSON.parse`, no `JSON.stringify`, no
  per-case `TextEncoder` on the hot path.
- **The whole diff in WASM:** line interning (SIMD 16-byte line hash),
  prefix/suffix strip, anchor lines + patience LIS, gap Myers with the exact
  V3 tie-break, D-validation, stitching, and patch/JSON emission all run in
  the generated module. JS only reads the file, copies it in, calls once,
  and writes the result out.
- **Same semantics as V3, exactly:** same line model (split after every
  `\n`; `\r` part of the line; last line without `\n` is a line; lines equal
  only if identical code units), same anchor filters, same validation rules,
  same patch format (header, hunks, 3 kept lines of context, `%` after a
  line with no trailing newline). Output is byte-identical to the reference
  on every input tested.
- **Safety fallbacks:** any WASM capacity overflow, module-build failure, or
  surrogate-containing input falls back to a pure-JS port of the same
  algorithm (`jsDiffPatch`), so correctness never depends on the WASM path
  succeeding.

## Verification (local, kit practice set)

- Practice: 4/4 byte-identical to the kit's expected output, via the real
  `main.ts` driver (MAKEFUN_INPUT_DIR / MAKEFUN_OUTPUT_DIR) and via `run()`.
- Fuzz: 0 mismatches against `diffPatch` (148 cases: 24 edge cases incl.
  empty text, identical text, no trailing newline, `\r`, unicode/emoji,
  lone surrogates, moved blocks, heavily duplicated lines; 120 random small
  cases; 4 full-size kit-generator cases).
- Generator distribution: 8/8 kit-generator seeds byte-identical to the JS
  reference, plus 7/7 small-generator cases.
- Cold (fresh process per rep, taskset 1 core, Node 22.23.4, median of 5,
  run() loop over the 4 practice cases): V3 454.6 ms, V4 ~200 ms
  (reps 199 / 200 / 200) — about 2.3x faster than V3 cold. Full-process
  `main.ts` cold: V3 755 ms, V4 394 ms median.
- The remaining cold cost is the WAT assembler (~60 ms) plus the first-call
  WASM tier-up; the warm per-case diff itself is 9–17 ms.

## Files

- `solve.js` — the entry: a WAT assembler + the WAT diff engine, `export
  function run(input)` returning the patch string, and `export function
  runBatch(buf)` for the whole cases file.
- `main.ts` — the driver: reads `/input/cases.json` as raw bytes, answers
  with `runBatch`, writes `/output/answers.json`.
- `package.json` — `{"type":"module"}`.
