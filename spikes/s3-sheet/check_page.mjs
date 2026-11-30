#!/usr/bin/env node
// s3-sheet/check_page.mjs [--self-test]: the page's undo logic equals run.py's on 500 sessions.
// Extracts <script id="logic"> from page/index.html, runs it in a vm context, and compares X, N, L, conflicts and lost
// with `python3 -I run.py --export 500`. --self-test plants a sign error into the page's inverse 'add' and requires red.
// Exit 0 pass, 1 a finding, 2 could not measure.
import { readFileSync } from 'node:fs';
import { execFileSync } from 'node:child_process';
import { dirname, join } from 'node:path';
import { fileURLToPath } from 'node:url';
import vm from 'node:vm';
const HERE = dirname(fileURLToPath(import.meta.url));
const html = readFileSync(join(HERE, 'page', 'index.html'), 'utf8');
const m = /<script id="logic">([\s\S]*?)<\/script>/.exec(html);
if (!m) { console.log('CANNOT-MEASURE no logic script'); process.exit(2); }
const sessions = JSON.parse(execFileSync('python3', ['-I', join(HERE, 'run.py'), '--export', '500'], { encoding: 'utf8', maxBuffer: 1 << 26 }));
function mismatches(src) {
  const ctx = {}; vm.createContext(ctx); vm.runInContext(src + '\nthis.policies = policies;', ctx);
  let bad = 0;
  for (const s of sessions) {
    const js = ctx.policies(s.edits, s.e), py = s.py;
    for (const k of ['X', 'N', 'L', 'conflicts', 'lost']) if (JSON.stringify(js[k]) !== JSON.stringify(py[k])) { bad++; break; }
  }
  return bad;
}
const clean = mismatches(m[1]);
console.log(`page vs run.py: ${clean} of ${sessions.length} sessions differ`);
let rc = clean ? 1 : 0;
if (process.argv.includes('--self-test') && rc === 0) {
  const planted = m[1].replace("if (ed[1] === 'add') N[ed[2]] -= ed[3];", "if (ed[1] === 'add') N[ed[2]] += ed[3];");
  if (planted === m[1]) { console.log('PLANT-MISS add-sign'); rc = 1; }
  else { const b = mismatches(planted); console.log(`plant add-sign: ${b ? 'RED' : 'GREEN (missed)'} (${b} differ)`); if (!b) rc = 1; }
}
console.log(rc ? 'check_page: FAIL' : 'check_page: PASS'); process.exit(rc);
