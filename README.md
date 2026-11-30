# Deletion-Equivalence of Histories

This repository holds the paper **"When Is Counterfactual Deletion Tractable? A Local Closure Criterion for
Deletion-Equivalence of Histories"**, the machine-checked proofs and brute-force checks behind it, follow-up research
notes, and four preregistered experiments that test whether the results are useful in practice.

**The question.** Take a history of deterministic steps. Two orders of the same steps are *deletion-equivalent* if,
for every set of steps you delete from both, the two runs still end the same way. When can that be decided
efficiently, and what does it buy you?

## What is here

| Directory | Contents |
|---|---|
| `paper/` | `paper.tex` with `refs.bib`, rendered `paper.pdf` and `paper.html`, and the review record: `CLAIMS.md` (every claim with its evidence and status), `REVISION.md`, `DISCREPANCIES.md`, `paper-review-findings.md` |
| `artifact/` | the paper's artifact: 7 Verus proof files, 30 planted variants, the brute-force and counting scripts with the outputs the paper reports, and the logs of our re-runs. `SHA256SUMS` covers it |
| `notes/` | research notes written after the paper, each with a checking script: `W-NOTE.md` (criterion W and Lemma K, self-contained), `CONGRUENCE.md` (deletion-equivalence as a congruence, and its exact place relative to Mazurkiewicz and dynamic traces), `CAUSE-NOTE.md` (actual cause by deletion: polynomial for unary and affine steps, NP-complete otherwise, and the comparison with Halpern-Pearl), `STEP-3.3-PRECHECK.md` (W does not survive the two-run product) |
| `spikes/` | four preregistered experiments (merge checking, transaction backout, spreadsheet undo, blame) with results. Start at `spikes/RESULTS.md` |

## How to check each part

Requirements: Python 3 (standard library; `numpy` only for `artifact/checks/span_dim.py`), Node for one page check,
and Verus `0.2026.04.12` for the proofs.

### The Verus proofs (paper, Section 9)

```sh
cd artifact
verus --triggers-mode silent verus/lemmak.rs    # expect: 19 verified, 0 errors
verus --triggers-mode silent verus/red3.rs      # 10 verified
verus --triggers-mode silent verus/canon.rs     # 3 verified
verus --triggers-mode silent verus/polyk.rs     # 38 verified
verus --triggers-mode silent verus/closure.rs   # 14 verified
verus --triggers-mode silent verus/bubble.rs    # 18 verified
verus --triggers-mode silent verus/compose.rs   # 61 verified (includes polyk.rs and bubble.rs as modules)
grep -nE 'assume|admit|external_body|#\[verifier' verus/*.rs   # expect no output: no escapes
```

Every file under `verus/plants/` is a copy with one deliberate defect (`plants/make.py` documents them), and each
must report at least one error. Under `plants/x1/`, verify `compose.rs`; the other two files there are its modules.

### The paper's brute-force and counting checks

Run from `artifact/checks/`. Each writes what the paper reports, saved beside it as `*.out`.

| Command | Checks |
|---|---|
| `python3 counts.py` | Table 1, the Schaefer count, the B-width histogram (`counts.out`) |
| `python3 algo.py <seed> <what> <count> [unsat]`, what in `main`, `nonw`, `andwit`, `red3`, `mis` | the algorithm against brute force, and the reductions |
| `python3 affine_macro.py [seed]` | Proposition 36 |
| `python3 span_dim.py 6 8 10 12 14` | span dimensions after Theorem 23 (`span_dim.out`) |
| `python3 snw_axioms.py` | Remark 9, the generalized-trace axioms |
| `python3 counter.py` | the saturating-counter facts of Section 4.4 |

### The notes

Each script exits 0 on pass, 1 on a finding and 2 if it could not measure. `--self-test` runs its planted defects
and requires each to be caught.

| Command | Checks |
|---|---|
| `python3 -I notes/w_note_check.py --self-test` | `W-NOTE.md`: Lemma K, the closure statements, the bubble sets, the relative closure theorem |
| `python3 -I notes/congruence_check.py --self-test` | `CONGRUENCE.md`: right congruence but not left, all-start = Mazurkiewicz, one-start = dynamic traces |
| `python3 -I notes/ac_tractable_check.py --self-test` | `CAUSE-NOTE.md` Theorem 1: cylinder and span algorithms against brute force |
| `python3 -I notes/ac_hardness_check.py --self-test` | `CAUSE-NOTE.md` Theorem 2: the SAT reduction for all 192 non-affine two-cell maps |
| `python3 -I notes/hp_full_check.py --self-test` | `CAUSE-NOTE.md` Lemma 5 and Theorem 6 (Halpern-Pearl), with explicit witnesses |
| `python3 -I notes/hp_bridge.py --self-test` | the earlier sampled bridge check (see the correction in `CAUSE-NOTE.md` section 4) |
| `python3 -I notes/product_w.py --self-test`, `python3 -I notes/product_unary_check.py --self-test` | `STEP-3.3-PRECHECK.md`: W fails for the two-run product, and unary maps are closed under it |

### The spikes

```sh
python3 -I spikes/s1-merge/run.py --self-test && python3 -I spikes/s1-merge/run.py
python3 -I spikes/s2-backout/run.py --self-test && python3 -I spikes/s2-backout/run.py
python3 -I spikes/s3-sheet/run.py --self-test && python3 -I spikes/s3-sheet/run.py && node spikes/s3-sheet/check_page.mjs --self-test
python3 -I spikes/s4-blame/run.py --self-test && python3 -I spikes/s4-blame/run.py   # about 25 minutes
```

Each spike's `PREREG.md` was committed before its code (commit `75feb6e` in this history). The runners refuse a
dirty tree and record the commit they ran on. `spikes/RESULTS.md` gives the four verdicts: two wins, one
preregistered failure and one demonstration.

## Last re-run before publishing (2026-11-30)

- **Verus 0.2026.04.12:** all seven files verified with the counts above, the escape grep printed nothing, and all 30
  plants reported errors.
- **The paper's checks:** `counts.py`, `snw_axioms.py` and `span_dim.py` reproduced their saved outputs exactly;
  `counter.py` and `affine_macro.py` exited 0. `algo.py` was not re-run here; its saved outputs are in
  `artifact/checks/*.out`.
- **The notes:** every script's `--self-test` exited 0.
- **`artifact/SHA256SUMS`:** matches.

## Scope

The checks catch errors on the instances they enumerate or sample. The Verus files prove statements about the models
written in them. `paper/CLAIMS.md` gives each claim's exact status (machine-checked, paper proof, or empirical). The
spike results are random, generated workloads at small sizes.

Some review files cite working material that is not in this repository: the reviewers' own scripts, and spike
directories named in `CLAIMS.md` and `REVISION.md`. The artifact's `logs/` keep our re-runs of the reviewers'
scripts.

Author: Nathan K (@59thProfile).
