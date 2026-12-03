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
| `notes/` | research notes written after the paper, each with a checking script: `W-NOTE.md` (criterion W and Lemma K, self-contained), `CONGRUENCE.md` (deletion-equivalence as a congruence, its exact place relative to Mazurkiewicz and dynamic traces, and Theorem U: the two-run product keeps W exactly for unary maps), `CAUSE-NOTE.md` (actual cause by deletion: polynomial for unary and affine steps, NP-complete otherwise, the comparison with Halpern-Pearl, the same dichotomy for original Halpern-Pearl causes (Theorem 7), the dichotomy over any finite domain (Theorem 8), and bounded contingencies, P for unary and affine steps and W[1]-hard in the budget otherwise (Theorem 9)), `STEP-3.3-PRECHECK.md` (W does not survive the two-run product) |
| `lean/` | a Lean 4 + Mathlib formalization, sorry-free and using only Lean's three standard axioms: the one-swap lemma, the bubble lift, Lemma K, the closure theorem (a), (b), (c) and both iffs, the polynomial algorithm's correctness and counts (Theorem 14, items 1 to 3), the affine theorem's exactness and dimension bound, Theorem U, the budgeted one-swap lemma, Proposition 17, Proposition 22, BUBBLE's `n(n-1)/2` query count, Lemma 37, the Canon Lemma, the helper and AND-witness lemmas, the correctness of the hardness reductions of Theorems 29, 35 and 39, Corollaries 31 to 33 and Proposition 36, and of Theorems 7 and 8 of `CAUSE-NOTE.md`, and the span pipeline behind their tractable sides; and, in an explicit cost model (`lean/DeletionEquivalence/Cost.lean`, assumptions listed there), the running times of Theorems 14 and 23 and of the notes' tractable sides, deletion-equivalence for W libraries in polynomial time through BUBBLE, coNP membership, the XP bound, and the instance sizes of the reductions of Theorems 29, 35 and 39, Corollaries 31 and 32 and Proposition 36 (so coNP-hardness and, for budgets, W[1]-hardness of the complement, in that model). `lean/README.md` lists every statement, its scope, what is not formalized, and the planted defects |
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
| `python3 -I notes/hp_hardness_check.py --self-test`, `python3 -I notes/hp_tractable_check.py --self-test` | `CAUSE-NOTE.md` Theorem 7: the original-HP reduction and the tractable side |
| `python3 -I notes/dichotomy_d3_check.py --self-test` | `CAUSE-NOTE.md` Theorem 8 and the conditional-passing lemma, at domains 3 and 4 |
| `python3 -I notes/ac_budget_check.py --self-test`, `python3 -I notes/ac_budget_token_check.py --self-test` | `CAUSE-NOTE.md` Theorem 9: the budgeted pipeline against brute force, and the reductions of 9(c) and 9(c′) (the token check takes about 5 min) |
| `python3 -I notes/u_witness_check.py --self-test` | `CONGRUENCE.md` Theorem U, the (⇒) witness |
| `python3 -I notes/hp_bridge.py --self-test` | the earlier sampled bridge check (see the correction in `CAUSE-NOTE.md` section 4) |
| `python3 -I notes/product_w.py --self-test`, `python3 -I notes/product_unary_check.py --self-test` | `STEP-3.3-PRECHECK.md`: W fails for the two-run product, and unary maps are closed under it |

### The Lean proofs

```sh
cd lean
lake exe cache get          # Mathlib's prebuilt files
lake build                  # expect: Build completed successfully
lake env lean Axioms.lean   # every theorem: [propext, Classical.choice, Quot.sound] or none
grep -rn "sorry\|admit\|axiom " DeletionEquivalence   # expect no output
```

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

## Re-run for the Lean merge (2026-12-02)

- **Lean:** `lake build` printed "Build completed successfully (18270 jobs)"; `lake env lean Axioms.lean` showed 16
  theorems depending only on `propext`, `Classical.choice` and `Quot.sound` and one (`nonaffine_form`) on no axioms;
  the grep for `sorry`, `admit` and `axiom` printed nothing. Each of the 12 planted defects in `lean/README.md` failed
  to build.
- **The notes:** every script's `--self-test` exited 0, the four new ones included.

## Re-run for the second Lean layer (2026-12-02)

- **Lean:** `lake build` printed "Build completed successfully (18280 jobs)"; `lake env lean Axioms.lean` showed 46
  theorems depending only on `propext`, `Classical.choice` and `Quot.sound` and one (`nonaffine_form`) on no axioms;
  the grep for `sorry`, `admit` and `axiom` printed nothing. Each of the 30 planted defects in `lean/README.md` failed
  to build: the first 12 for the first merge, the 6 span-pipeline ones on commit `bdca9c8`, and the other 12 on this
  tree. Each run restored the file from a copy and checked its hash afterwards.

## Re-run for the remaining paper results (2026-12-02)

- **Lean:** `lake build` printed "Build completed successfully (18298 jobs)"; `lake env lean Axioms.lean` showed 80
  theorems depending only on `propext`, `Classical.choice` and `Quot.sound`, one (`canon_needs_diagonal`) on `propext`
  alone and one (`nonaffine_form`) on no axioms; the grep for `sorry`, `admit` and `axiom` printed nothing. The 17 new
  planted defects in `lean/README.md` (Corollaries 31 to 33, Propositions 17 and 36, Lemma 37, the Canon Lemma, the
  helper lemmas) each failed to build on this tree, and the whole project rebuilt cleanly afterwards. Each run restored
  the file from a copy and checked its hash afterwards.

## Re-run for the cost model, running times and complexity classes (2026-12-02)

- **Lean:** `lake build` printed "Build completed successfully (18318 jobs)"; `lake env lean Axioms.lean` showed 131
  theorems: 127 depending on exactly `propext`, `Classical.choice` and `Quot.sound`, two (`AndWitness.length_pre`,
  `Budget.MIS.length_hist`) on `propext` and `Quot.sound`, one (`canon_needs_diagonal`) on `propext` alone and one
  (`nonaffine_form`) on no axioms; the grep for `sorry`, `admit` and `axiom` printed nothing. The 21 new planted defects in `lean/README.md` (the cost model, Theorem 14's running time, BUBBLE, coNP, XP, the reduction sizes, the span algorithms) each failed to build on this tree, and the whole project rebuilt cleanly afterwards. Each run restored the file from a copy and checked its hash afterwards.

## Re-run for the hardness reductions (2026-12-02)

- **Lean:** `lake build` printed "Build completed successfully (18286 jobs)"; `lake env lean Axioms.lean` showed 54
  theorems depending only on `propext`, `Classical.choice` and `Quot.sound` and one (`nonaffine_form`) on no axioms;
  the grep for `sorry`, `admit` and `axiom` printed nothing. The 11 new planted defects in `lean/README.md` (Theorems
  29, 35 and 39) each failed to build on this tree, and the three files rebuilt cleanly afterwards. Each run restored
  the file from a copy and checked its hash afterwards.

## Re-run on a fresh machine (2026-12-03)

On `600ab91`, with Lean v4.36.0 from elan and Mathlib's cache: `lake build` completed all 18,318 jobs, and
`lake env lean Axioms.lean` printed 131 lines, none naming an axiom other than `propext`, `Classical.choice` and
`Quot.sound`. A search of `lean/` for `sorry`, `admit`, `axiom` declarations and `native_decide` found nothing. Two of
the 79 planted defects were re-made and both failed the build: `closure_c` with `N ≥ w+k-2`, and `rep_regress` without
the skip branch. A control that only adds a comment built green, and each file's hash matched after its restore.

## Re-run for the update from the research tree (2026-12-03)

- **Notes:** `notes/ac_budget_check.py` and `notes/ac_budget_token_check.py` (Theorem 9 of `CAUSE-NOTE.md`) each
  exited 0, and each `--self-test` exited 0 with every plant red where expected (B1 and B2 for free-skip, B4 for
  one-copy, temp-inactive and non-self, B5 for single-merge and z-live). The unplanted runs: B4 99 no and 251 yes
  instances, B5 119 no and 281 yes, no mismatch.
- **Lean (after merging main at `600ab91`):** `lake build` printed "Build completed successfully (18322 jobs)";
  `lake env lean Axioms.lean` showed 131 theorems depending only on `propext`, `Classical.choice` and `Quot.sound`,
  one (`canon_needs_diagonal`) on `propext` only and one (`nonaffine_form`) on no axioms; the grep for `sorry`,
  `admit`, `axiom` and `native_decide` printed nothing. The 2 new planted defects in `lean/README.md` (Proposition 22,
  the query count) each failed on their file, which was restored from a copy and its hash checked afterwards.

## Scope

The checks catch errors on the instances they enumerate or sample. The Verus files prove statements about the models
written in them, and the Lean files prove the statements written in them; `lean/README.md` says how each relates to
the paper or note. `paper/CLAIMS.md` gives each claim's exact status (machine-checked, paper proof, or empirical). The
spike results are random, generated workloads at small sizes.

Some review files cite working material that is not in this repository: the reviewers' own scripts, and spike
directories named in `CLAIMS.md` and `REVISION.md`. The artifact's `logs/` keep our re-runs of the reviewers'
scripts.

Author: Nathan K (@59thProfile).

## License

Code (`lean/`, `artifact/verus/`, `artifact/checks/`, the notes' scripts and the spikes' sources) is under the MIT
License; the paper, the notes and the other text and data are under CC BY 4.0. `LICENSE` says which file is which, and
`LICENSES/` holds both full texts. Neither grants a patent right.
