# Lean 4 formalization (in progress)

Lean `v4.36.0` with Mathlib `v4.36.0`. Build:

```sh
cd lean
lake exe cache get      # Mathlib's prebuilt files
lake build              # expect: Build completed successfully
lake env lean Axioms.lean   # every theorem: [propext, Classical.choice, Quot.sound] only
grep -rn "sorry\|admit\|axiom " DeletionEquivalence   # expect no output
```

## What is proved (sorry-free, standard axioms only)

| Paper result | Lean name | File | Scope of the Lean statement |
|---|---|---|---|
| Regression exactness (Section 3, "for a word u…") | `reach_eq_regress`, `reach_iff_mem_regress` | `Core.lean` | any deterministic steps on any state type, duplicate-free label list |
| Lemma 6, One-swap lemma (no budget) | `one_swap` | `Core.lean` | any deterministic steps on any state type, whole-state observer |
| Theorem 8, Bubble lift (correctness) | `bubble_step`, `bubble_iff` | `Bubble.lean` | any deterministic steps on any state type; BUBBLE as a recursive predicate. The query count is not formalized |
| Lemma 16, Lemma K | `lemmaK` | `Closure.lean` | any two-valued domain, any map on two cells |
| Theorem 13(a), Closure (with W) | `closure_a` | `Closure.lean` | any cell type, any domain, any footprint size |

## Not yet formalized

Theorem 13(b),(c), Theorem 14's counts and running time, Proposition 17, the affine theorem, every hardness result,
and the follow-up notes' Theorems 7, U and 8 (`notes/CAUSE-NOTE.md`, `notes/CONGRUENCE.md`). Complexity classes are not
formalized; for a hardness result the Lean target is the correctness of the reduction (instance answer = SAT).
