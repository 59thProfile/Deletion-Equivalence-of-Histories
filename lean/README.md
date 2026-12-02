# Lean 4 formalization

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
| Theorem 13(b), Closure converse | `closure_b` | `ClosureB.lean` | any cell type, any domain, any footprint size |
| Theorem 13, the iff `W(f) ⇔ ∀w, ψ(D_w) ⊆ D_w` | `closure_iff` | `ClosureB.lean` | same |
| Closure along a whole word of W steps (invariant of Theorem 14) | `closure_word` | `ClosureB.lean` | same |
| `CAUSE-NOTE.md` §1, lockstep reduction of actual cause to the pair system | `actualCause_iff_pair` | `Cause.lean` | any deterministic steps, any observer, duplicate-free history |
| `CONGRUENCE.md` Theorem U, `W(f×f)` iff `f` unary | `prod_satW_iff_unary` (and `satWOn_of_unary`) | `ProductU.lean` | any footprint type, any domain, no size hypotheses |
| `CAUSE-NOTE.md` Theorem 8, conditional-passing lemma: a coordinate reading both inputs passes conditionally iff it is not XOR form | `passesCond_iff_not_xorForm` | `CondPass.lean` | any domain (the note states it for finite domains) |
| `CAUSE-NOTE.md` Theorem 8, hardness: the gadget history makes `e` an actual cause iff the CNF is satisfiable | `Gadget8.actualCause_iff_sat` | `Gadget8.lean` | any domain, any coordinate `G` that passes conditionally, any other coordinate `k`, any CNF (correctness of the reduction; its polynomial size is by inspection) |
| `CAUSE-NOTE.md` Theorem 7, hardness: the blind-kept-run gadget makes `e` an original Halpern–Pearl cause iff the CNF is satisfiable | `Gadget7.hpCause_iff_sat` | `Gadget7.lean` | Boolean; the coordinate `r ⊕ ((p ⊕ α) ∧ (q ⊕ β))` for any `r, α, β`, any other coordinate `k`, any CNF with nonempty clauses |
| Normal form of non-affine Boolean coordinates (used by Theorems 2 and 7) | `Gadget7.nonaffine_form` | `Gadget7.lean` | every Boolean function of two inputs |
| An original-HP cause is an actual cause | `HPCause.actualCause` | `Cause.lean` | any deterministic steps |
| Span identity behind the affine theorem and the notes' span algorithm: over GF(2), `Rep(W ⊔ W∘f) = ψ_f(Rep W)`, so the iterated span represents subsequence reachability exactly, and stays inside any space every step keeps | `rep_regress`, `span_exact`, `span_stays`, `map_pow_le` | `Span.lean` | any deterministic steps on any state type, duplicate-free word; `map_pow_le`: a step that keeps `L = span{1, G}` keeps `L^d` |
| `CAUSE-NOTE.md` Theorem 1's pipeline is exact: regress the target along `v` in the pair system, pull back through `x ↦ (σ_e x, x)`, regress along `u`, test `s₀` | `actualCause_iff_span`, `hpCause_iff_span` (and `pair_reduction`, `hpCause_iff_pair`) | `SpanCause.lean` | any deterministic steps, any observer, any subspace representing the target, duplicate-free history |
| `CAUSE-NOTE.md` Theorem 8, P side: unary and XOR-form coordinates are one-hot affine, and for one-hot affine steps every space the pipeline builds lies in `L²`, of dimension at most `(|C|·|D|+1)²` (`(2|C|·|D|+1)²` on pairs) | `thm8_P`, `oneHotAffine_of_coords`, `causeSpan_le`, `finrank_L1_sq`, `finrank_L2_sq` | `SpanCause.lean` | finite cell set `C` and domain `D`, one-cell observer, steps of any footprint whose coordinates are each unary or XOR form (more generally any one-hot affine steps) |
| `CAUSE-NOTE.md` Theorem 7, tractable side (original HP): the same pipeline from the target `[a_o = o*](1 + [b_o = o*])` | `thm7_P` | `SpanCause.lean` | same as `thm8_P`; covers Theorem 1(i) (unary steps, any finite domain) and Theorem 1(ii) at `p = 2` (`oneHotAffine_of_affine`, GF(2)-affine steps of any footprint) |

## Not formalized in Lean

Everything not in the table above. In particular:

- **Paper:** Theorem 13(c) (the fixed-`w` converse) and the refinement of 13(a) to `W_{min(w,k-1)}`; Theorem 14's term
  counts and running time; Theorem 8's query count; Proposition 17; the affine theorem (Theorem 23); every hardness
  result (Theorems 29, 35 and 39, Corollaries 31 to 33, Proposition 36); Lemma 37; the Canon Lemma. Some of these are
  machine-checked in Verus over models instead (`artifact/`, paper Section 9).
- **Notes:** of the P sides of Theorems 1, 7 and 8, the observer of width `w > 1` (degree `2w`), Theorem 1(ii) over
  GF(p) for `p > 2`, the cylinder algorithm of Theorem 1(i) (Lean proves the span pipeline instead, which decides the
  same question), and the running time (Lean proves the answer exact and bounds the dimension of every space; that a
  basis is kept in polynomial time is not stated); that a one-hot affine coordinate reading both inputs is in XOR
  form; Theorems 1 to 6 of `CAUSE-NOTE.md` apart from the
  lockstep reduction; the results of `CONGRUENCE.md` other than Theorem U.
- **Complexity classes are not formalized.** For a hardness result the Lean statement is the correctness of the
  reduction (the instance's answer equals satisfiability); that the instance has polynomial size, and membership in
  NP or coNP, are by inspection.

## Planted defects

Each of these 18 one-line changes makes `lake build` fail (checked 2026-12-02, file restored after each):
`closure_b` with a certificate of width `|A| - 1`; Theorem U's step 3 asking for 3 cells instead of 2;
`ActualCause` with `e` kept in both runs; Theorem U with `Unary f` replaced by `True`; conditional passing with
`h` forced to the identity; the conditional-passing lemma without the reads-both hypothesis; the gadget with `W := Y` (no `h`); the gadget
without the merge hypothesis `h(G(a,c')) = h(G(b,c'))`; the second gate writing its output on the carrier; Theorem 7's `X` copy with the wrong negation bit for later
clauses; Theorem 7 without the nonempty-clause hypothesis; Theorem 7's first gate writing its output on `X`;
`rep_regress` without the skip branch (`W ∘ f` in place of `W ⊔ W ∘ f`); the `Diff` indicator without its leading `1 +`;
a two-cell coordinate in AND form in place of XOR form; `diag` applying `e` to copy B instead of copy A; the HP
indicator without the negation on copy B; `L` without the constant `1`.
