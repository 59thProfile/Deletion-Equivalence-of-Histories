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
| Theorem 13(a) as stated, with `W_{min(w,k-1)}` in place of W | `closure_a_fixed` | `ClosureC.lean` | any cell type, any domain, any footprint size |
| Theorem 13(c), the fixed-`w` converse: `N ≥ w+k-1` and `ψ(D_w) ⊆ D_w` give `W_{min(w,k-1)}` | `closure_c` | `ClosureC.lean` | finite cell set, domain with at least two values |
| Theorem 13, last clause: for `N ≥ w+k-1` and `w ≥ k-1`, `W(f) ⇔ ψ(D_w) ⊆ D_w` | `closure_iff_fixed` | `ClosureC.lean` | same as `closure_c` |
| Theorem 14, Polynomial algorithm, item 1: the cylinder sets `T_i` cover exactly `R_i`, so `Reach(s₀,u,P)` iff `s₀` lies in a cylinder of `T_1` | `alg_reach`, `alg_cover`, `cover_reg` | `Alg.lean` | finite cell set, finite nonempty domain, every step `W_{min(w,k_σ-1)}`, target cylinders of width `≤ w`, duplicate-free word |
| Theorem 14, item 2: every cylinder has width `≤ w`, `|T_i| ≤ M_w = Σ_{j≤w} C(N,j) d^j ≤ (Nd+1)^w` | `alg_width`, `card_alg_le`, `Mw_eq`, `Mw_le` | `Alg.lean` | same |
| Theorem 14, item 3: at most `|T| + n·M_w·(d+1)^k` cylinders are generated | `gen_le` | `Alg.lean` | same, `k` the largest footprint |
| Theorem 23, Affine steps: over `Z_p`, the span algorithm decides reachability exactly, and for affine steps and a target on `≤ w` cells every space lies in degree `≤ w(p-1)`, of dimension `≤ C(N+w(p-1), w(p-1)) ≤ (N+1)^{w(p-1)}` | `affine_steps` (and `repF_regress`, `spanF_exact`, `targetInd_apply`, `target_ind_mem`, `finrank_LA_pow_le_choose`) | `Affine.lean` | `p` prime, finite cell set; exactness (`spanF_exact`) holds for any maps over any field |
| Lemma 6, One-swap lemma, budgeted form: with budget `b` and nothing after the pair, `u y z ≡^{≤b} u z y` iff no deletion set of size `≤ b` inside `u` reaches `B(y,z)` | `Budget.one_swap_budget` | `Budget.lean` | any deterministic steps on any state type, whole-state observer, `y, z` not in `u` |
| Theorem 29, AND-witness hardness (correctness of the reduction): the two histories are deletion-equivalent iff the CNF is unsatisfiable, and the prefix reaches `a_m = v` iff it is satisfiable | `AndWitness.andWitness_delEq_iff`, `andWitness_delEq_w_iff`, `andWitness_reach_iff` | `AndWitness.lean` | any domain with two distinct values, any `f : D^k → D^k` with an AND witness (Definition "AND witness"), any nonempty CNF whose variables are below `n`; whole-state observer and the one-cell observer `w` |
| Theorem 35, AND-face criterion (correctness of the reduction): the same construction with each gate replaced by a copy of a word `ω` whose reach set has an AND face | `AndFace.andFace_delEq_iff`, `andFace_reach_iff` | `AndFace.lean` | any domain with two distinct values, any steps on any footprint type, any duplicate-free word `ω` with an AND face (a point reaching `a = v` along `ω` whose three input-off corners do not), any nonempty CNF whose variables are below `n`; whole-state observer |
| Theorem 39, Budgets make it hard (correctness of the reduction): the Boolean footprint-`≤2` histories with `k + 1` copies of each check step are deletion-equivalent within budget `k` iff the graph has no multicoloured independent set | `Budget.MIS.budget_delEq_iff`, `budget_reach_iff` | `Budget.lean` | any vertex type listed by `vs`, any edge list, any colouring into `k` colours |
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
| Theorem 8, the query count: BUBBLE asks at most `n(n-1)/2` reachability queries | `bubble_queries_le` (count `bubbleQueries`) | `BubbleCount.lean` | any `H₁`, `H₂`; counts every query of `BubbleRev` (one per label after `y` at each level), so an implementation that stops at the first query that fires asks fewer |
| Proposition 22, Domain `d`, two cells: W at `A = {a}` iff every point with `x_a ≠ v`, `f(x)_a = v` lies in a full row or a full column | `prop22` | `Helpers.lean` | any domain, any map on two cells |
| Lemma 26, Helpers satisfy W: one-cell sets and two-cell conditional sets | `lemma26_set`, `lemma26_cond` | `Helpers.lean` | any domain |
| Lemma 28, AND witness excludes W: W fails at `A = {a}` | `lemma28`, `not_satW_of_andWitness` | `Helpers.lean` | any domain, any footprint size |
| Corollary 31, Boolean three-cell steps (correctness of the reduction) | `Corollaries.cor31`, `cor31_witness` | `Corollaries.lean` | the gate `a := b ∧ c` with Theorem 29's chain; the paper's corollary uses a different concrete chain (`t_j := t_{j-1} ∧ c_j`), which is not formalized |
| Corollary 32, Two cells, three values: the stated AND witness, and the reduction for whole-state observation and the one cell `w` | `Corollaries.cor32`, `cor32_w`, `cor32_witness` | `Corollaries.lean` | the map of the corollary over `Fin 3` |
| Remark "Helpers change the complexity": `a := a + b (mod 3)` has the stated AND witness | `Corollaries.remark_helpers_witness` | `Corollaries.lean` | as stated |
| Proposition 36, A Boolean affine map that is hard with helpers: `A` is GF(2)-affine, no coordinate has an AND witness, `P_ω` has the stated AND face, and Theorem 35's reduction over `ω` is correct | `Corollaries.prop36_affine`, `prop36_noWitness`, `prop36_corners`, `prop36` | `Corollaries.lean` | the word `ω` of the proposition, each step acting through `Step.act` |

## Not formalized in Lean

Everything not in the table above. In particular:

- **Paper:** running times: Theorem 14's time bound and the `Cov` tables, Theorem 23's polynomial time (Gaussian
  elimination), and both theorems' corollaries for deletion-equivalence through BUBBLE;
  the tightness remark after Theorem 13 (`N ≥ w+k-2` does not suffice, an empirical finding); Proposition 17; the hardness
  results other than the correctness of the reductions of Theorems 29, 35 and 39 (Corollary 33, the complexity-class parts of Corollaries 31 and 32 and of
  Proposition 36, and every complexity-class statement); Lemma 37; the Canon Lemma. Some of these are
  machine-checked in Verus over models instead (`artifact/`, paper Section 9).
- **Notes:** of the P sides of Theorems 1, 7 and 8, the observer of width `w > 1` (degree `2w`), Theorem 1(ii) over
  GF(p) for `p > 2`, the cylinder algorithm of Theorem 1(i) (Lean proves the span pipeline instead, which decides the
  same question), and the running time (Lean proves the answer exact and bounds the dimension of every space; that a
  basis is kept in polynomial time is not stated); that a one-hot affine coordinate reading both inputs is in XOR
  form; Theorems 1 to 6 of `CAUSE-NOTE.md` apart from the
  lockstep reduction; Theorem 9 of `CAUSE-NOTE.md` (bounded contingencies); the results of `CONGRUENCE.md` other than Theorem U.
- **Complexity classes are not formalized.** For a hardness result the Lean statement is the correctness of the
  reduction (the instance's answer equals satisfiability, or the existence of a multicoloured independent set); that
  the instance has polynomial size, membership in NP or coNP, W[1]-hardness and the XP bound are by inspection or
  paper proofs.

## Planted defects

Each of these 48 one-line changes makes `lake build` fail (checked 2026-12-02, file restored after each):
`closure_b` with a certificate of width `|A| - 1`; Theorem U's step 3 asking for 3 cells instead of 2;
`ActualCause` with `e` kept in both runs; Theorem U with `Unary f` replaced by `True`; conditional passing with
`h` forced to the identity; the conditional-passing lemma without the reads-both hypothesis; the gadget with `W := Y` (no `h`); the gadget
without the merge hypothesis `h(G(a,c')) = h(G(b,c'))`; the second gate writing its output on the carrier; Theorem 7's `X` copy with the wrong negation bit for later
clauses; Theorem 7 without the nonempty-clause hypothesis; Theorem 7's first gate writing its output on `X`;
`rep_regress` without the skip branch (`W ∘ f` in place of `W ⊔ W ∘ f`); the `Diff` indicator without its leading `1 +`;
a two-cell coordinate in AND form in place of XOR form; `diag` applying `e` to copy B instead of copy A; the HP
indicator without the negation on copy B; `L` without the constant `1`; `closure_c` with `N ≥ w+k-2`; `closure_c`
over a domain that may have one value; `closure_a_fixed` with `W_{min(w-1,k-1)}`; `Cov` with width `< |L|`;
`alg_cover` with `W_{min(w-1,k-1)}`; `M_w` with `d^{j+1}`; `gen_le` without the `|T|` term; `repF_regress` without
the skip branch; the Fermat indicator with exponent `p`; an affine step allowing squares; degree `w(p-2)` in place of
`w(p-1)`; stars and bars off by one; the AND witness without the `q`-only off corner in (ii); the AND witness
without `x_a ≠ v` in (iii); Theorem 29's reach criterion with `z₀ = z₁` allowed; Theorem 29 stated as "equivalent iff
satisfiable"; the AND face without the `p`-only non-reach condition; Theorem 35's chain without the token steps;
Theorem 35 with `ω` allowed to repeat labels; Theorem 39 with one AND copy per check instead of `k + 1`; Theorem 39
with budget `k + 1`; the budgeted one-swap lemma with `y` allowed in `u`; Theorem 39's edge step reading `x_u` in
place of `¬x_u`. Added 2026-12-03 (each made `lake env lean` on its file fail, file hash checked before and after, restored with `cp`): Corollary 31's witness with `x = (0,1,0)`; Corollary 32's witness with `p' = 1`; the remark's witness with `v = 1`; Proposition 36's `x` with `c₁ = 0`; Proposition 36's `A` with first coordinate `x₀ ∧ x₁` (not affine); Proposition 22's column condition without `u' ≠ v`; the query bound `n(n-1)/3`.
