# Lean 4 formalization

Lean `v4.36.0` with Mathlib `v4.36.0`. Build:

```sh
cd lean
lake exe cache get      # Mathlib's prebuilt files
lake build              # expect: Build completed successfully
lake env lean Axioms.lean   # every theorem: a subset of [propext, Classical.choice, Quot.sound]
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
| Lemma "Helpers satisfy W": one-cell sets (any constant map) and two-cell conditional sets satisfy W | `Helpers.const_satW`, `Helpers.condSet_satW` | `Helpers.lean` | any domain |
| Lemma "AND witness excludes W": a map with an AND witness at `a` fails W at `A = {a}` | `Helpers.andWitness_not_satW` | `Helpers.lean` | any domain, any footprint size |
| Corollary 31, Boolean three-cell steps: the concrete chain (`t₀ := 1`, `V_i := 1`, `c_j := c_j ∨ ℓ`, `t_{j+1} := t_j ∧ c_j`, `Y`, `Z`) is deletion-equivalent iff the CNF is unsatisfiable | `Chain3.chain3_delEq_iff`, `chain3_reach_iff` (and `one_swap_end`: the one-swap lemma with the pair last, needing only `y, z ∉ u`) | `Chain3.lean` | any CNF whose variables are below `n`; correctness of the chain |
| Corollary 32, two cells and three values: `(t, c) ↦ (t, 2 if t = 1 ∧ c = 1 else 0)` has an AND witness, so the reduction of Theorem 29 applies (whole state and one cell) | `Helpers.cor32_witness`, `cor32_delEq_iff`, `cor32_delEq_w_iff`, `gate3_not_satW` | `Helpers.lean` | any nonempty CNF whose variables are below `n` |
| Corollary 33, dichotomy relative to the helpers: if every step satisfies W the cylinder algorithm is exact; a map with an AND witness fails W and carries the reduction; `a := a ∧ (b ⊕ c)` fails W and has no AND witness | `Helpers.dichotomy_tractable`, `dichotomy_hard`, `dichotomy_incomplete` | `Helpers.lean` | as Theorem 14 and Theorem 29; the P and coNP statements themselves are not formalized |
| Proposition 36, a Boolean affine map that is hard with helpers: `A` is GF(2)-affine, no GF(2)-affine map has an AND witness, the five-cell word `ω₁ω₂ω₃` has an AND face, and the reduction of Theorem 35 over it is correct | `AffHard.A_affine`, `affine_no_witness`, `face`, `affHard_delEq_iff` | `AffHard.lean` | `affine_no_witness`: any footprint size; each `ωᵢ` is a `Step` on five cells |
| Proposition 17, the bad-swap set: disjoint footprints commute (`B = ∅`); membership in `B(y,z)` depends only on `S_y ∪ S_z`, so `B` is a union of cylinders of that width, `≤ 3` for footprints of size `≤ 2` sharing a cell; the paper's example has `B = {(0,1,1)}`, which needs width 3 | `BadSwap.commute_of_disjoint`, `badSwap_disjoint`, `badSwap_local`, `badSwap_inDw`, `badSwap_width3`, `example_B`, `example_not_D2` | `BadSwap.lean` | any cell type, any domain (the example: Boolean, three cells). The histogram over 65,536 pairs is not formalized |
| Lemma 37, NAF preservation: for a single-write Boolean three-cell step, regression keeps every NAF predicate NAF iff the local map has no AND witness | `NAF.naf_iff` (`naf_preserved`, `naf_broken`) | `NAF.lean` | any cell type. The paper reduces the "if" direction to an exhaustive check over NAF predicates on four cells; Lean proves it directly by a case analysis on where the face cells lie |
| Canon Lemma: if every `O_c` contains a diagonal pair, a separating pick from the `O_c` exists iff one from the `canon_c` does; without the hypothesis it fails (two cells, parity) | `Canon.canon_lemma`, `canon_needs_diagonal` | `Canon.lean` | any finite cell type, any Boolean `F` |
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

- **Paper:** running times: Theorem 14's time bound and the `Cov` tables, Theorem 23's polynomial time (Gaussian
  elimination), and both theorems' corollaries for deletion-equivalence through BUBBLE; Theorem 8's query count;
  the tightness remark after Theorem 13 (`N ≥ w+k-2` does not suffice, an empirical finding); Proposition 17's histogram
  over 65,536 pairs; every complexity-class statement (P, coNP, W[1], XP) and every instance-size bound; Corollary 19
  (counting form); Corollary 38; Propositions 21 and 22. Some of these are
  machine-checked in Verus over models instead (`artifact/`, paper Section 9).
- **Notes:** of the P sides of Theorems 1, 7 and 8, the observer of width `w > 1` (degree `2w`), Theorem 1(ii) over
  GF(p) for `p > 2`, the cylinder algorithm of Theorem 1(i) (Lean proves the span pipeline instead, which decides the
  same question), and the running time (Lean proves the answer exact and bounds the dimension of every space; that a
  basis is kept in polynomial time is not stated); that a one-hot affine coordinate reading both inputs is in XOR
  form; Theorems 1 to 6 of `CAUSE-NOTE.md` apart from the
  lockstep reduction; the results of `CONGRUENCE.md` other than Theorem U.
- **Complexity classes are not formalized.** For a hardness result the Lean statement is the correctness of the
  reduction (the instance's answer equals satisfiability, or the existence of a multicoloured independent set); that
  the instance has polynomial size, membership in NP or coNP, W[1]-hardness and the XP bound are by inspection or
  paper proofs.

## Planted defects

Each of these 58 one-line changes makes `lake build` fail (checked 2026-12-02, file restored after each):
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
place of `¬x_u`; Corollary 32's gate as OR instead of AND; Corollary 33's
example as `a := a ∧ b`; a conditional set testing its own target; Corollary 31's `A_j` ignoring the token; Corollary
31's literal step with the wrong sign; the pair-last one-swap lemma with `z` allowed in `u`; Proposition 36's word
reversed; `A` without its last `+1`; Proposition 36's `q` off value `0` instead of `1`; the Canon Lemma without the
diagonal hypothesis; `canon` without the `X_c` disjunct; Proposition 17 with width 2; commuting without disjoint
footprints; Proposition 17's example map with OR; Lemma 37 without the no-witness hypothesis; Lemma 37's step also
writing `b`; flips commuting on one cell.
