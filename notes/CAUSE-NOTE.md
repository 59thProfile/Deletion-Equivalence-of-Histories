# Actual cause by deletion: a dichotomy for Boolean two-cell steps, and the full Halpern-Pearl conditions

Research note, 2026-11-29. Notation is `W-NOTE.md`'s and `CONGRUENCE.md`'s. Status markers: **[proof here]**, **[checked]**,
**[open]**. Scope of everything here: tested-not-proven.

## 0. Results

1. **Equivalence is easy, causation is hard.** For Boolean steps of footprint at most 2, deletion-equivalence is in P
   (Lemma K), but "is step `e` an actual cause of the observed cell under some deletion contingency" is NP-complete as
   soon as the step class contains one map that is not affine over GF(2) (Theorem 2). With the unary maps present this
   is a dichotomy: P if every map is affine, NP-complete otherwise (Corollary 3).
2. **Two product-closed tractable classes.** Actual cause is in P for unary steps over any finite domain and for affine
   steps over GF(p), with an observer of bounded width (Theorem 1).
3. **Halpern-Pearl.** Deletion-equivalence is exactly agreement of every contingency but-for verdict for a two-valued
   observer (Lemma 5), and strictly finer than agreement of the original, updated or modified Halpern-Pearl verdicts
   (Theorem 6, witnesses as real state machines). The AC2(b) condition is what hides the difference.

## 1. The question

Fix a history `H = u e v` over distinct labels, a start state `s0` and an observer `obs`. Write `f(D) = obs(run(H
minus D, s0))`. Then

    AC(H, e, obs):  there is G ⊆ labels(H) \ {e} with f(G) ≠ f(G ∪ {e}).

This is the existential form of the verdict `V(e, G)`. Membership in NP is immediate for polynomial steps
(guess `G`, run twice).

**The lockstep product.** Both runs delete the same labels of `u`, so after `u` they are in the same state
`s ∈ {s0}·u`. Then run A applies `e` and run B does not, and every label of `v` is kept in both or deleted in both. So
`AC` holds iff some `s ∈ {s0}·u` has `Reach((σ_e(s), s), v, Diff)` in the pair system on `2N` cells whose steps are
`σ × σ`, with `Diff = { (a, b) : obs(a) ≠ obs(b) }`.

## 2. The tractable side

**Theorem 1** [proof here; checked T1, T2]. `AC` is decidable in polynomial time, for fixed footprint bound `k`, domain
size `d` (or prime `p`) and observer width `w`, when
- (i) every step map is unary (each output coordinate reads at most one input coordinate), over any finite domain; or
- (ii) every step map is affine over GF(p).

*Proof.* Regress `Diff` backwards along `v` in the pair system (skip or apply), pull it back through `σ_e × id`
(apply only), restrict to the diagonal (substitute copy B's cell `c` by copy A's cell `c`), regress along `u` in the
single system, and test `s0`. Exactness of each regression is `W-NOTE.md` Lemma 3 (cylinders) or the span identity of
the paper's affine theorem; pulling back through one fixed map and restricting to the diagonal are exact for any
representation that is closed under preimages and substitution. Size:
- (i) `Diff` is a union of width-`2w` cylinders. Unary maps are W (`CONGRUENCE.md` section 4) and products of unary maps
  are unary, so by `W-NOTE.md` Theorem 4(a) every regressed set stays a union of cylinders of width `≤ 2w`; the preimage
  of a width-`m` cylinder under a unary map is a union of width-`≤ m` cylinders; the diagonal restriction does not widen
  a cylinder. At most `(2N·d + 1)^{2w}` cylinders exist at each stage.
- (ii) The indicator of `Diff` is a reduced polynomial of degree `≤ 2w(p−1)`. `σ × σ` and `σ_e × id` are affine on the
  doubled cells, and the diagonal is an affine substitution; none raises degree. The paper's dimension bound
  `binom(2N + 2w(p−1), 2w(p−1))` applies. ∎

`ac_tractable_check.py` runs both algorithms against brute force: 400 random unary instances over a 3-valued domain
(226 no, 174 yes, widest cylinder 2 for a one-cell observer) and 400 affine GF(2) instances (271 no, 129 yes, degree at
most 1), all agreeing; the plant without the skip branch disagrees on 76 and 57.

## 3. The hard side

**Theorem 2** [proof here; checked H1]. Let `f` be any Boolean map on two cells that is not affine over GF(2). Then `AC`
is NP-complete for histories whose steps are `f` (on any footprint, in either cell order) together with the unary
Boolean maps: one-cell constants `x := 1`, copies `b := a` and negated copies `b := ¬a` on two-cell footprints. The
observer is one cell.

*Proof (reduction from CNF satisfiability).* `f` is not affine, so some output coordinate `g = f_j` is a non-affine
function of its two inputs, i.e. `g(p, q) = r ⊕ ((p ⊕ α) ∧ (q ⊕ β))`. Then `g` passes a difference in `p` exactly when
`q = 1 ⊕ β` (the *active* value of `q`), and symmetrically. Place `f` so that its output `j` lands on the cell that is
not carrying the difference. For a CNF over `x_1..x_n` with clauses `C_1..C_m`:
1. Cells `x_i` (initially 0), `T_0` (0), `T_1..T_m` (initially active), and fresh temps `X, Y` per literal gadget, with
   `Y` initially inactive.
2. Steps, in order: `x_i := 1` for each `i` (kept means true); `e: T_0 := 1`; then for each clause `C` and each literal
   `l ∈ C` a gadget: `X := T_{C−1}`; `Y := l` (a copy or a negated copy, so that `Y` is active exactly when `l` is
   true); `f` on `(X, Y)` with its output `j` on `Y`; `f` on `(T_C, Y)` with its output `j` on `T_C`. Observer: `T_m`.
3. The two lockstep runs differ only from `e` on, at `T_0`. A cell differs between the runs only if some step wrote it
   from an input that differs. Variable cells and literal copies never differ.
4. If the CNF is satisfiable, take `G` that keeps `x_i := 1` exactly for the true variables and, for each clause,
   keeps the four steps of one gadget whose literal is true and deletes every other gadget step. The difference passes
   `T_{C−1} → X → Y → T_C` at each clause, because `Y` is active at the first `f` and `T_C` is active at the second.
   So `T_m` differs: `AC` holds.
5. If `AC` holds, `T_m` differs between the runs. Trace the difference back: `T_C` can only receive it through a kept
   second `f` from its gadget's `Y`; that `Y` only through a kept first `f` from `X`, which passes only if `Y` held the
   active value at that moment, i.e. the literal copy was kept and the literal is true (a deleted copy leaves `Y`
   inactive); and `X` only through a kept copy from `T_{C−1}`. A deleted `f` leaves the output cell as it was, which
   for `Y` is a literal copy (never different) and for `T_C` is its previous value. By induction on `C`, every clause
   has a true literal under the assignment `G` encodes. ∎

`ac_hardness_check.py` builds this instance for **every one of the 192 non-affine Boolean two-cell maps** and 6 random
small CNFs each (1,152 formulas, 978 satisfiable, 174 not), decides `AC` exactly by a forward search over the pair states
(largest frontier 192), and finds `AC = SAT` on all. The plant that puts the gate's output on `X` instead of `Y` lets a
deleted gate pass the difference and answers yes on all 174 unsatisfiable formulas.

**Corollary 3 (dichotomy)** [proof here]. Let `C` be a class of Boolean maps of footprint at most 2 that contains the
unary Boolean maps. `AC` over `C` is in P if every map of `C` is affine over GF(2) (Theorem 1(ii)), and NP-complete
otherwise (Theorem 2). Every Boolean unary map is affine, so the unary maps alone are on the P side. The same classes
have deletion-equivalence in P throughout (Lemma K and Corollary 9 of `W-NOTE.md`).

*Reading.* The two-run product turns two-valued cells into four-valued pair cells, and Lemma K's pin, which needs two
values, is lost; `STEP-3.3-PRECHECK.md` saw this as width growth, and Theorem 2 shows it is intrinsic. This is the
first place in the programme where the counterfactual question changes complexity between "are two orders
interchangeable" and "did this step matter".

**Open** [open]. (a) The dichotomy for classes that do not contain the unary maps, and for footprint 3. (b) Domains
`d ≥ 3`: unary maps are on the P side, but which non-unary, non-affine classes are hard? The gadget needs a map that
passes a difference conditionally on a literal; over larger domains "active value" becomes "active set". (c) Bounded
contingencies `|G| ≤ b` (responsibility): the reduction uses an unbounded `G`.

## 4. The full Halpern-Pearl conditions

**The causal model of a history** (the coarse deletion model). Endogenous variables: one Boolean `K_l` per label
(actual value 1, the step happened) and the outcome `O = f({l : K_l = 0})`. With `o* = f(∅)`, the singleton cause
`K_e = 1` of `O = o*` under contingency `{K_g = 0 : g ∈ G}` is, per definition:

| Definition | AC2(a) | AC2(b) |
|---|---|---|
| original HP (Halpern-Pearl 2001/2005 conference form) | `f(G ∪ e) ≠ o*` | `f(G) = o*` |
| updated HP (Halpern-Pearl 2005) | `f(G ∪ e) ≠ o*` | `f(G') = o*` for every `G' ⊆ G` |
| modified HP (Halpern 2015) | contingencies only freeze actual values, so `G = ∅`: `f({e}) ≠ o*` | none |

AC1 holds because the step happened and `O = o*`; AC3 (minimality) is vacuous for a singleton cause. Freezing a
variable of `Z` at its actual value is a no-op here, except `O` itself, which makes the outcome hold trivially. A finer
model with intermediate state variables would allow contingencies that freeze states, which no deletion expresses;
those are outside this note **[open]**.

**Lemma 5 (the but-for verdicts determine deletion-equivalence)** [proof here; checked F2 exhaustively on 4 labels].
For a two-valued observer, if `V_{H1}(e, G) = V_{H2}(e, G)` for every `e, G` then `H1 ≡_{s0} H2`; the converse holds for
any observer.
*Proof.* `V(e, G)` says whether `f` changes along the edge `G → G ∪ e` of the cube of subsets. `f_{H1}(Λ) = f_{H2}(Λ) =
obs(s0)` (everything deleted). The cube is connected, so with two values the edge flips and one value fix `f`. ∎
`hp_bridge.py` checked it on random machines.

**Theorem 6 (HP verdicts are strictly coarser)** [checked F3, F4, F5: witnesses]. For a two-valued observer there are
histories `H1 = 0123`, `H2 = 3210` with the same actual outcome, equal original-HP verdicts for every `(e, G)`, and
`H1 ≢ H2`; the same for the updated and the modified definitions. Each witness is realized by an explicit 65-state
deterministic machine (one state per word, the prefix-tree machine) and checked by running the histories; in each, the
two orders differ only when labels 0 and 1 are deleted.
*Why.* An HP verdict at `(e, G)` reports the edge `G → G ∪ e` only when `f(G) = o*` (AC2(b)). An edge leaving a set
whose value is already `≠ o*` is never reported, so `f` can differ on sets that no HP verdict reaches.

So: for a yes/no outcome, deletion-equivalent orders are exactly those that no "but for this step, given those were
removed" question tells apart (Lemma 5); Halpern-Pearl's robustness condition AC2(b) blinds the verdicts to part of that
(Theorem 6), and only the modified definition's but-for question is answerable by one replay.

*A correction to a check.* `hp_bridge.py` sampled machines with at most 4 states. The witnesses of
Theorem 6 need more states, so a sampler of that size cannot find them; `hp_full_check.py` enumerates all functions on
the 4-label cube instead and realizes the collisions (hazard 23).

**Complexity of HP causes** [open]. In the Theorem 2 instance the actual run already carries the difference when the
all-true assignment satisfies the CNF, so it does not transfer to original or updated HP as it stands. Whether
"is `e` an HP cause" is NP-hard for Boolean two-cell steps needs a gadget whose actual outcome is fixed; not done.

## 5. Checks

| Script | Claims | Plants | Size, time |
|---|---|---|---|
| `ac_tractable_check.py` | T1, T2 (Theorem 1) | no-skip (T1 and T2 red) | 400 + 400 random instances; ~2 s |
| `ac_hardness_check.py` | H1 (Theorem 2) | output-on-X (174 of 174 unsatisfiable answer yes) | 192 maps x 6 CNFs; ~2 s |
| `hp_full_check.py` | F1 to F5 (Lemma 5, Theorem 6) | F1-unsorted, V-is-orig, orig-is-V | 3,000 random machines; 65,536 cube functions; ~10 s |

All exit 0 on this tree and `--self-test` exit 0. Python 3 standard library only. They catch errors on small instances.

## 6. Sources

- Halpern and Pearl, "Causes and explanations: a structural-model approach. Part I", BJPS 2005; Halpern, "A modification
  of the Halpern-Pearl definition of causality", IJCAI 2015; Eiter and Lukasiewicz 2002; Aleksandrowicz, Chockler,
  Halpern and Ivrii 2017. In `plan-refs.bib`. The table in section 4 follows the definitions as summarized in Halpern
  2015 and Aleksandrowicz et al. 2017; the definitions were not re-read in full for this note.
- `../paper/paper.tex` (Lemma K, the affine theorem, Theorem Bubble), `W-NOTE.md`, `STEP-3.3-PRECHECK.md`.
