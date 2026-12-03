# Actual cause by deletion: a dichotomy for Boolean two-cell steps, and the full Halpern-Pearl conditions

Research note, 2026-11-29. Notation is `W-NOTE.md`'s and `CONGRUENCE.md`'s. Status markers: **[proof here]**, **[checked]**,
**[open]**. Scope of everything here: tested-not-proven.

Lean (added 2026-12-02): the lockstep reduction of §1, the conditional-passing lemma, and the correctness of the
hardness reductions of Theorems 7 and 8 are machine-checked in `../lean/` (`actualCause_iff_pair`,
`passesCond_iff_not_xorForm`, `Gadget8.actualCause_iff_sat`, `Gadget7.hpCause_iff_sat`); see `../lean/README.md` for
exactly what those statements cover. Added the same day: the span pipeline of Theorem 1 is exact for any steps, and
for a one-cell observer and one-hot affine steps (unary or XOR-form coordinates, or GF(2)-affine steps) every space it
builds has dimension at most `(2|C||D|+1)^2` (`thm8_P`, `thm7_P`). Running time and wider observers are not in Lean.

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
   Deciding an original-HP cause has the same dichotomy as actual cause: NP-complete with one non-affine Boolean
   two-cell map, in P for unary and affine steps (Theorem 7, added 2026-11-30). Updated HP stays open.
4. **Any finite domain** (Theorem 8, added 2026-11-30). For footprint at most 2 with every unary map present, `AC` is
   in P if every output coordinate is unary or an XOR of one bit of each input, and NP-complete otherwise.
5. **Bounded contingencies** (Theorem 9, added 2026-12-01). With `|G| ≤ b`, the least contingency is computable in P
   for unary and affine steps; on the NP side `AC_b` is W[1]-hard in `b` for every non-affine Boolean two-cell map
   (Theorem 9(c′), the token route, which also covers the 80 maps whose passing coordinate negates its cell).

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

### Domains of three or more values (added 2026-11-30)

Let `D = {0, …, d−1}`, `d ≥ 2`. An output coordinate `g(p, q)` of a map of footprint 2 is *unary* if it reads at most
one input, and in *XOR form* if it reads both, takes exactly two values `{s, t}`, and `[g = s] = α(p) ⊕ β(q)` for
Boolean functions `α, β` on `D`. At `d = 2` the XOR-form coordinates are exactly the non-unary affine ones.

**Theorem 8 (dichotomy over any finite domain)** [proof here; checked R0 to R3]. Let `C` be a class of maps of
footprint at most 2 over `D` that contains every unary map (one-cell maps `x := h(x)`, two-cell maps whose coordinates
each read one input). `AC` over `C`, with a one-cell observer, is in P if every output coordinate of every map in `C`
is unary or in XOR form, and NP-complete otherwise. For `d = 2` this is Corollary 3.

*Proof, P side.* Encode each cell `c` by one-hot bits `e_{c,v} = [x_c = v]` and work with multilinear polynomials over
GF(2) on the one-hot points. A Boolean function of one cell is linear in that cell's bits, so a coordinate is
*one-hot affine* (every value indicator `[g = w]` is a degree-1 polynomial) iff every `[g = w]` has the form
`A_w(p) ⊕ B_w(q)`. Unary and XOR-form coordinates are one-hot affine (an XOR-form coordinate has
`[g = s] = α ⊕ β` and `[g = t] = 1 ⊕ α ⊕ β`); conversely a one-hot affine coordinate that reads both inputs is in XOR
form (checked exhaustively at `d = 3` and sampled at `d = 4`, claim R0; it also follows from the lemma below, since
one-hot affine excludes conditional passing). So every step of `C` substitutes degree-1 polynomials for the bits of its
footprint. The indicator of `Diff` for observer `o` is `1 ⊕ Σ_v e_{A,o,v} e_{B,o,v}`, of degree 2. Theorem 1's pipeline
(regress along `v` in the pair system with skip-or-apply, pull back through `σ_e × id`, substitute copy B's bits by copy
A's, regress along `u`, evaluate at the one-hot image of `s0`) keeps the span of the regressed indicators exact,
because a state lies in a union of sets iff some polynomial in the span of their indicators is 1 there; no step raises
the degree above 2. The span lives in the space of polynomials of degree `≤ 2` in `2Nd` variables, of dimension
`O((Nd)^2)`. For an observer of width `w` the degree is `2w`. ∎

*Lemma (conditional passing).* Say `g(p, q)` *passes conditionally* if there are values `a ≠ b` of `p` (the carrier),
`c` and `c'` of `q` (the control) and a map `h: D → D` with `h(g(a,c)) ≠ h(g(b,c))` and `h(g(a,c')) = h(g(b,c'))`.
If `g` reads both inputs, it passes conditionally iff it is not in XOR form [proof here; checked R3, exhaustive at
`d = 3`]. *Proof.* `h` exists iff `g(a,c) ≠ g(b,c)` and `{g(a,c'), g(b,c')} ≠ {g(a,c), g(b,c)}` as sets: take
`h = id` if `g(a,c') = g(b,c')`, and otherwise let `h` send `g(a,c')` and `g(b,c')` to 0, `g(a,c)` to 1 if it is
neither, and everything else to 2. So if `g` does not pass conditionally, any two rows `g(a,·)`, `g(b,·)` are equal or
differ in every column with the same two-element set `S_ab` of values. Three pairwise different rows `a, b, z` would
force `g(a,q) ∈ S_ab ∩ S_az` in every column; if `g(a,·)` were not constant, `S_ab = S_az` and then `g(b,q) = g(z,q)`,
a contradiction; so `g(a,·)` is constant and `g` does not read `q`. Hence there are exactly two row classes, every
value lies in one set `{s, t}`, and the second class is the first with `s` and `t` swapped: `g = enc(α(p) ⊕ β(q))`.
Conversely an XOR-form `g` cannot pass conditionally: its two rows either agree or swap `s` and `t` in every column. ∎

*Proof, NP side.* Membership: guess `G`, run both histories. Hardness: some map `f ∈ C` has a coordinate `f_j` that
reads both inputs and is not in XOR form. Place `f` so that output `j` lands on the control cell and the carrier sits at
position `o = 1 − j`, and write `G(p, q)` for `f_j` with carrier `p` and control `q`. By the lemma there are
`a, b, c, c', h` with `G` passing conditionally. For a CNF over `x_1..x_n` with clauses `C_1..C_m`:
1. Cells `x_i` (initially 0), `T_0` (initially `a`), `T_1..T_m` (initially `c`), and per literal gadget fresh temps
   `X` (initially `a`), `Y` (initially `c'`), `W`, `W'` (initially `a`). Observer `T_m`.
2. Steps, in order: `x_i := 1` for each `i`; `e: T_0 := b`; then for each clause `C` and literal `l ∈ C`:
   `X := φ_C(T_{C−1})`, `Y := ψ_l(x_l)`, `f` on `(X, Y)`, `W := h(Y)`, `W' := φ'(W)`, `f` on `(W', T_C)`, where every
   copy is a unary two-cell map that leaves its source alone, `ψ_l` sends the variable's value to `c` if `l` is true
   and to `c'` if false, `φ_1` sends `a ↦ a`, `b ↦ b` (all else to `a`), `φ_C` for `C ≥ 2` sends `G(a,c) ↦ a`,
   `G(b,c) ↦ b`, and `φ'` sends `h(G(a,c)) ↦ a`, `h(G(b,c)) ↦ b` (all else to `a`). `φ_C` and `φ'` are well defined
   because `h(G(a,c)) ≠ h(G(b,c))`. Every `X` and `W'` therefore holds `a` or `b`.
3. Satisfiable ⇒ `AC`: keep `x_i := 1` for the true variables and, for each clause, the six steps of one gadget with a
   true literal; delete every other gadget step. Inductively `T_{C−1}` holds two different values of
   `{G(a,c), G(b,c)}` (of `{a, b}` for `C = 1`) in the two runs, `φ_C` separates them into `a` and `b`, `Y = c` makes
   `h(G(X, c))` differ, `φ'` separates it again, and `T_C`, still at `c`, receives `G(a,c)` in one run and `G(b,c)` in
   the other. So `T_m` differs.
4. `AC` ⇒ satisfiable: `T_C` first differs only at a kept second gate whose `W'` differs; `W'` differs only if `W`
   differed when it was copied, so the first gate was kept and `h(G(X, Y))` differed; `Y` before that gate is never
   different between the runs and is `c` or `c'`; with `c'` and `X ∈ {a, b}`, `h` merges the outputs, so `Y = c`,
   the literal copy was kept and the literal is true; and `X` differs only if `T_{C−1}` differed. A deleted step leaves
   a temp at a value equal in both runs. By induction every clause has a true literal under the assignment `G`
   encodes. ∎

`dichotomy_d3_check.py` checks the classification exhaustively over all `3^9` coordinates at `d = 3` (51 unary,
54 XOR form, 19,578 neither) and on 6,000 sampled coordinates at `d = 4`: one-hot affine iff unary or XOR form (R0), and
conditional passing iff not XOR form for those reading both inputs, plus XOR form = non-unary affine at `d = 2` (R3).
It runs the one-hot span algorithm against brute force on 300 random `d = 3` histories built from unary maps and maps
with unary or XOR-form coordinates (112 no, 188 yes, 1,372 XOR-form coordinates drawn, degree at most 2; R1), and
builds the gadget for 100 hard maps at `d = 3` and 60 at `d = 4` (68 of them need a non-identity `h`), 3 random CNFs
each (412 satisfiable, 68 not), deciding `AC` by the pair frontier (largest 108): `AC = SAT` on all (R2). Plants:
one-hot affine read as "a function of `p`" (R0, 2,138 wrong), conditional passing with `h = id` only (R3, 884 wrong),
no skip branch (R1, 98 wrong), `W := Y` without `h` (R2, 17 wrong), the gate's output on the carrier (R2, 68 of 68
unsatisfiable answer yes).

*Reading.* Over any finite domain, with the unary maps present, the line between easy and hard is "can a two-input
coordinate pass a difference from one input only when the other holds certain values, after any relabelling". A
coordinate that cannot is an XOR of a bit of each input, and those keep the one-hot degree fixed. Larger domains add
no new tractable class at footprint 2 beyond unary and XOR form.

### Bounded contingencies (added 2026-12-01)

Write `AC_b(H, e, obs)` for `AC` with the extra condition `|G| ≤ b`, and `mincon(H, e, obs)` for the least `|G|` that
witnesses `AC` (undefined when `AC` fails). `mincon` is the size that the Chockler-Halpern degree of responsibility,
`1/(1 + |G|)`, minimizes over contingencies; here it is taken for the existential verdict `V(e, G)` of section 1,
not for any of the Halpern-Pearl variants of section 4.

Call a coordinate `g = f_j` of a Boolean two-cell map *self-passing* if it reads both inputs, is not affine, and, with
the other input `x_o` at its active value `a`, returns its own cell's old value: `g(x_j, a) = x_j`. Writing
`g = r ⊕ ((x_j ⊕ β) ∧ (x_o ⊕ α))` as in Theorem 2, this is `r = β`, and then `g(x_j, 1 ⊕ a) = r`. So a self-passing
coordinate is the conditional reset `x_j := (x_o = a) ? x_j : r`, that is `x_j := x_j ∧ ℓ(x_o)` (`r = 0`) or
`x_j := x_j ∨ ℓ(x_o)` (`r = 1`) for a literal `ℓ`. The other non-affine coordinates negate their own cell when they
pass (`x_j := ¬x_j ∧ ℓ(x_o)` or `¬x_j ∨ ℓ(x_o)`). Of the 192 non-affine Boolean two-cell maps, 112 have a self-passing
coordinate (56 with `r = 0`, 56 with `r = 1`) and 80 do not (claim B3).

**Theorem 9 (bounded contingencies)** [proof here; checked B1 to B4].
- (a) For the classes of Theorem 1 (unary steps over any finite domain, affine steps over GF(p)), with fixed footprint,
  domain and observer width, `mincon` is computable in polynomial time; so `AC_b` is in P with `b` part of the input.
- (b) For every class on the NP side of Corollary 3 or Theorem 8, `AC_b` is NP-complete with `b` part of the input,
  and it is in XP in `b` (`O(|H|^b)` pairs of runs).
- (c) Parameterized by `b`, `AC_b` is W[1]-hard for every Boolean class that contains the unary maps and one map with a
  self-passing coordinate, with a one-cell observer and `e` a copy step.

*Proof of (a).* Index Theorem 1's regressed sets by the budget left: `R_j(c)` is the set of (pair or single) states from
which some kept set of the remaining labels, with at most `c` of them deleted, reaches the target. Then
`R_j(c) = pre_{σ_j}(R_{j+1}(c)) ∪ R_{j+1}(c − 1)`, with the skip term absent at `c = 0` and at `e` (which is never
deleted). A label of `v` deleted in the lockstep product counts once, because both runs delete it. Each `R_j(c)` is a
union of sets of the kind Theorem 1 regresses, and the representation is closed under preimage, union, pull-back
through `σ_e × id` and the diagonal, so each is exact and of the size Theorem 1 bounds. `mincon` is the least `c` with
`s0 ∈ R_0(c)`; `c ≤ |H|`, so the cost is Theorem 1's times `|H| + 1`. ∎

*Proof of (b).* Membership: guess `G` of size at most `b`. Hardness: Theorem 2's or Theorem 8's instance with
`b = |H|`. XP: try every `G` of size at most `b`. ∎

*Proof of (c).* From Multicoloured Independent Set, parameter `k`, as in the paper's budget theorem (section "Bounded
deletions" of `../paper/paper.tex`), whose OR and AND steps are replaced by *gates*. Let `f` have a self-passing
coordinate `j` with active value `a` and reset value `r`. A gate `γ(t, src, want)` is two steps: a copy
`tmp := src ⊕ (want ⊕ a)` into a fresh temp that starts at `a`, then `f` on `(t, tmp)` with `t` at position `j`. With
both kept it acts as `t := (src = want) ? t : r`; `f`'s other coordinate writes only the temp. If either step is
deleted, `tmp` holds `a` or `f` does not run, and `t` is unchanged: **deleting any part of a gate skips it.** Copies
leave their source alone. Set `good = 1` if `r = 0` and `good = 0` if `r = 1` (so a reset always moves a cell away from
`good`).
1. Cells: `x_v` (initially 1) for each vertex; `col_i` for each colour, `ed_uv` for each edge and `t`, all initially
   `good`; `w` (initially 0); the temps.
2. Steps, in order: `Q_v: x_v := 0` for each `v`; for `v ∈ V_i`, `γ(col_i, x_v, 0)`; for each edge `uv`,
   `γ(ed_uv, x_u, 1)` and `γ(ed_uv, x_v, 1)`; for each check cell `κ ∈ {col_i} ∪ {ed_uv}`, `k + 1` gates
   `γ(t, κ, r)`; finally `e: w := t` if `good = 1`, `w := ¬t` if `good = 0`. Observer `w`. `b = k`.
3. `e` is last and only `e` writes `w`, so the runs with and without `e` differ iff `t = good` before `e`: `AC_k` holds
   iff at most `k` deletions before `e` leave `t = good`.
4. (⇐) For an independent set `{v_1, …, v_k}`, `v_i ∈ V_i`, delete `Q_{v_1}, …, Q_{v_k}`. Every `col_i` sees
   `x_{v_i} = 1` and is reset; no edge has both ends chosen, so every `ed_uv` sees a 0 and is reset; every check cell
   holds `r`, every gate on `t` passes, and `t = good`.
5. (⇒) Let `|G| ≤ k` leave `t = good`. Gates have disjoint steps, so at most `k` gates are skipped, and for each check
   cell at least one of its `k + 1` gates on `t` runs. The check cells are final before those gates, and a reset never
   returns `t` to `good`, so every check cell holds `r`. `col_i = r` needs a gate of `V_i` that ran with `x_v = 1`,
   and `x_v = 1` only if `Q_v ∈ G`. These are `k` distinct deletions, so `G` is one `Q_{v_i}` per colour, no gate is
   skipped, and `ed_uv = r` means `u` or `v` is not chosen. So the chosen vertices form a multicoloured independent
   set.
The instance has polynomial size and `b = k`, so the reduction is parameter-preserving; MIS is W[1]-hard in `k`. ∎

`ac_budget_check.py` checks (a) against brute force on 300 unary instances over a 3-valued domain and 300 affine GF(2)
instances (B1, B2: `mincon` exact; it takes the values 0 to 3 and 0 to 4, and is undefined on the rest), the classification (B3), and builds
(c)'s instance for all 112 self-passing maps on random 2-colour graphs (3 per map) and 3-colour graphs (one map in
8), deciding `AC_k` by a forward search with a deletion counter (B4). Plants: the skip costs no budget (B1, B2 red),
one gate per check instead of `k + 1` (B4: all 99 no-instances answer yes), temps that start inactive so a deleted copy
resets instead of skipping (B4: 99 of 99), and the same construction from the 80 maps without a self-passing coordinate
(B4: 73 of 73 no-instances answer yes; this shows the hypothesis is used by the construction, not that those maps are
easy). The unplanted run has 99 no and 251 yes instances, largest frontier 26,473 states, about 35 s.

**Theorem 9(c′) (every non-affine map; the token route)** [proof here; checked B5; added 2026-12-01]. Parameterized by
`b`, `AC_b` is W[1]-hard for every Boolean class that contains the unary maps and one map that is not affine over GF(2),
with a one-cell observer and `e` a one-cell constant. With Theorem 9(a) this is a parameterized dichotomy for the
classes of Corollary 3: `mincon` in P if every map is affine, `AC_b` W[1]-hard in `b` otherwise.

*Why a second construction.* The value construction of (c) protects each gate by `k + 1` copies, which works only if a
skipped gate leaves its cell unchanged. A negating coordinate flips its cell when it passes, so one deleted step can
turn a bad value good. The token route instead carries the *difference* between the two lockstep runs, which a deletion
can stop but never create (Theorem 2, step 3), so no redundancy is needed on the path.

*Proof.* Let `f` have a non-affine coordinate `j`; with the other input at its active value `a` it maps its own cell by
`π` (identity or negation), and at `1 ⊕ a` it writes the constant `r`. A *gate* on a self cell `z` from a source `src`
is a copy `tmp := τ(src)` into a fresh temp that starts at `1 ⊕ a`, then `f` on `(z, tmp)` with `z` at position `j`:
`z := (tmp = a) ? π(z) : r`. Always `τ(r) = a`, `τ(¬r) = 1 ⊕ a`. Two runs whose source holds `r` in one and `¬r` in the
other have the temp active in one and inactive in the other.
1. Cells: `x_v` (initially 1); `T0` (initially `r`); per path a fresh `z` that starts *dead* (`π(z) = r`); per stage a
   cell `C` that starts at `¬r`; the temps. `b = k`.
2. Steps: `Q_v: x_v := 0` for each `v`; `e: T0 := ¬r`; then the stages in series, each reading the previous stage's
   cell (the first reads `T0`) as its *carrier*:
   - a *path* `P(carrier, x_v, want)`: `z := live if x_v = want else dead` (a copy from `x_v`), then a gate on `z` from
     the carrier;
   - a *merge* of a path's `z` into the stage cell `C`: a gate on `C` from `z`, done twice with fresh temps;
   - colour stage `i`: a path `P(carrier, x_v, 1)` for each `v ∈ V_i`, then each path merged into `C_i`;
   - edge stage `uw`: paths `P(carrier, x_u, 0)` and `P(carrier, x_w, 0)`, merged into `C_uw`.
   The observer is the last stage cell.
3. (⇒) A cell differs between the runs only if `e` or a kept step reading a differing cell wrote it. A stage cell is
   written only by its merges, which read its paths' `z`; a path's `z` is written by its condition copy (which reads
   `x_v`, equal in both runs) and by its gate. If that gate runs with the carrier differing, `z` ends as `π(z)` in one
   run and `r` in the other, so it differs only if `z` was live, which needs the copy kept with `x_v = want`. So the
   observer differs only if every stage passed the difference, and a colour stage passes only through a `v ∈ V_i`
   with `x_v = 1`, that is `Q_v ∈ G`. These are `k` distinct deletions: `G` is one `Q_{v_i}` per colour and every
   other step is kept. An edge stage `uw` with both ends chosen has both paths dead and does not pass. So the chosen
   vertices form a multicoloured independent set.
4. (⇐) Delete `Q_{v_1}, …, Q_{v_k}` for an independent set. A dead path's gate writes `r` in both runs (`π(z) = r` when
   active, `r` when not); its merge temps are then active in both runs and each doubled merge is `π(π(C)) = C`. A live
   path's `z` ends `¬r` in the run whose temp was active and `r` in the other. A doubled merge from it sends `C` from
   `c = ¬r` to `π(π(c)) = ¬r` in the run whose merge temp is active (the run where `z = r`) and to `r` in the other: the
   stage cell now differs, holding `¬r` and `r`. All paths of a stage read the same carrier through the same tables, so
   a second live path has the same orientation and leaves the two values as they are. Every colour stage has its live
   path, every edge stage at least one, so the observer differs. ∎

The instance has `O(|V| + |E|)` steps and `b = k`. `ac_budget_token_check.py` builds it for all 192 non-affine maps (80
of them without a self-passing coordinate) on random 2-colour graphs (2 per map) and 3-colour graphs (one map in 12),
deciding `AC_k` exactly by the pair frontier with a deletion counter (B5): 400 instances, 119 no and 281 yes, no
mismatch. Plants: each merge once instead of twice (B5 red), and paths whose `z` starts live, so that a deleted
condition copy passes the token (B5 red).

*Reading.* A budget does not change the classical line for Boolean two-cell steps (P for affine, NP-complete
otherwise), and on the NP side the contingency size is not a parameter that helps: `AC_b` is W[1]-hard in `b` for every
non-affine map (Theorem 9(c′)). For the paper's equivalence question a budget made a P problem hard (Theorem "Budgets
make it hard"); for actual cause the P side stays in P.

**Open** [open]. (a) The dichotomy for classes that do not contain the unary maps, and for footprint 3. (b) Settled for
footprint 2 by Theorem 8. (c) Settled for Boolean footprint 2 by Theorem 9 and 9(c′). Still open:
W[1]-membership of `AC_b` (the paper's R6 for equivalence); the same bound for original HP, where Theorem 9(a)'s
pipeline with `Diff_HP` should apply unchanged [not checked]; the parameterized question over larger domains (the
token route needs only a coordinate that passes conditionally, so Theorem 8's lemma is the likely way in [not checked]).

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
This has a one-line proof; `hp_bridge.py` checked it on random machines.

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

**Theorem 7 (original-HP causes have the same dichotomy)** [proof here; checked P1 to P3, Q1, Q2]. Original HP asks
`HP(H, e)`: some `G ⊆ labels(H) \ {e}` has `f(G) = o*` and `f(G ∪ e) ≠ o*`, with `o* = f(∅)`. Membership in NP is
immediate. It is NP-complete for the classes of Theorem 2, and in P for the classes of Theorem 1.

*Hardness.* Theorem 2's instance does not transfer as it stands: its actual outcome depends on the formula, and on the
same random formulas its original-HP verdict disagrees with satisfiability on 190 of 1,152 (P3). The fix makes the run
that keeps `e` blind to the gadgets. Write `g = f_j` as in Theorem 2, with the difference always entering at the other
position `o`, `act` the value at position `j` that lets it pass, `r = g(¬act, ·)` the output of a gate whose literal is
false, and `ν` the value at position `o` with `g(act, ν) = r`. Change the gadget for literal `l` of clause `C` to
1. `X := T_{C−1}`, or its negation, chosen so that `X = ν` in the kept run (`T_0 = 1` there, and every later `T_C = r`);
2. `Y := l` or its negation, as before (`Y = act` exactly when `l` is true);
3. `f` on `(X, Y)` with output `j` on `Y`;
4. `Z := Y` or its negation, chosen so that `Z = ν` when `Y = r` (a fresh temp);
5. `f` on `(T_C, Z)` with output `j` on `T_C` (`T_C` starts at `act`).

Then:
- **The actual outcome is fixed.** With nothing deleted, every carrier holds `ν` by induction over the gadgets, so every
  gate writes `r`, and `o* = r` for every formula.
- **If the formula is satisfiable,** keep `x_i := 1` for the true variables and the five steps of one true-literal
  gadget per clause, and delete the rest. In the kept run every gate on the path writes `r`, so `f(G) = r = o*`. In the
  run without `e` each carrier is `ν ⊕ 1`, every gate on the path is active and passes it, and `f(G ∪ e) = r ⊕ 1 ≠ o*`.
- **If `HP` holds,** then `f(G) ≠ f(G ∪ e)`, so `AC` holds on this instance. The new copies pass a difference
  unconditionally, like Theorem 2's `X := T_{C−1}`, and a deleted copy leaves its temp at its initial value, which is
  the same in both runs. So Theorem 2's trace-back argument applies unchanged, and the formula is satisfiable.

*Tractability.* Theorem 1's pipelines take any target that the representation can hold. For a one-cell observer,
`Diff_HP = {(a, b) : obs(a) = o*, obs(b) ≠ o*}` is a union of width-2 cylinders, and over GF(2) its indicator
`(a_o + o* + 1)(b_o + o*)` has degree 2, within Theorem 1(ii)'s bound `2w(p−1) = 2`. `o*` costs one run. ∎

The same holds with the unary maps present, so Corollary 3's dichotomy holds verbatim for original HP.

**Updated HP** [open]. It also needs `f(G') = o*` for every `G' ⊆ G`, which puts it in Σ2. Theorem 7's instance does
not settle it. A `G'` that keeps a few steps of a gadget the witness deleted (for example a gate whose `X` copy was
deleted) can feed a non-neutral carrier into a later gate and change the kept run's outcome. Hardness would need
gadgets whose partial survival is harmless.

*What was tried (2026-12-01; leads, not results).* Call the kept run *blind* if `f(D) = o*` for every
`D ∌ e`. On a blind instance the AC2(b) condition holds for every `G' ⊆ G`, so updated HP, original HP and `AC`
coincide [proof here: one line]. Two ways to make the kept run blind were tried and both fail.
- *`e` last, writing the observer with a constant.* The kept run is blind, but updated HP becomes "some `G` makes
  `obs ≠ o*` in the run of the prefix", a deletion-reachability question with a one-cell target, which is in P for
  Boolean two-cell steps (Lemma K and the closure theorem, `W-NOTE.md`). Any hardness has to come from a kept run that
  is not blind.
- *Blind gadgets.* A deleted gate leaves its output cell at its value before the gate. If that cell carries the
  condition (Theorem 7's `Y`, the token route's `z`), a `G'` that deletes the gate shows the condition to the kept run,
  which is the failure described above. If it carries the token (the carrier in the gate's own position, as in the value
  construction of Theorem 9(c)), the kept run is blind for self-passing maps (`π(r) = r`), but the run without `e`
  can delete the gate and skip the check, and with an unbounded `G` every check is skipped.
A gate that is blind when partly kept and cannot be skipped in the run without `e` would settle hardness; none of the
two-step gates above is both, which suggests a gate of three or more steps or a different source problem
(for example one in Σ2, if updated HP is harder than NP).

## 5. Checks

| Script | Claims | Plants | Size, time |
|---|---|---|---|
| `ac_tractable_check.py` | T1, T2 (Theorem 1) | no-skip (T1 and T2 red) | 400 + 400 random instances; ~2 s |
| `ac_hardness_check.py` | H1 (Theorem 2) | output-on-X (174 of 174 unsatisfiable answer yes) | 192 maps x 6 CNFs; ~2 s |
| `hp_full_check.py` | F1 to F5 (Lemma 5, Theorem 6) | F1-unsorted, V-is-orig, orig-is-V | 3,000 random machines; 65,536 cube functions; ~10 s |
| `hp_hardness_check.py` | P1, P2 (Theorem 7, hardness); P3 reported (Theorem 2's instance without the copies) | output-on-X (P1 386, P2 469 wrong), no-Z (P1 302, P2 71 wrong) | 192 maps x 6 CNFs (967 satisfiable, 185 not); ~12 s |
| `hp_tractable_check.py` | Q1, Q2 (Theorem 7, tractable side) | no-skip (Q1 50, Q2 44 wrong) | 400 + 400 random instances; ~2 s |
| `dichotomy_d3_check.py` | R0 to R3 (Theorem 8 and its lemma) | onehot-p-only (R0), h-id (R3), no-skip (R1), no-h and output-on-carrier (R2) | all 3^9 coordinates at d = 3, 6,000 at d = 4; 300 histories; 160 maps x 3 CNFs; ~1 s |
| `ac_budget_check.py` | B1 to B4 (Theorem 9) | free-skip (B1, B2), one-copy, temp-inactive, non-self (B4) | 300 + 300 random instances; 192 maps; 350 reductions over 112 maps; ~35 s |
| `ac_budget_token_check.py` | B5 (Theorem 9(c′)) | single-merge, z-live (B5) | 192 maps, 400 reductions; ~5 min |

All exit 0 on this tree and `--self-test` exit 0. Python 3 standard library only. They catch errors on small instances.

## 6. Sources

- Halpern and Pearl, "Causes and explanations: a structural-model approach. Part I", BJPS 2005; Halpern, "A modification
  of the Halpern-Pearl definition of causality", IJCAI 2015; Eiter and Lukasiewicz 2002; Aleksandrowicz, Chockler,
  Halpern and Ivrii 2017. In `plan-refs.bib`. The table in section 4 follows the definitions as summarized in Halpern
  2015 and Aleksandrowicz et al. 2017; the definitions were not re-read in full for this note.
- `../paper/paper.tex` (Lemma K, the affine theorem, Theorem Bubble), `W-NOTE.md`, `STEP-3.3-PRECHECK.md`.
