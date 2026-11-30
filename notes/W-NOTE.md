# Criterion W and Lemma K: a self-contained note

Research note, 2026-11-28. Written from `../paper/paper.tex` (sections 2 and 3) so it
can be read without the paper. It adds one statement that is not in the paper, the relative closure theorem (section 4),
for models whose states are not a full product of cell domains, such as a model learned from observed runs.

Every proof step below is meant to be checked by a reader with no other source. The finite claims are also checked by
`w_note_check.py` (section 6). Each statement carries its status:
- **[machine-checked over a model]**: proved in Verus over an abstract model. The files are `../spikes/M15/closure.rs`,
  `bubble.rs` and `../spikes/M10/lemmak.rs`, and the link from model to definitions is by reading. The repo tag is
  `tested-not-proven`, as `../../handoff/research.md` ("Scope tags on main") explains.
- **[paper proof]**: a proof written here and in the paper, checked by reading.
- **[checked]**: a finite claim verified by `w_note_check.py`, exhaustively or on a sample as stated.

## 1. Setting

**Cells and states.** Fix cells `1..N`. Cell `c` takes values in a finite set `D_c` with at least two values. A
*state* `s` assigns every cell a value.

**Steps.** A *step* `σ = (S, f)` has a *footprint* `S = (c_1, ..., c_k)` of distinct cells and a *local map*
`f : D_{c_1} × ... × D_{c_k} → D_{c_1} × ... × D_{c_k}`. It acts by `σ(s)_{c_j} = f(s_S)_j` and leaves every other cell
unchanged. Here `s_S` is the restriction of `s` to `S`, in footprint order.

**Histories and deletion.** A *history* is a sequence of distinct labels, each carrying a step. For a set `K` of kept
labels, `run(u, K, s)` applies the steps of `u` whose labels are in `K`, in order, starting at `s`. Two orders `H1, H2`
of the same labels are *deletion-equivalent* if `run(H1, K, s0) = run(H2, K, s0)` for every `K`.

**Reachability under deletion.** `Reach(s, u, P)` holds if `run(u, K, s) ∈ P` for some `K`.

**Cylinders.** A *cylinder* `π` is a partial assignment of values to cells. Its *width* `|π|` is the number of cells it
fixes, and `[π]` is the set of states agreeing with it. A predicate `P` (a set of states) is in `D_w` if every
`s ∈ P` lies in some `[π] ⊆ P` with `|π| ≤ w`. Such a `π` is a *certificate* for `s` in `P`. Equivalently, `P` is a
union of cylinders of width at most `w`.

**Regression.** `ψ_σ(P) = P ∪ σ⁻¹(P)`. This is the set of states from which skipping `σ` or applying it lands in `P`.

**Lemma 1 (regression computes reachability)** [paper proof]. For `u = ℓ_1 ... ℓ_n`, let `R_{n+1} = P` and
`R_i = ψ_{σ_{ℓ_i}}(R_{i+1})`. Then `Reach(s, u, P)` holds iff `s ∈ R_1`.
*Proof.* By induction on `n − i`, `R_i` is the set of states from which some subsequence of `ℓ_i ... ℓ_n` reaches `P`.
A subsequence either omits `ℓ_i`, so the state stays in `R_{i+1}`, or begins with `ℓ_i`, so `σ_{ℓ_i}(s) ∈ R_{i+1}`.
That is `ψ`. ∎

## 2. Criterion W

**Definition.** For `f` on `k` cells, a set `A` of positions and values `α` on `A`, let
`Q_{f,A,α} = { x : x_A = α or f(x)_A = α }`.
`f` satisfies **W** if, for every `A` with `0 < |A| < k` and every `α`, `Q_{f,A,α}` is a union of local cylinders of
width at most `|A|`. Local cylinders fix positions of the footprint only. For `A = ∅` the condition is trivial, since
`Q` is everything. For `A = [k]` it is also trivial, since `Q` is a union of points and a point has width `k = |A|`.

**Reading.** Ask "did the cells in `A` hold `α` before this step, or will they after?". W says this question can
always be certified by fixing no more cells than `A` has. A step is not W when it creates a conjunction: deciding
whether the step writes `α` needs more input cells than the target fixes.

**Example (not W)** [paper proof]. On three Boolean cells let `f(a, b, c) = (a ∨ (b ∧ c), b, c)`. Take `A = {a}` and
`α = 1`. Then `Q = [a=1] ∪ [b=1, c=1]`. The point `(0, 1, 1)` is in `Q`. Each width-1 cylinder containing it leaves
`Q`: `[a=0]` contains `(0,0,0)`, `[b=1]` contains `(0,1,0)`, and `[c=1]` contains `(0,0,1)`. So W fails. This is the
"AND witness" behind the paper's hardness theorems.

## 3. The closure theorem

**Lemma 2 (one cylinder)** [paper proof]. Let `σ = (S, f)` and let `π` be a cylinder. Split `π = ρ ∪ λ`, where `λ` is
the part on cells of `S`. Let `L` be its positions in `S` and `α` its values. If `L = ∅` then `ψ_σ([π]) = [π]`.
Otherwise `ψ_σ([π]) = [ρ] ∩ { s : s_S ∈ Q_{f,L,α} }`.
*Proof.* If `L = ∅`, `σ` changes no cell of `π`, so `σ(s) ∈ [π]` iff `s ∈ [π]`. Otherwise both `s ∈ [π]` and
`σ(s) ∈ [π]` force `s ∈ [ρ]`, because `σ` changes no cell outside `S`. Given `s ∈ [ρ]`, `s ∈ [π]` iff `(s_S)_L = α`,
and `σ(s) ∈ [π]` iff `f(s_S)_L = α`. ∎

**Lemma 3 (cylinder regression is exact for every map)** [paper proof; checked as R1 in its relative form]. Cover
each `Q_{f,L,α}` by any local cylinders contained in it. The points of `Q` always suffice. Replace each `π` by the
cylinders `ρ ∪ τ`, for `τ` in the cover. The union is exactly `ψ_σ([π])`, by Lemma 2 and distributivity of `ψ` over
union. Applied backwards along `u`, by Lemma 1, this decides `Reach` exactly. **W is not needed for correctness; it is
needed only to keep the cylinders narrow.**

**Theorem 4 (closure).** Let `σ = (S, f)` with `|S| = k`.
- (a) If `f` satisfies W, then `ψ_σ(D_w) ⊆ D_w` for every `w`. [machine-checked over a model with unboundedly many
  cells; paper proof for finite N; checked as C1 and C2]
- (b) If `ψ_σ(D_w) ⊆ D_w` for every `w`, then `f` satisfies W. [machine-checked over a model; paper proof]
- (c) If `N ≥ w + k − 1` and `ψ_σ(D_w) ⊆ D_w`, then `f` satisfies W restricted to `|A| ≤ min(w, k−1)`. [paper proof;
  the padding is checked by the C2-no-pad plant]

*Proof of (a).* Let `P ∈ D_w` and `s ∈ ψ_σ(P)`.
1. If `s ∈ P`, its certificate in `P` also works in `ψ_σ(P) ⊇ P`.
2. Otherwise `t = σ(s) ∈ P`. Take a certificate `π` for `t` in `P` with `|π| ≤ w`, and split it as in Lemma 2 into
   `ρ, L, α`.
3. `s` agrees with `ρ`, since `σ` fixes cells outside `S`. And `f(s_S)_L = α`, so `s_S ∈ Q_{f,L,α}`.
4. Choose a local `τ ∋ s_S` with `[τ] ⊆ Q_{f,L,α}` and `|τ| ≤ |L|`. If `L = ∅`, take `τ = ∅`. If `L = [k]`, take
   `τ = s_S`. Otherwise `0 < |L| < k`, and W gives `τ`.
5. Lift `τ` to the cells of `S`. The cylinder `ρ ∪ τ` contains `s`, has width `≤ |ρ| + |L| = |π| ≤ w`, and lies in
   `ψ_σ(P)` by Lemma 2, since `[ρ ∪ τ] ⊆ ψ_σ([π]) ⊆ ψ_σ(P)`. ∎

*Proof of (b).* Suppose W fails at some `A`, `α` and a point `x ∈ Q_{f,A,α}` with no local certificate of width
`≤ |A|`.
1. Let `P = [α on the cells of S at positions A]`. Then `P ∈ D_{|A|}`.
2. Take any state `x̂` with `x̂_S = x`. Then `x̂ ∈ ψ_σ(P)`, by Lemma 2.
3. Suppose a cylinder `π` with `|π| ≤ |A|` certified `x̂` in `ψ_σ(P)`. Its restriction `τ` to `S` contains `x` and has
   width `≤ |A|`. Every `y ⊇ τ` gives a state, `x̂` outside `S` and `y` on `S`, that lies in `[π] ⊆ ψ_σ(P)`. So
   `y ∈ Q_{f,A,α}` by Lemma 2, and `τ` certifies `x` in `Q` with width `≤ |A|`. That contradicts the choice of `x`.
   ∎

*Proof of (c).* As in (b), with `|A| ≤ min(w, k−1)`, but pad `P` with a cylinder `R` of width `w − |A|` on cells
outside `S`. That needs `N − k ≥ w − |A|`, which follows from `N ≥ w + k − 1` and `|A| ≥ 1`.
1. Take `x̂ ∈ R`. Then `ψ_σ(P) = R ∩ ψ_σ([α̂])`, because `σ` fixes the cells of `R`.
2. Any certificate of `x̂` must fix every cell of `R`. Otherwise, changing that cell (possible, as `|D_c| ≥ 2`) leaves
   `R` while staying in the cylinder.
3. Its part on `S` needs width `> |A|`, by step 3 of (b). In total, the width is `> w`. ∎

The paper records that `N ≥ w + k − 1` cannot be lowered to `w + k − 2` in general. For `k = 3` and `w = 2`, 9 of 400
random maps have `D_2` closed at `N = 3` although W fails (empirical).

## 4. The relative closure theorem (new here; the binding for a learned model)

A learned model knows a map only on the inputs it has seen. It also checks certificates only
against the points it has seen: `isW` and `regress` in `tools/paas-canvas/ios-adapter/explore-w.mjs` test `[τ] ⊆ Q`
against the universe `U` of seen projections. Section 3 is about full products. This section states what holds
instead.

**Setting.** Fix `s0` and a set of states `Σ` with `s0 ∈ Σ`. For each step `σ = (S, f)`, let `U_S` be a set of points
of the footprint on which `f` is given.

- **H1 (closed).** Every step maps `Σ` into `Σ`.
- **H2 (covered).** For every step, `{ s_S : s ∈ Σ } ⊆ U_S`. For the one-swap target `B(y,z)`, the same holds for
  `S_y ∪ S_z`.
- **H3 (faithful).** On `Σ`, each step acts as its table says.

Under H1, every run of every subsequence from `s0` stays in `Σ`. The smallest such `Σ` is the set of states reachable
from `s0` by deletions.

**Relative notions.** A local cylinder `τ` *certifies `x` in `Q` relative to `U`* if `x ∈ [τ]` and `[τ] ∩ U ⊆ Q`. `f`
is **W relative to U** if, for every `0 < |A| < k` and every `α`, every `x ∈ Q ∩ U` has a relative certificate of
width `≤ |A|`. Here `Q` is restricted to `U`, and `f` is evaluated only on `U`. Let `ψ^Σ_σ(P) = { s ∈ Σ : s ∈ P or
σ(s) ∈ P }`.

**Theorem 5 (relative closure)** [paper proof, this note; checked as R1 and R2 on random instances]. Assume H1 to H3.
- (i) Exactness. For any cylinder `π`, replacing `π` by `ρ ∪ τ`, for `τ` ranging over relative covers of
  `Q_{f,L,α} ∩ U_S`, gives a set of cylinders whose union meets `Σ` exactly in `ψ^Σ_σ([π])`. This holds for every
  map, W or not.
- (ii) Width. If `f` is W relative to `U_S`, and each `τ` is chosen of width `≤ |L|` (the narrowest relative
  certificate), then every new cylinder has width `≤ |π|`.

*Proof.*
1. ⊇. Let `s ∈ Σ`, with `s ∈ [π]` or `σ(s) ∈ [π]`. By Lemma 2, `s ∈ [ρ]` and `s_S ∈ Q`. By H2, `s_S ∈ U_S`, so some
   cover cylinder `τ` of `Q ∩ U_S` contains `s_S`, and `s ∈ [ρ ∪ τ]`.
2. ⊆. Let `z ∈ Σ ∩ [ρ ∪ τ]`. By H2, `z_S ∈ U_S`, and `z_S ∈ [τ]`, so `z_S ∈ Q`, because `τ` certifies relative to
   `U_S`.
   - If `(z_S)_L = α`, then `z ∈ [π]`.
   - Otherwise `f(z_S)_L = α`, so `σ(z) ∈ [π]`. By H3 the table is the true step, and by H1 `σ(z) ∈ Σ`.

   Either way, `z ∈ ψ^Σ_σ([π])`.
3. Width. `|ρ ∪ τ| ≤ |ρ| + |L| = |π|`. ∎

**Corollary 6 (what C3 can predict)** [paper proof; checked as R2, with R3 as its control]. Under H1 to H3, take a
one-swap query `Reach(s0, u, B(y,z))`. Start from the full assignments, on the cells of `S_y ∪ S_z`, of the points of
`U` in `B(y,z)`.
1. The regression along `u` answers the query exactly on `Σ`. This holds for every map, by Theorem 5(i) and Lemma 1.
2. If every step of `u` is W relative to its universe, no cylinder at any stage is wider than `|S_y ∪ S_z|`, which is
   at most `2k − 1` for footprints of size `≤ k`. By Theorem 5(ii), the width never exceeds the widest starting
   cylinder.
3. The bound can fail as soon as one step of `u` is not W. R3 finds such instances.

By Theorem Bubble (section 5), deletion-equivalence of two orders is at most `n(n−1)/2` such queries.

## 5. Swaps and the bubble lift (stated, with proof sketches; full proofs in the paper section 2)

Let `B(y,z) = { s : σ_z(σ_y(s)) ≠ σ_y(σ_z(s)) }`. It depends only on the cells of `S_y ∪ S_z`, and it is empty when the
footprints are disjoint.

**Lemma 7 (one swap)** [machine-checked over a model for Boolean two-cell steps; follows from Theorem 8 in general].
`u y z v` and `u z y v` are deletion-equivalent iff `¬Reach(s0, u, B(y,z))`.
*Sketch.*
- If `y` or `z` is deleted, the two kept sequences are equal.
- Otherwise both runs reach the same state `s` after `u|K`, and they agree after the pair iff `s ∉ B`. Equal states
  stay equal under `v|K`.
- Conversely, a reachable `s ∈ B`, with all of `v` deleted, separates the two orders. ∎

**Theorem 8 (bubble lift)** [machine-checked over a model, any deterministic steps and state set]. Take the last label
`y` of `H2`, bubble it to the end of `H1` past `b_1, ..., b_r`, and ask `Reach(s0, prefix, B(y, b_t))` at each swap.
Accept iff no query holds and the recursion on `H2` without `y` accepts. This decides deletion-equivalence with at
most `n(n−1)/2` queries. Distinct labels are needed. The proof is in the paper, section 2.3. Its completeness step
compares the tests `K' ∪ {y, b_t}` and `K' ∪ {b_t}` on both orders.

## 6. Lemma K: every Boolean two-cell map satisfies W

**Lemma K** [machine-checked over a model (`lemmak.rs`); checked exhaustively as K1, all 256 maps]. If both cells are
two-valued, every `f : {0,1}² → {0,1}²` satisfies W.
*Proof.*
1. With `k = 2`, the only proper non-empty `A` are singletons. Take `A = {a}`, with `b` the other cell, and a value
   `v`. Then `Q = { x : x_a = v or f_a(x) = v }`. Let `x ∈ Q`. There are three cases:
   - If `x_a = v`, the cylinder `[a=v]` contains `x` and lies in `Q`.
   - Otherwise `x_a = 1 − v`. This is the **pin**: with two values, "not v" fixes the value. Let
     `g(t) = f_a(1−v, t)`, so `g(x_b) = v`. If `g` is constant `v`, then `[a = 1−v]` lies in `Q`.
   - Otherwise `g` is not constant, and `[b = x_b]` lies in `Q`. Take any `z` with `z_b = x_b`. Either `z_a = v`, or
     `z_a = 1−v` and then `f_a(z) = g(x_b) = v`.
2. In every case the certificate has width 1 = `|A|`. ∎

`w_note_check.py` K1 follows this case split literally on all 256 maps and both choices of `a`. The plant
`K1-drop-first-case`, which skips the first case, must turn it red.

**Where the hypotheses are used.**
- Two values per cell (the pin). With three values, `x_a ≠ v` leaves two possibilities, and the certificate may need
  both cells. K2 finds ternary two-cell maps that fail W (in a random sample of 3,000, all fail), for example the map
  printed by the check.
- Two cells. With a third cell, `g` becomes a function of two cells and can be an AND (section 2's example).

**Corollary 9** [paper proof for the running time; machine-checked as term counts]. For Boolean steps of footprint at
most 2, deletion-equivalence is decidable in `O(n³ N³)`. The reason: `B(y,z)` has width `≤ 3`, and by Theorem 4(a) and
Lemma K every regressed predicate stays a union of at most `(2N+1)³` cylinders of width `≤ 3`. Width 3 is needed: over
all 65,536 pairs with `y` on cells `(1,2)` and `z` on `(2,3)`, the widest certificate in `B` is 0, 1, 2, 3 for 11,616,
29,216, 21,632 and 3,072 pairs. This is checked exhaustively as B.

## 7. Checks

`python3 -I notes/w_note_check.py` runs K1, K2, C1, C2, B, R1, R2 and R3, about
6 seconds. `--self-test` applies seven plants, and each must turn exactly its own claims red:

| Plant | Claim turned red | What the plant does |
|---|---|---|
| K1-drop-first-case | K1 | Lemma K's case split without the `x_a = v` case |
| W-off-by-one | K2 | W checked with width `|A| + 1` allowed |
| psi-no-skip | C1 | regression without the skip branch |
| B-drop-point | B | one point removed from every `B(y,z)` |
| R-universe-short | R1 | one reachable projection dropped from `U` (H2 violated) |
| R-widest-cover | R2 | the widest certificate chosen instead of the narrowest |
| C2-no-pad | C2 | the witness of Theorem 4(c) without its padding |

Sizes:
- K1, C1 and B are exhaustive over the stated sets.
- C2 samples 150 Boolean three-cell maps (32 of them W) with 60 random `D_2` predicates each, at `N = 4`.
- R1 to R3 sample 600 (R3: 1,500) random instances with `N` in {3, 4}, domains of 2 or 3 values, 3 to 5 two-cell
  steps, `Σ` the reachable set and `U` its projections.

These catch errors on small instances only.

## 8. Open conjectures and questions

Numbered as in the paper's open problems where they are the same.

1. **Relative completeness.** Theorem 4(b) has no relative form here. Is "the relative regression stays narrow for
   every `P`" equivalent to "W relative to `U`" when `Σ` is the reachable set? The padding argument of (c) needs free
   cells outside `S`, which `Σ` may not have. Conjecture: false in general, true when `Σ` is a product on the cells
   outside `S`.
2. **Learned-model W rate.** Spike B4 found 81 to 98% of classified writes W-shaped in source code. Does the same
   fraction hold for maps learned from walks? It may be lower, because learned cells have more than two seen values.
3. **Pair product.** Does W survive the product of two runs, the construction needed to decide
   "is `e` an actual cause"? First test: exhaustive over the 65,536 ordered pairs of Boolean two-cell maps on 4 cells.
4. **R1 (paper).** Single-write Boolean residue maps such as `a := a ∧ (b ⊕ c)`. The paper's NAF lemma shows its
   hardness technique cannot reach them.
5. **R2, R3 (paper).** Multi-write maps, and maps failing W only at `|A| = 2`: exact tests are unknown.
6. **R4 = R-M7-1 (2OR), R5 = R-M7-2 (conjunctive observers), R6 (W[1]-membership of the budgeted complement).** See
   the paper's section 7.
7. **Lemma K beyond Boolean.** Which ternary two-cell maps satisfy W? K2's sample suggests few. A full count of all
   `9^9` ternary maps up to symmetry is feasible with the M13 classifier and has not been run.

## 9. Sources

- `../paper/paper.tex`: Definition W, Theorem Closure, Theorem Polynomial algorithm, Lemma K, Proposition B, the
  one-swap lemma and Theorem Bubble (sections 2 and 3).
- `../artifact/verus/closure.rs`, `../artifact/verus/bubble.rs`, `../artifact/verus/lemmak.rs`: the Verus models.
