# S1 preregistration: merge check

## Question

Two replicas share a committed prefix `u`. Each then applies the same batch of steps, replica A in order `H1` and
replica B in order `H2`, a permutation of `H1`. Should the merge be accepted as **deletion-safe**: for every set of
steps later undone (deleted from `u` and from the batch alike), do both replicas end in the same state?

Formally, accept iff `u H1 ≡ u H2` from `s0` under whole-state observation: for every subset `X` of the steps,
`run(u H1 \ X, s0) = run(u H2 \ X, s0)`.

## Model

- State: 4 cells, each with values 0..3. `s0` is all zeros.
- Step kinds, with the footprints used by method F (R = read, W = written):

| Kind | Effect | R | W |
|---|---|---|---|
| `set c v` | c := v | {} | {c} |
| `inc c` | c := (c + 1) mod 4 | {c} | {c} |
| `max c v` | c := max(c, v) | {c} | {c} |
| `or c m` | c := c OR m (bitwise, m in 1..3) | {c} | {c} |
| `copy a b` | b := a | {a} | {b} |
| `gset g c v` | if g ≠ 0 then c := v | {g} | {c} |
| `aset g h c v` | if g ≠ 0 and h ≠ 0 then c := v | {g, h} | {c} |
| `ginc g k c` | if g = k then c := (c + 1) mod 4 | {g, c} | {c} |

  Cells in one step are distinct. Constants `v`, `k` are uniform in 0..3 (in 1..3 for `or`).
- Each instance: `u` has 6 steps, the batch has 5 steps, all with distinct labels, drawn from one mix. `H2` is a
  uniform random permutation of `H1`, redrawn while it equals `H1`.
- Mixes (kind: weight):
  - `flags`: set 30, gset 40, max 15, or 15.
  - `counters`: inc 40, max 20, or 20, set 20.
  - `andgates`: aset 40, set 20, inc 20, gset 20.
  - `uniform`: every kind 1.
- 2000 instances per mix. RNG: `random.Random("s1:" + mix)`, one stream per mix, drawn in the order prefix steps,
  batch steps, permutation.

## Methods

- **C, convergence only:** accept iff `run(u H1, s0) = run(u H2, s0)`. Not sound for deletion; reported to show why
  the stronger notion matters.
- **F, footprints:** accept iff every inverted pair (two batch steps in different relative order in `H1` and `H2`)
  is footprint-independent: `W1 ∩ (R2 ∪ W2) = ∅` and `W2 ∩ R1 = ∅`.
- **G, global commutation:** accept iff every inverted pair commutes on all 256 states.
- **D, BUBBLE with reachability:** bubble-sort `H2` into `H1` by adjacent swaps. For each swap of `y, z` with
  current left context `u w` (`w` the batch steps before the pair in the current word), compute the set of states
  reachable from `s0` by running any subsequence of `u w`, and require `y z` and `z y` to give the same state on
  every one of them. Accept iff every swap passes. By Theorem Bubble this is exact here (deterministic steps,
  whole-state observation, distinct labels).
- **B, referee (factored):** let `R` be the set of states reached from `s0` by subsequences of `u`. Accept iff for
  every `s ∈ R` and every subset `S` of the batch, `H1` and `H2` restricted to `S` give the same state from `s`. This
  is the definition with the deletion set split into its prefix part and its batch part.
- **Bn, referee (naive):** enumerate all 2^11 deletion sets and run both full words. Run on the first 200 instances
  of each mix. Must agree with B on every one.

## Outcomes

- **O1, soundness:** false accepts (method accepts, B rejects) for F, G and D. Must be 0. A false accept by D would
  contradict Theorem Bubble on these instances or show a bug; either way the spike reports FAIL.
- **O2, exactness:** D = B on every instance.
- **O3, gain:** acceptance rate of D minus that of G, in percentage points, per mix.
- **Verdict.** **WIN** if O1 and O2 hold and O3 ≥ 10 points on at least one mix. **KILL** if O3 < 2 points on every
  mix. Otherwise **MARGINAL**. If O1 or O2 fails: **FAIL**.
- Reported, no threshold: acceptance of C, F, G, D, B per mix; C's false accepts; the cost of D and B counted in
  step applications (median, 90th percentile, max); and for each rejection by D, the failing pair plus whether the
  candidate witness (keep the subsequence that reached the conflict state, plus `y` and `z`, delete everything else)
  really makes the two replicas differ.

## Blindness control

On every mix, B must accept at least 5% and reject at least 5% of instances. A mix that fails this is reported as
uninformative and does not count toward WIN or KILL.

## Plants (`--self-test`, 500 instances per mix)

| Plant | Defect | Must turn red |
|---|---|---|
| `F-noread` | F checks only `W1 ∩ W2` | F false accepts > 0 on some mix |
| `D-noclosure` | D uses only the one state the actual prefix reaches, not the subsequence closure | D ≠ B on some instance |
| `G-sample` | G checks 8 random states instead of all 256 | G false accepts > 0 on some mix |
| `B-noprefix` | B uses only the actual prefix state for `R` | B ≠ Bn on some instance |

## Honest limits, written before the run

The mixes are mine. In particular `flags` puts guarded writes behind cells that the prefix may never set, which is
exactly where D can beat G. A WIN means such workloads exist and D handles them exactly at small size. It says
nothing about how common they are in real systems, and D's reachability is explicit (it enumerates states), so its
cost at large state spaces is not tested here.
