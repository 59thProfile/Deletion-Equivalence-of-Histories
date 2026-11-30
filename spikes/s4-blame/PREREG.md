# S4 preregistration: blame

## Question

Given an event log and an outcome (one cell's final value), which events **caused** it? The usual answer is but-for:
remove one event and see whether the outcome changes. It misses overdetermined causes, where two events each would
have produced the outcome on its own. Actual cause by deletion (CAUSE-NOTE, section 1) counts an event `e` as a cause
iff some set `G` of other events exists such that deleting `G` leaves the outcome one way and deleting `G` plus `e`
leaves it another way:

    AC(H, e):  there is G ⊆ events \ {e} with obs(run(H \ G)) ≠ obs(run(H \ (G ∪ {e})))

The paper's results: AC is polynomial for unary steps and for affine steps over GF(2) (Theorem 1), and NP-complete for
Boolean two-cell steps with any non-affine map (Theorem 2).

## Model and methods

Log classes (RNG `random.Random("s4:" + class)`):
- `unary`: cells over values 0..2; each step has footprint 1 or 2 and each output reads at most one input (a random
  unary map, as in `ac_tractable_check.py`).
- `affine`: Boolean cells; each step is `x_S := A x_S + b` over GF(2), footprint 1 or 2.
- `andgate`: Boolean cells; steps are 50% unary Boolean (constant, copy, negated copy) and 50% gates `c := a AND b`
  or `c := a OR b`.

`s0` all zeros. The observer is cell 0. Methods:
- **BF, brute force:** all 2^(n−1) sets `G`. Only for n ≤ 14.
- **PF, pair frontier:** walk the log with the set of pairs (run without `e`, run with `e`) reached so far, deduplicated;
  exact for every class.
- **CYL, cylinder regression** (unary class) and **SPAN** (affine class): Theorem 1's algorithms.
- **BUT, but-for:** `obs(run(H \ {e})) ≠ obs(run(H))`.

## Part A: correctness and but-for misses

- For each class, 300 logs with 6 cells and n = 12 steps; every event of every log is tested (3600 questions per class).
- **O-A1:** PF = BF on every question; CYL = BF on every unary question; SPAN = BF on every affine question. Must hold.
- **O-A2, the headline:** among events that are actual causes (BF yes), the share but-for misses (BUT no), per class.
  BUT yes with BF no is impossible (G = ∅ is a witness); any such case is a bug.

## Part B: scaling

- Unary logs with N in {6, 9, 12} cells and n in {20, 40, 80} steps, 30 logs each, one event per log, the step at
  position n div 4. Time PF and CYL, with a per-question cap of 10
  seconds and a frontier cap of 2,000,000 pairs (a cap hit is reported as "capped", never as an answer).
- `andgate` logs at the same sizes for PF only, to show the frontier on the hard class.
- **Verdict.** **WIN** if O-A1 holds and at N = 12, n = 80, CYL answers every question within the cap and either PF is
  capped on at least 20% of questions or CYL's median time is at most a tenth of PF's. **KILL** if CYL's median time
  is above PF's at every size. Otherwise **MARGINAL**. O-A1 failure: **FAIL**.

## Blindness control

In part A every class must have at least 10% causes and at least 10% non-causes, and BUT must miss at least one cause
in at least one class for O-A2 to be reported as a finding rather than a zero.

## Plants (`--self-test`, 60 logs per class in part A)

| Plant | Defect | Must turn red |
|---|---|---|
| `CYL-noskip` | regression without the skip branch | CYL ≠ BF on some unary question |
| `PF-noskip` | the frontier drops the "event deleted" branch | PF ≠ BF on some question |
| `BF-with-e` | brute force lets `G` contain `e` | BF disagrees with PF on some question |

## Honest limits

Logs are random and small. The hard class is hard in the worst case; random instances may well be easy for PF, and if
so this spike says so. The cylinder and span algorithms are taken from `ac_tractable_check.py` in the D+T repository
(research lane, landed 889cc8df86) and copied here so this repository stands alone.

## Addendum 1 (2026-11-30, after the harness was written and before any run)

The plant `BF-with-e` cannot land: when `G` contains `e`, the two deleted sets `G` and `G ∪ {e}` are the same set, so
the extra contingencies never answer yes and brute force is unchanged. It stays in the self-test and is reported, and
it is expected to stay green. It is replaced, for the self-test verdict, by `BF-prefix-only`: brute force considers
only sets `G` of events before `e`. It must make BF disagree with PF on some question. Nothing else changes.
