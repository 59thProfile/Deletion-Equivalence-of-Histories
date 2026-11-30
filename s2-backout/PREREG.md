# S2 preregistration: transaction backout

## Question

A bank-style log of committed transactions is replayable and deterministic. One transaction (or several suspects) is
found bad and must be removed. Which later transactions **actually change**, compared with which ones a read/write
dependency cascade flags?

**Which part of this is the new math.** The single-suspect question is answered by one replay of the log without the
bad transaction. That is the value of a deterministic log, not of the theorems. The theorems enter in part B: with
several suspects and no decision yet on which are bad, "is this later transaction unchanged under every choice of
which suspects to remove" is a deletion question over 2^k subsets. Part B measures whether reachable-set search with
a cone projection answers it with less work than brute force.

## Model

- 5 accounts, balances 0..15. `s0`: every balance 8.
- Transaction kinds (weight). The dependency cascade uses the **actual** footprint in the original run (a declined
  transaction writes nothing), which is the stronger baseline:

| Kind | Weight | Effect | Decision | Actual R / W |
|---|---|---|---|---|
| `dep a k` (k in 1..3) | 30 | a := min(15, a + k) | ok | {a} / {a} |
| `wd a k` (k in 1..4) | 25 | if a ≥ k then a −= k | ok or declined | {a} / {a} if ok, {} if declined |
| `xfer a b k` (k in 1..4) | 25 | if a ≥ k then a −= k, b := min(15, b + k) | ok or declined | {a, b} / {a, b} if ok, {a} / {} if declined |
| `int a` | 10 | a := min(15, a + a div 4) | ok | {a} / {a} |
| `audit a` | 10 | none | flag if a < 5, else ok | {a} / {} |

- The **outcome** of a transaction is its decision plus the change it made to each cell it writes (new value minus
  old). A transaction "changes" when its outcome differs.
- Logs of 40 transactions. RNG `random.Random("s2:A")` for part A and `random.Random("s2:B")` for part B.

## Part A: one bad transaction

- 1000 logs. The bad transaction `T_k` has `k` uniform in positions 0..19.
- **Exact:** later `T_j` is affected iff its outcome differs between the original log and the log without `T_k`.
- **RW cascade:** tainted := W(T_k). For each later `T_j` in order, it is flagged iff (R_j ∪ W_j) meets tainted; if
  flagged, tainted ∪= W_j.
- **O-A1, soundness of the cascade:** exact ⊆ RW on every log. Must hold; a violation is a bug in one of them.
- **O-A2, reported:** median and mean sizes of the RW set and the exact set; the share of backouts where RW flags at
  least one transaction and exact finds none; the share of RW-flagged transactions that really change.

## Part B: several suspects

- 300 logs for each k in {4, 6}. The suspects are k distinct positions uniform in 0..19.
- Question per later non-suspect `T_j`: is its outcome the same for every subset of the suspects removed?
- **Brute:** replay all 2^k logs; cost = step applications.
- **M, reachable set:** walk the log once carrying the set of states reached by the subsets so far (a suspect maps
  the set to set ∪ step(set)); record each `T_j`'s outcomes over the set. Exact.
- **Mc, cone-projected:** for each `T_j`, the cone is the cells that can flow into `T_j`'s reads, by static
  footprints (every possible read and write of each step, regardless of branch), closed backwards from `T_j` to the
  start. Run M on states projected to the cone. Exact by construction, because a step that writes a cone cell reads
  only cone cells.
- **O-B1, exactness:** M and Mc agree with brute on every `T_j`. Must hold.
- **O-B2, cost:** median over logs of brute cost divided by Mc cost (all `T_j` of a log together, Mc counted per
  projected state per step).
- **Verdict.** **WIN** if O-A1 and O-B1 hold and O-B2 ≥ 2 at k = 6. **KILL** if O-B2 < 1.2 at k = 6. Otherwise
  **MARGINAL**. Any exactness failure: **FAIL**. M's cost ratio is reported too.

## Blindness control

In part A the exact set must be non-empty on at least 10% and empty on at least 10% of backouts. In part B at least
5% of `T_j` must be non-robust and at least 5% robust.

## Plants (`--self-test`, 200 logs per part)

| Plant | Defect | Must turn red |
|---|---|---|
| `RW-nontransitive` | the cascade never adds W_j to tainted | O-A1 violated on some log |
| `Mc-directcone` | the cone is only `T_j`'s own read cells, not closed backwards | Mc disagrees with brute on some `T_j` |
| `exact-decision-only` | exact compares decisions only, not deltas | exact set differs from the correct one on some log |

## Honest limits

The workload is mine and small. A part A ratio is a property of this workload, not of real banks. Oracle's actual
backout (`DBMS_FLASHBACK.TRANSACTION_BACKOUT`) works on row-level dependencies with its own cascade options; the
cascade here is a model of that style, not Oracle itself.
