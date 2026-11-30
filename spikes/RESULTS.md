# Results: four spikes for the deletion math

Every spike was preregistered in commit `75feb6e`, before any spike code existed. Each result file records the commit
it ran on, and each spike's self-test turns red on its plants. Scope of every number: `tested-not-proven`. These are
random workloads I designed, at small sizes.

| Spike | Verdict as preregistered | One line |
|---|---|---|
| S1 merge check | **WIN** | Exact on all 8,000 merges. It safely accepts 11 to 35 points more merges than "these steps always commute" on 3 of 4 workloads. |
| S2 transaction backout | **FAIL** (part A), **KILL range** (part B) | The usual dependency cascade missed real changes in 0.8% of backouts, and flagged a median of 17 transactions where 1 changed. My fast multi-suspect method lost to brute force. |
| S3 spreadsheet undo | reported rates (no threshold) | Inverse-edit undo gives a wrong sheet in 85% of undos on a 6-cell sheet, and only when a later edit touched the same cell. |
| S4 blame | **WIN** | The polynomial algorithm answers in 63 ms where exact search times out. But-for misses 62 to 70% of real causes. |

## S1: merge check

Two replicas apply the same 5-step batch in different orders after a shared 6-step prefix. Question: do they agree
under every set of later undos? Results are from `s1-merge/results/s1.json` (commit `3e29056`). The percentages are
the share of merges each method accepts.

| Workload | Converge only (C) | Footprints (F) | Commute everywhere (G) | BUBBLE + reachability (D) | Brute force (B) | D − G |
|---|---|---|---|---|---|---|
| flags | 53.9 | 8.6 | 20.0 | 31.0 | 31.0 | **11.1** |
| counters | 57.2 | 24.7 | 48.8 | 50.2 | 50.2 | 1.4 |
| AND gates | 56.5 | 3.8 | 5.1 | 40.2 | 40.2 | **35.1** |
| uniform | 49.0 | 6.4 | 12.6 | 28.3 | 28.3 | **15.7** |

- **Exactness.** D equals brute force on every instance. The fast referee equals a naive 2^11 enumeration on 800 of 800
  checked. F, G and D made no false accepts.
- **Why "converge only" is not enough.** Merges whose final states agree, but which a later undo would split, are 7%
  (counters) to 23% (flags) of all merges. Those are C's false accepts.
- **Where it helps and where it doesn't.** The gain is large when steps conflict only on states the history never
  reaches: guarded writes behind flags that are off, and AND gates. It is small when the steps already commute
  everywhere (counters). The uniform mix is the closest to neutral, and still gains 15.7 points.
- **Repair hints.** When D rejects a merge, it names the conflicting pair and a set of undos that splits the replicas.
  That set is a verified witness in 4,997 of 5,008 rejections.
- **Limits.** D enumerates reachable states, so its cost on large state spaces is not tested here. At this size it
  used a median of 95 to 560 step applications against the referee's 226 to 1,296.

## S2: transaction backout

A bank-style log of 40 transactions; one or several earlier transactions are removed. Results are in
`s2-backout/results/` (commit `5ba5b55`; post hoc `93cf145`).

- **Part A, preregistered verdict FAIL.** The prereg required the cascade (built from the footprints each transaction
  actually had in the original run) to cover every transaction that really changes. It missed one in **8 of 1,000**
  backouts.
  - Cause, checked on all three recorded cases: removing the bad transaction lets a transfer that had been declined
    succeed. That transfer writes an account the cascade never marked, and a later transaction reading that account
    changes.
  - The prereg called such a miss a bug. It is a real unsoundness of cascades built from the run's own footprints.
- **The size gap.** The cascade flags a median of **17** later transactions, but only **1** actually changes. Only 7%
  of flagged transactions change, and in 26.5% of backouts the cascade flags some while nothing changes.
- **Post hoc, not preregistered.** A cascade built from static footprints (every cell a transaction might touch) never
  missed (0 of 1,000), at a median of 18 flagged. In 26.9% of backouts some later decision flips.
- **Part B, KILL range.** With 6 suspects, deciding which later transactions are unchanged under every choice of
  suspects removed:
  - My preregistered cone-projected method was slower than replaying all 64 subsets (median ratio 0.39).
  - The plain shared reachable-set walk was 3.96 times cheaper than brute force. That method was reported but was not
    the one with the threshold.
  - All methods agreed with brute force everywhere.
- **What this means.** The single-backout gain comes from having a deterministic replayable log, not from the
  theorems. The math's contribution here is the soundness point: a footprint cascade has to account for branches the
  original run did not take.

## S3: spreadsheet selective undo

Three users, 20 edits, 6 cells; one user undoes one of their own edits. Results are in `s3-sheet/results/s3.json`
(commit `5bd58f5`).

- Undoing by applying the inverse edit gives a different sheet from deletion in **85%** of undos. Re-derived: this
  happens in 94% of the undos where a later edit writes or copies the same cell, and 0% otherwise.
- Linear undo throws away **8.0** edits by other people on average.
- Deletion finds the undo conflict-free in **57%** of cases. Otherwise it names 1.9 later edits on average whose
  written value changes.
- **Interactive page:** `s3-sheet/page/index.html`, also published at
  https://claude.ai/artifact/8zXcZaWP7ftHEYX6CVmMUQ. `check_page.mjs` shows its logic equals `run.py` on 500
  sessions, and a planted sign error turns that check red.
- **Limits.** The rates come from the tiny sheet, where edits collide often. On a real sheet with hundreds of cells
  they would be much lower. This spike demonstrates the semantics, not the complexity results.

## S4: blame

An event `e` is an actual cause of the observed cell if some set of other events, once deleted, makes `e` decide the
outcome. Results are in `s4-blame/results/` (commit `77f605f`).

- **Part A, correctness.** 10,800 questions across unary, affine and AND-gate logs. The pair search, the cylinder
  regression and the span method equal brute force on every one.
- **But-for misses most causes.** Among real causes, but-for misses **62%** (unary), **62%** (affine) and **70%**
  (AND gates). Random logs overwrite a lot, so redundant causes are common; real logs will differ.
- **Part B, scaling, WIN.** For unary logs with 12 cells and 80 events, the cylinder regression answered all 30
  questions (median **63 ms**, at most 36 cylinders alive). The exact pair search hit its 10 s cap on all **30**.

| Unary logs | Pair search: median, capped of 30 | Cylinder regression: median, capped |
|---|---|---|
| 6 cells, 20 events | 4 ms, 0 | 11 ms, 0 |
| 6 cells, 80 events | 3.1 s, 2 | 119 ms, 0 |
| 9 cells, 80 events | 5.2 s, 27 | 70 ms, 0 |
| 12 cells, 40 events | 4.5 s, 4 | 23 ms, 0 |
| 12 cells, 80 events | all capped | 63 ms, 0 |

- **The cross-check thins out where the win is.** Where both methods finished they agreed (206 of 206). At 12 cells
  and 80 events the pair search never finished, so the cylinder answers there have no exact referee. They rest on part
  A's agreement at small size and on Theorem 1.
- **On the NP-hard AND-gate class**, random logs were mostly easy for the pair search: 9 of 30 capped at 12 cells and
  80 events, 0 at smaller sizes. Worst-case hardness did not show up as typical hardness here.

## What went wrong, or was changed after preregistration

- S2 part A's must-hold condition failed. The failure is reported as FAIL, not reinterpreted. The static-footprint
  cascade is a separate post hoc script.
- S4 addendum 1 (`2c1de98`, before any run): one preregistered plant could not land by construction. It stays in the
  self-test as an expected green, and a replacement plant was added.
- S3's first self-test crashed on a plant that also broke the baseline replay. It was fixed before any measured run.
- Two commits share the message "S1: merge check harness". The second only added `.gitignore`.

## Which product claims these support

- **Merge and sync** (S1): a merge check that is exact under later undos and accepts far more merges than commutation
  checks, on workloads with gated or conditional writes.
- **Blame and root cause** (S4): finding causes that but-for misses, with a polynomial algorithm for unary and affine
  event logs.
- **Undo** (S3) and **backout** (S2): the gains mostly come from deterministic replay. The math adds soundness
  warnings and the right definition of "affected".
