# S3 preregistration: spreadsheet selective undo

## Question

Three people edit one sheet. One of them wants to undo one of their own earlier edits, without throwing away what the
others did since. What should the sheet look like afterwards, and which later edits does the undo disturb?

**Which part of this is the new math.** The answer this spike uses is the deletion semantics: the sheet after undoing
`e` is the sheet you get by replaying the history without `e`. The later edits whose own effect changes are the
conflicts. That is the definition the paper studies, computed here by replay. This spike tests the semantics against
what editors do today, and demonstrates it on an interactive page; it does not test the paper's complexity results.

## Model

- 6 numeric cells, A to F, start values 10, 20, 30, 40, 50, 60. Values are plain integers.
- Edit kinds (weight): `set c v` (v in 0..99) 40; `add c k` (k in −10..10, not 0) 35; `paste a b` (b := a, "copy a
  value into b") 25.
- Sessions of 20 edits. Each edit's author is uniform among the 3 users. RNG `random.Random("s3")`.
- Per session, one undo: the undoing user is the author of a uniformly chosen edit `e` in positions 0..14.
- The **effect** of an edit is the value it writes to its target cell.

## Policies

- **L, linear undo:** return to the state just before `e`, dropping every later edit.
- **N, inverse edit** (the common per-user undo): applied to the current sheet. `set` restores the target's value from
  just before `e`; `add c k` adds −k; `paste` restores the target's value from just before `e`.
- **X, deletion:** replay the session without `e`. Conflicts = later edits whose effect differs between the session
  with and without `e`.

## Outcomes (2000 sessions)

- **O1, sanity:** X computed by the spike equals a second, independent replay written separately. Must hold.
- **O2, reported:** the share of undos where N's sheet differs from X's sheet; the mean number of other users' edits L
  drops; the share of undos X finds conflict-free; the mean number of conflicts when there are some; the share where
  N's sheet equals X's but X reports conflicts (N looks right but other edits' effects changed, which only matters
  when one of them is undone later).
- No win or kill threshold. This spike is a demonstration with reported rates.

## Interactive page

A single HTML page with a seeded random session (re-rollable), the history list coloured by user, an "undo" button on
each edit, and the three resulting sheets side by side, with cells that differ from X marked and the conflicting later
edits highlighted. Its replay logic is the same algorithm as the spike, re-implemented in JavaScript; a check runs 500
sessions through both and requires identical results.

## Plants (`--self-test`)

| Plant | Defect | Must turn red |
|---|---|---|
| `X-skip-later` | X replays only up to `e`, ignoring later edits | O1 fails |
| `N-is-X` | the N policy is replaced by X | the reported N-wrong share drops to 0 (the self-test requires it to be > 0 normally, and 0 under the plant) |

## Honest limits

Real spreadsheets have live formulas, types and structure edits (insert row), and their undo behaviour differs by
product. The N policy is a model of inverse-edit undo, not a measurement of any product.
