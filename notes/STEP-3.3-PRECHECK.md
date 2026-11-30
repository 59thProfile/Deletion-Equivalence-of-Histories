# Plan step 3.3 pre-check: W does not survive the two-run product (NEGATIVE for the closure route)

Research note, 2026-11-28. Scope: tested-not-proven.

**Question.** Deciding whether step e is an actual cause ("some contingency G makes deleting e change the outcome")
runs two copies of the history in lockstep. Every label other than e is kept or skipped in both copies together, so it
acts on the doubled state as the product step f x f on 2k cells. If W(f) implied W(f x f), the closure algorithm of
`W-NOTE.md` would decide actual causation in polynomial time for W steps (the plan's conjecture in step 3.3).

**Result** (`python3 -I product_w.py`, under a second):
- Over all 256 Boolean two-cell maps f (every one is W by Lemma K), **W(f x f) holds for 36 and fails for 220**.
- The failure is real growth, not a one-off: for the first failing map, f(a,b) = (0, a AND b), the narrowest-cover
  regression of a width-2 target on random product histories reached width 3, 4, 5, 6 at lengths 2, 4, 8, 12 (5 cells
  per copy, 30 histories each) and 3, 4, 6, 7 at lengths 4, 8, 16, 24 (8 cells per copy, 10 histories each; the run
  stops a history at 4,000 cylinders, which can only lower these figures).
- W(f x f) holds exactly when every output coordinate of f depends on at most one input coordinate (36 maps).
- Self-test: the same counter on f padded with the identity on the copy (always W, by Lemma K) gives 256 of 256, and
  the product gives fewer, so the counter separates the two (`--self-test`, exit 0).

**What it means.** The conjecture that W survives the pair product is refuted in the form stated: the closure theorem does not carry
over to the lockstep product, already for Boolean two-cell steps. That does not make actual causation hard for these
steps. It says only that this route gives no polynomial bound. Two routes remain:
1. A hardness proof: look for an AND witness in the product (the failing maps include the AND map itself), in the
   style of the paper's AND-witness theorem, for "is e an actual cause" with Boolean two-cell steps.
2. The 36 maps whose product is W are exactly the maps in which every output coordinate depends on at most one input
   coordinate (copies, constants, negations, swaps; checked over all 256 by the same script). For histories of only
   such steps, the closure algorithm on the product does decide actual causation in polynomial time (W-NOTE Theorem 4(a)
   applied to the product steps, plus one plain preimage through e; paper-proof level, not yet written out).

The "undo this event" product (plan phase 6) is unaffected for its first question, "what would the state be without
e": that is one run with e deleted, which is plain replay or one regression. The "which step caused this" question is
the one this result puts in doubt.
