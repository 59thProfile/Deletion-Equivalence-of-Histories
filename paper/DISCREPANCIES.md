# DISCREPANCIES between the source spikes and this paper

Each entry: what a source says, what re-derivation found, and what the paper uses. "Spikes" = the RESULT.md files
under `scratchpad/spikes/`. Paths below are relative to `scratchpad/`.

**Numbering.** Theorem/lemma numbers below are those of the revised paper.tex (single global counter, checked against
paper.aux after the final build; identical in paper.pdf and paper.html). D1–D16 are from the first draft; their
paper references were updated (Lemma 36→37, Cor 37→38, Thm 38→39, Lemma 41→42 after Prop 36 was inserted).
D17–D23 were added in the revision after external review (see REVISION.md, findings F1–F15).

## D1. Reversible-circuit corollary (M14) is trivial, and its "Toffoli is hard" remark is wrong
- **Source (M14, Task 3):** by Lemma K, deciding whether a test vector detects *some* multiple missing-gate fault in a
  circuit of <=2-wire reversible gates is in P; "Toffoli (3 wires) is on the hard side of M8".
- **Re-derivation:** every reversible gate is a bijection. A nonempty fault set D changes the output on t iff some
  single gate i moves its as-run state s_i (g_i(s_i) != s_i): if so, deleting i alone changes the state there and the
  remaining gates are injective; if not, the fault-free trajectory is constant (= t) and every subsequence of gates
  also fixes t. So the question is O(n) for *any* reversible gate library, Toffoli included. Lemma K is not needed.
  Moreover M8's 3-cell hardness and M13's AND-witness theorem use non-reversible helper steps, so they say nothing
  about Toffoli-only circuits.
- **Paper:** Section 8.2, "Reversible circuits: a corrected corollary". The open question kept is the *escape* question
  (some nonempty fault set undetected), a whole-state target (R9).

## D2. "131 verified" (M15) counts two modules twice
- **Source (M15):** "131 verified" across polyk.rs (38), closure.rs (14), bubble.rs (18), compose.rs (61).
- **Re-derivation:** compose.rs declares `pub mod polyk; pub mod bubble;`, so its 61 includes 38 + 18. Re-running all
  files today gives the same per-file counts (rerun/verus.log). Distinct items, assuming additivity (not separated):
  38 + 14 + 18 + 5 = 75 for M15, and 107 with M10's 19 + 10 + 3.
- **Paper:** Section 9 reports per-file counts and 107 distinct, with the additivity caveat.

## D3. M8's recommended boundary statement is false as an "iff"
- **Source (M8, "Consequences"):** "under whole-state observation, ∼I is polynomial iff (domain 2 and footprint <= 2)
  or footprint 1".
- **Re-derivation:** M13's closure theorem (and our brute-force checks) give P for domain-3 two-cell W maps and Boolean
  three-cell W maps (e.g. a := a AND b AND c), so the "only if" fails for classes. M13 itself already says so; M8's
  statement is only right for the classes of *all* maps of a given (k, d).
- **Paper:** states the boundary via W and AND witnesses relative to the helpers (Corollary 33), not via (k, d).

## D4. M13's dichotomy needs "+H"; M13's residue is not XOR-only
- **Source (M13 §2):** "If every map in C satisfies W, P; if some map has an AND witness, coNP-complete", residue
  described as XOR-type.
- **Re-derivation / M16:** hardness requires the helpers to be in C (a := a + b mod 3 is P alone by the affine theorem,
  coNP-complete with helpers; our brute force 66/66). Multi-write maps with AND-witness-free coordinates can still be
  hard via AND faces of multi-step words.
- **Paper:** Corollary 33 is stated for C ⊇ H; Theorem 35 (AND face) generalises Theorem 29; Section 7 lists the
  residue.

## D5. AND-face macros (M16 §5): M16 gives evidence; the paper gives a proof of the criterion
- **Source (M16):** "these maps are coNP-complete (+H)" on the strength of found macros and 32/32 brute force; "an AND
  face in the backward closure of a 1-cell target is exactly an AND macro".
- **Re-derivation:** I wrote out the reduction (Theorem 35): replace the gate by a fresh copy of the word ω; the only
  property used is "a = v reachable at the end of the block iff the input corner is the on/on corner", which is the AND
  face of P_ω. This is a paper proof; the per-map certificates (the found macros) were not re-checked by me.
- **Paper:** Theorem 35 [paper proof]; per-map hardness marked [empirical] for the certificates.

## D6. Canon Lemma hypothesis (M7 vs M10)
- **Source (M7):** Canon Lemma stated for pair sets O_c without hypothesis.
- **M10 found / re-derivation:** false without "every O_c contains a diagonal pair" (two cells, O = {01,10}, parity).
  My proof uses the hypothesis in exactly one case (x = y). Real cells satisfy it (keep none of the cell's steps).
- **Paper:** Lemma 42 with the hypothesis and the counterexample.

## D7. Closure theorem: forms and what is machine-checked (M13 vs M15)
- **Source (M13 Lemma 1):** "Assume N >= s + k. D_s closed under ψ_f for every placement iff W at every |A| <= s".
- **M15 / re-derivation:** the "for every w" form needs no padding (take w = |A|); the fixed-w "only if" needs
  padding with N >= w + k and is paper-only. The "if" direction needs only W_{min(w,k-1)}; the MC version assumes full W.
  Also note k-1 <= w is needed for "W iff closure of D_w" at a single w.
- **Paper:** Theorem 13 parts (a) MC (with full W, unbounded cells), (b) MC (unbounded cells), (c) paper; finite-N
  forms paper (revision, F3). The padding bound in (c) is now N >= w+k-1 (D19).

## D8. Time bound vs term count (M13 / M15)
- **Source (M13 Theorem 2):** "decidable in O(n · M_s · c)" (reads as time).
- **Re-derivation:** the derivation counts generated cylinders; machine time adds dictionary costs (factor O(w)) and a
  one-time cover-table computation. The MC part (polyk/compose) is a count of terms only, for Boolean 2-cell steps.
  My bound for general (k, d) is O(n M_w (d+1)^k w) per query plus preprocessing; M13's c = (d+1)^k d^k folds the cover
  computation into each step, which is also a valid (looser) bound.
- **Paper:** Theorem 14 states both counts and time, marked paper; Remark 15 says what the MC bound counts.

## D9. Lemma K "at most |T| literals" — number of terms per regression
- **Source (M8):** term case analysis yields terms of size <= |T|; number of new terms not stated. polyk.rs proves
  |pre_dnf(d)| <= 4|d|.
- **Paper:** says "at most four terms" in the singleton case, consistent with polyk.rs. (The cover can contain [a=v], [a=1-v] and the two literals on b.)

## D10. Olz–Bercher and Med–Chrpa (M12/M14 vs the user's reading)
- **Source (M12):** "Olz & Bercher (ICAPS 2019; abstract) report that finding an executable subplan by removing k steps
  from a totally ordered plan is already known to be NP-complete" and M14's R-M14-1 (both papers unread; if either
  used <=2-variable Boolean operators with bounded goals it would contradict the CPS corollary).
- **User's reading (supplied in the brief):** Olz–Bercher Theorem 2 (p. 314) uses an action assigning all variables
  and a goal over all variables; their main problem is removal from partially ordered plans plus order repair.
  Med–Chrpa give incomplete polynomial redundancy elimination with conditional effects and multivalued variables, no
  2-cell Boolean restriction.
- **Paper:** cites exactly that reading; does not repeat M12's abstract-level claim about totally ordered k-removal
  NP-completeness (unverified), and says the CPS corollary is "not contradicted by those papers" on this reading only.

## D11. Bubble-lift query count
- **Source (M5):** "<= n²/2 legality checks"; **M15 MC:** "<= |H|² queries".
- **Re-derivation:** sum over recursion depth j of (n - j) = n(n-1)/2. Paper states n(n-1)/2 and notes the MC bound is n².

## D12. M5's claim that Theorem B2's completeness "needs z's letter ≠ y's letter" — consistent
- In the label model labels are distinct by definition, so the condition is automatic; M15 found distinct labels
  load-bearing (plant bb_p3). No conflict; the paper states distinct labels as a hypothesis.

## D13. Fink–Yang reduction wording (M12 vs M14) — superseded by D18
- First draft: repeated M12's description of the reduction ("one operator whose precondition mentions every clause
  atom") without having read it. The reviewer (F7) flagged it; it has been removed. See D18.

## D14. FHS 1978 strength
- **Source (M3A/M5):** FHS gives deterministic polynomial time for the two counterfactual OBDDs.
- Only the abstract was read by any source. The paper attributes the deterministic claim to "the abstract of" FHS and
  gives BCW (randomized) as the safe statement; it makes no exponent claim.

## D15. Budget membership in W[P]
- **Source (M10):** "guess-and-run gives only W[P]-style membership". Not written out anywhere. The paper says the
  W[P]-type upper bound is standard and not written out, and leaves W[1]-membership open.

## D16. Lemma N scope
- **Paper item:** Lemma 37 (NAF preservation), Corollary 38.
- **Source (M16):** Lemma N "tested-not-proven (over a model)" by exhaustive check + locality. I re-derived the locality argument
  (faces outside the footprint: union of two faces; NAF closed under union; restriction commutes with ψ_f) but did not
  re-run the 4-cell exhaustive check (3,340 predicates × 256 functions). Paper marks it
  "[paper proof + exhaustive check over all NAF predicates on 4 cells]" with the check attributed to the working notes.

## D17. Boolean affine maps with helpers were NOT open (first-draft error, found by review, F1)
- **First draft:** Table 2 row 11 and R1: "Boolean affine maps, +H — open — Lemma 36 [now 37] blocks the technique";
  Cor 37 [now 38] was read as covering affine maps.
- **Fact:** Lemma 37 covers single-write maps only. The reviewer's gadget A(x0,x1,x2) = (0, x0⊕x2⊕1, x0⊕x1⊕x2⊕1)
  with the word A·(if c1=1 then c4:=0)·A has an AND face on 5 cells; by Theorem 35, {A} ∪ H is coNP-complete.
  2,146 of 4,096 GF(2)-affine 3-cell maps break NAF on 4 cells, all multi-write.
- **Re-check:** AND face proved by hand (new Proposition 36); own code checks/affine_macro.py (90/90, plant 77/90
  wrong); reviewer's scripts re-run (review-rerun/*.log).
- **Paper:** Prop 36; row 11 restricted to single-write affine maps; new row 11a; row 14 made consistent; R1, Cor 38
  and the text after it corrected; Section 9 "What review found" records the error.

## D18. Fink–Yang bibliography conflated two documents (F7)
- **First draft:** one techreport entry "Formalizing Plan Justification", Waterloo 1992-42, Fink & Yang.
- **Fact (verified online):** Fink & Yang, "Formalizing plan justifications", CSCSI-92, pp. 9–14; Fink, "Justified Plans
  and Ordered Hierarchies", MMath thesis, Waterloo, TR CS-92-42. The thesis defines "perfectly justified" (no correct
  proper subplan) and states that checking it for a linear plan is NP-hard; the CSCSI abstract states that finding the
  best justification is NP-complete.
- **Paper:** two entries; only these statements are attributed; the reduction is not described.

## D19. Padding bound in Theorem 13(c) (F4)
- **First draft:** N >= w+k. **Revision:** N >= w+k-1 suffices since |A| >= 1 (the padding R needs N-k >= w-|A|).
  The reviewer's random test (re-run) shows w+k-2 fails for k=3, w=2 (9 of 400 maps).

## D20. Four-cell closure size for the affine gadget map
- Reviewer: closure on 4 cells saturates at 401 predicates. Our re-run of the same script (t_affone.py, 4 cells):
  saturates at 331 with no AND face (review-rerun/affone4.log). Both agree there is no AND face on 4 cells; the size
  difference is unresolved (possibly a different starting target set or script version). The paper reports both.
- **Settled 2026-11-26** (`spikes/open3/RESULT.md`, `tested-not-proven`). The difference comes from the letter set, not
  the targets: on 4 cells A with the helpers closes at 331, and A together with A2 (the second map of the reviewer's
  two-map variant) closes at 401, both with no AND face. Independent closure code reproduces both numbers exactly.
  The paper's §5.2 now says this (rebuilt 2026-11-26).

## D21. "Instance of" SNW generalized traces (F9)
- **First draft:** deletion-equivalence is "an instance of" SNW's generalized trace framework.
- **Re-derivation:** SNW Def 3.1 (read in the eprint) requires consistency, I-closure and coherence (i),(ii).
  Consistency, I-closure and (i) hold (proofs in Remark 9); (ii) fails (hand counterexample on 2 cells;
  checks/snw_axioms.py: 542 violations).
- **Paper:** "in the style of", with the axiom check (Remark 9).

## D22. Scope of the machine-checked one-swap lemma (F2)
- **First draft:** Lemma 6 marked [machine-checked] without qualification.
- **Fact:** lemmak.rs thm_swap covers Boolean <=2-cell steps without budget. General steps follow from bubble.rs thm_b2
  by a one-paragraph paper instantiation; the budget form is in no Verus file.
- **Paper:** marker "[machine-checked] without budget; [paper proof] with budget" and a paragraph after the proof.

## D23. Span dimension (F6)
- Source value 2^{N-3} (M16, one seed) re-run with own code (checks/span_dim.py): max over 3 seeds = 2^{N-3} for
  N = 6..12, 1,856 < 2^11 at N = 14. The paper now says "grows exponentially in our measurements", not "is
  exponential", and gives the numbers.

## Items re-checked and found consistent (no discrepancy)
All counts in Table 1 (W counts 16/16, 100/256, 218,804, 339/19,683, 114,921; non-W without AND witness 44/156 and
474/19,344), the Schaefer count 108/256, the B-width histogram 11,616/29,216/21,632/3,072 and the example
B = {(0,1,1)} — recomputed by independent code `paper/checks/counts.py` (output `paper/checks/counts.out`).
Mixed-magnitude counter counterexample — `paper/checks/counter.py`. All 7 Verus files green and all 30 plants red,
re-run today (`paper/rerun/`).
