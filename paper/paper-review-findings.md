# Referee findings on paper.tex (recommendation: MAJOR REVISION)

Saved verbatim as relayed by the coordinator. The referee's numbering differs from the paper's
global numbering; the mapping is: referee Lemma 5 = paper Lemma 6 (one-swap); referee Thm 11 =
paper Thm 14 (algorithm); referee Lemma 30 = paper Lemma 36 (NAF); referee Remark 22 = paper
Remark 24 (a+b mod 3); referee Table 3 = paper Table 2 (complexity map); referee §5.3 = the
barrier section.

- **F1 MAJOR:** Table 3 row 11, R1 and §5.3 say "Boolean affine maps + H" is open and that Lemma 30 (NAF) blocks the technique. False: Lemma 30 covers single-write maps only; 2,146/4,096 Boolean affine 3-cell maps fail to preserve NAF on 4 cells. Gadget: affine A(x0,x1,x2)=(0, x0⊕x2⊕1, x0⊕x1⊕x2⊕1); word: A on cells (2,3,4); "if c1=1 then c4:=0"; A on cells (4,0,3); target [c0=0]; AND face at x=(1,1,0,0,0), p=1,q=2 (on 4 cells closure saturates at 401 predicates, no AND face). Full Thm 29 reduction with a two-map variant: 30/30 random CNFs + 3/3 UNSAT correct; reversed-word plant 28/30 wrong. Fix: restrict row 11/R1 to single-write affine maps, add a hard row (affine multi-write + helpers coNP-complete), fix row 11 vs row 14 contradiction, revisit §8 "no statement was found false"; consider using this as the class-not-map illustration instead of Remark 22.
- **F2 minor:** Lemma 5 marked machine-checked, but lemmak.rs thm_swap covers Boolean ≤2-cell only and no Verus file has the budget; general unbudgeted case only by instantiation of bubble.rs. Fix markers (abstract, contribution 1) to match CLAIMS.md (MC unbudgeted / PP budget form).
- **F3 minor:** closure.rs uses spec_fn(int)->int (unboundedly many cells); finite-N form of (b) is a paper proof — say so.
- **F4:** in (c), N ≥ w+k−1 suffices.
- **F5:** Thm 11 should use each step's own footprint: W_{min(w,k_σ−1)}.
- **F6:** span dimension 2^{N−3} for a∧(b⊕c) not re-run — re-run it or mark it.
- **F7 MAJOR:** Fink–Yang bib conflates documents: "Formalizing plan justifications" is CSCSI-92 pp. 9–14 (Fink & Yang); Waterloo TR 1992-42 is Fink's single-author MMath thesis "Justified Plans and Ordered Hierarchies", which states checking whether a linear plan is perfectly justified is NP-hard. Reduction shape ("one operator whose precondition mentions every clause atom") unverified — don't assert it.
- **F8:** Olz–Bercher ICAPS 2019 pp. 310–319 verified; Thm 2 content is per the user's reading (say so precisely). Med–Chrpa ICAPS 32 (2022) verified; "conditional effects / multivalued variables" is per the user's reading, not their abstract.
- **F9:** SNW MFCS'93 LNCS 711 pp. 682–692 verified; their Def 3.1 is prefix-indexed independence; for "instance of", check SNW's consistency axioms (key: u ≡del u′ ⇒ I_u = I_{u′}).
- **F10:** FHS (ICALP 1978; Cornell TR 77-310) and BCW (IPL 10(2) 1980) verified. Remove "cited from memory" from the body; bib notes must be submission-standard (verify what you can online, otherwise neutral). "Bylander's hard rows need exponentially long plans" → "the PSPACE-hard rows".
- **F11:** abstract overstates mechanization (F2, F3).
- **F12 MAJOR (positioning):** replace "we claim no result as new" with a precise novelty statement (what is new to our knowledge after the stated searches, what is known). Add related work: conditional/state-dependent independence in partial-order reduction (Katz–Peled; Godefroid), coarser causal trace equivalences (arXiv 2208.12117 — verify). Give an explicit novelty argument for the plan-reduction corollary (likeliest prior-art spot).
- **F13:** time bound should also count d^{2k−1} initial targets and Cov-table construction.
- **F14:** artifact statement — provide proofs/scripts as an anonymised artifact (prepare a tarball of proofs+checks in the work dir); report compose.rs's own count 61−38−18=5.
- **F15:** "co-W[1]-hard parameterized by the bound"; align DISCREPANCIES.md numbering with paper.tex.

Referee context: re-verified all 7 Verus files (19, 10, 3, 38, 14, 18, 61; 0 escapes). Scripts in
scratchpad/paper-review/ (read-only).
