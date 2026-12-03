# REVISION: response to the referee report (MAJOR REVISION)

The findings are saved verbatim in `paper-review-findings.md`. The referee's numbers differ from the paper's global
numbering. In the **revised** paper: referee Lemma 5 = Lemma 6; Thm 11 = Theorem 14; Lemma 30 = Lemma 37 (first draft
36); Remark 22 = Remark 24; Table 3 = Table 2; §5.3 = §5.3 (barrier). One item was inserted (Proposition 36), so
first-draft numbers from 36 on are shifted by one. The first draft is kept in `v1/` for comparison.

Build: `latexmk -pdf` clean (no undefined references or citations; one 1.02pt overfull box in Table 2, as in v1),
**28 pages** (v1: 25). `pandoc ... --citeproc` → paper.html, 38 bibliography entries, same numbering as the PDF.

| # | Finding | Change (or rebuttal) | Re-check |
|---|---|---|---|
| F1 MAJOR | Boolean affine + H is not open; Lemma 30 covers single-write maps only | **Accepted; the first draft was wrong.** New Proposition 36 (§5.2): the referee's map A is GF(2)-affine (P alone, Thm 23), no GF(2)-affine coordinate can have an AND witness (one-line parity proof), and {A} ∪ H is coNP-complete via Thm 35, with the AND face of A·(if c1=1 then c4:=0)·A **proved by hand**. Table 2: row 11 restricted to single-write affine maps (still open, still blocked); new row 11a (A + H, coNP-complete); row 14 reworded (+H, "affine or not", points to 11a) so rows 11/14 no longer conflict. R1 restricted to single-write affine. Cor 38 retitled "for single-write maps"; new paragraph "The barrier is about single writes, not about affinity" with the 2,146/4,096 count. Remark 24 now uses A as the Boolean class-not-map example alongside a+b mod 3. Abstract, contribution 3 and 6 updated. §9 new paragraph "What review found" replaces the bare "no statement was found false" (mechanization found none; review found this one). | Own code `checks/affine_macro.py` (single map A + helpers, not the two-map variant): affinity, no AND witness in any coordinate, corners = {x}; full Thm 29 chain over all kept sets, seeds 11/12/13: 90/90 correct (6 UNSAT) + 2 hand UNSAT formulas equivalent; reversed-word plant wrong 77/90. Referee scripts re-run (`review-rerun/`): affnaf 2,146/4,096 (all multi-write; single-write all preserve NAF); 5-cell AND face found; 4-cell saturates with no AND face at **331** predicates (referee: 401; unresolved, DISCREPANCIES D20); two-map chain 30/30 (4 UNSAT), UNSAT 5/5, reversed plant 29/30 wrong. |
| F2 minor | Lemma 5 [MC] overstated | Lemma 6 marker now "[machine-checked] without budget; [paper proof] with budget"; new paragraph after the proof: thm_swap covers Boolean ≤2-cell only; general steps via thm_b2 + a written one-step instantiation (BUBBLE on (uyzv, uzyv) issues exactly that query); no Verus file has the budget. Abstract and contribution 1 changed to match; §9 table row and "paper-only" list updated. CLAIMS.md row rewritten. | Read lemmak.rs and bubble.rs signatures (thm_swap over Boolean `State`/`Step`; thm_b2 generic in S). |
| F3 minor | closure.rs has unboundedly many cells | Thm 13 (a),(b) markers now "[paper proof]; [MC] ... unboundedly many cells"; new paragraph "On the machine-checked forms"; §9 table row says states = functions from all integers; finite-N forms in the paper-only list; abstract and contribution 2 changed. | `closure.rs`: `pub type State = spec_fn(int) -> int`. |
| F4 | N ≥ w+k−1 suffices in (c) | Accepted. Statement and "in particular" changed; proof now uses 1 ≤ \|A\| so N−k ≥ w−1 ≥ w−\|A\|. Added the observation that w+k−2 fails for k=3, w=2. | Referee's t_closure.py re-run: at k=3, w=2, closure ⇔ W1∧W2 on 400/400 maps for N=4,5; at N=3, 9 maps closed with W1 false; w=1 at N=3,4: closure ⇔ W1. |
| F5 | Thm 11 should use each step's own footprint | Accepted. Thm 14 hypothesis is now W_{min(w,k_σ−1)} with k_σ = \|S_σ\|; proof uses k_σ; consequence notes W is vacuous for k_σ = 1. | By reading: Thm 13(a) is per step. |
| F6 | span dimension 2^{N−3} not re-run | Re-run with new, independent code `checks/span_dim.py` (numpy GF(2) elimination; same design: n=4N random placements, width-3 AND target). Max over 3 seeds: 8, 32, 128, 512 for N=6..12 (= 2^{N−3}), 1,856 at N=14; affine control ≤ Σ_{i≤3}C(N,i) (42, 93, 176, 299, 470). Paper now gives these numbers, says "grows exponentially in our measurements", and states no lower-bound proof is claimed. | `checks/span_dim.out`. |
| F7 MAJOR | Fink–Yang bib conflates documents; reduction shape unverified | Accepted. Two entries: Fink & Yang, CSCSI-92, pp. 9–14; Fink, MMath thesis "Justified Plans and Ordered Hierarchies", Waterloo, TR CS-92-42. Text attributes only: CSCSI abstract — best justification NP-complete; thesis — definition of "perfectly justified" (no correct proper subplan) and the statement that checking it for a linear plan is NP-hard. The reduction-shape sentence ("one operator whose precondition mentions every clause atom") and "the footprint is unbounded in their instance" are removed; we say we have not read the proof. | Verified online: author pages (cs.cmu.edu/~eugene) and the Waterloo TR PDF (definition and NP-hardness sentences read in extraction). |
| F8 | Olz–Bercher / Med–Chrpa: say precisely what is per the user's reading | Text now says the Theorem 2 content (Olz–Bercher) and the conditional-effects/multivalued content (Med–Chrpa) are "from one author's reading of the full text, not from the abstract". Bib: full ICAPS 2019 (29th) and ICAPS 2022 (32nd) booktitles, titles verified on the AAAI OJS pages; pages as verified. | AAAI OJS pages for both titles. |
| F9 | SNW: add LNCS 711 pp. 682–692; check consistency axioms | Bib completed. **Partly rebutted, partly a new correction:** consistency (u ≡del u′ ⇒ I_u = I_u′) holds (CFS(u) = CFS(u′)), as do I-closure and coherence (i) (CFS(s) ⊆ CFS(sb)); but coherence (ii) **fails** — hand counterexample on 2 Boolean cells, now in Remark 9. So "instance of" is replaced by "in the style of ... not literally an instance" (abstract-level contribution 1, Remark 9, §8 traces paragraph). | Def 3.1 read in the SNW eprint; `checks/snw_axioms.py`: 542 violations of (ii) in 135,382 premise instances, 0 of (i); counterexample checked by hand. |
| F10 | remove "cited from memory"; neutral bib notes; Bylander wording | "(cited from memory)" removed; FHS now cited for the deterministic procedure without "according to the abstract"; "the PSPACE-hard rows". All provenance moved from printed `note` to an unprinted `checknote` field (BibTeX/pandoc ignore it), so the printed bibliography is submission-standard while refs.bib still records how each entry was checked. FHS: ICALP 1978 + Cornell TR 77-310; BCW: IPL 10(2) 1980. Limitations bullet rewritten. | Grep of paper.html for "memory"/"checknote": 0. |
| F11 | abstract overstates mechanization | Abstract rewritten: lists exactly what is MC (bubble lift for arbitrary steps, unbudgeted one-swap via it, closure (a),(b) in an unbounded-cell model, Boolean two-cell term counts) and what is paper (finite-cell closure, budgeted one-swap, all running times, all hardness). | — |
| F12 MAJOR | positioning: novelty statement; related work; plan-reduction novelty | "We claim no result as new" removed. New §8.1 "What we claim as new": what is known (listed with citations) vs. new to our knowledge (8 items), and which we regard as substance vs. routine. §8 lists the searches done. Added Katz–Peled (TCS 101(2) 1992, pp. 337–359; conditional independence), Godefroid (LNCS 1032, 1996; POR monograph, cited generically), Farzan–Mathur (arXiv 2208.12117, coarser causal equivalences) with a comparison. New paragraph "Is the corollary new?" for the plan-reduction corollary with a four-point argument and the caveat that it is elementary and may be known. | Bibliographic data verified online (Technion portal, library catalogues, arXiv). |
| F13 | time bound must count d^{2k−1} initial targets and Cov construction | Thm 14 now gives per-query time O(\|T\|w + nM_w(d+1)^k w), Cov preprocessing O(m(2d(d+1))^k d^k k), and total O(n³M_{2k−1}(d+1)^k k + n(2d(d+1))^k d^k k), with the n²k d^{2k−1} initial-target term shown and why it is absorbed (N ≥ 2k−1). | By re-derivation. |
| F14 | artifact; compose.rs own count | `artifact.tar.gz` (anonymised: owner 0, fixed mtime; scanned for names/paths: none): 7 Verus files + SHA256SUMS, 30 plants, all `checks/` scripts and outputs, Verus/plant logs, our re-run logs of the referee scripts, README with commands. §9 now says compose.rs's own count is 61−38−18 = 5, notes the referee's independent re-run, and points to the archive instead of "on request". | `tar tzf artifact.tar.gz`: 76 entries. |
| F15 | "co-W[1]-hard parameterized by the bound"; DISCREPANCIES numbering | Wording changed in abstract, contribution 4, Thm 39(2), CLAIMS. DISCREPANCIES.md now states the numbering convention (revised global counter, checked against paper.aux), updates shifted references, and adds D17–D23 for the revision. CLAIMS.md renumbered (Prop 36 inserted). | Numbers checked against `paper.aux` and the PDF text after the final build. |

## Not changed / residual
- The 401 vs 331 closure size on 4 cells (F1) is reported, not resolved. Settled after this revision in
  `spikes/open3/RESULT.md`: 401 is A with the second map of the two-map variant, 331 is A alone (§5.2 updated, rebuilt).
- The 27 multi-write AND-face certificates of the working notes remain un-re-checked (said so in §5.2). After this
  revision (`spikes/open3/RESULT.md`): the 27 were never saved, so they cannot be re-checked as such; re-running the
  sampler over three seeds gave 25, 27 and 28 of 40, and an independent checker confirmed all 80 certificates.
- Godefroid's monograph is cited only generically for partial-order reduction; its content was not read.
- Farzan–Mathur is cited at abstract level (arXiv v3); the POPL version was not opened.
- Fink's NP-hardness proof was not read; only its statement and definition.

## After the revision: maps failing W only at |A|=2 (2026-11-27)
- Table row 13 now records that 2,188 of the 16,606 symmetry classes are coNP-complete alone, and a new row 13a
  records the 9,279 classes that are coNP-complete with the helpers. R3 now names what is still open. §5.2 gains two
  paragraphs, "Two-cell tokens" and "The same maps alone". Sources: `spikes/open2/RESULT.md`, `REFEREE.md`,
  `REFEREE2.md` (the independent reading) and `alone/ALONE.md`.
- The table font went from \small to \footnotesize, so the table still fits on one page. The PDF has 29 pages with no
  undefined references and no overfull floats.

## The 6-cell results for the maps alone (2026-11-27)
- §5.2 "The same maps alone" now reports the 6-cell search: the 200-class sample (116 gain a map-only chain, 2,320 of
  2,320 CNFs right, 393 UNSAT; clause-input plant wrong on 224) and the interim full pass (130 of 4,420 searched, 95
  gain a chain, 1,900 of 1,900 right). The lower bound for "coNP-complete alone" is now 2,399 classes (114,240 maps),
  stated as a lower bound because the pass is unfinished. Source: `spikes/open2/alone/ALONE.md`, `nw6r-interim/`.
- Table row 13 and R3 updated to match. R3 now splits the 7,091 unsettled classes as 2,457 without a monotone copy,
  14 without a swap and 4,620 with copies but no wired certificate on 5 cells.
- The abstract and contribution 4 now state the two-cell-token results (9,279 classes hard with helpers, at least
  2,399 alone), which until now were only in §5.2 and the table.
- Rebuilt: 29 pages, no undefined references, the same 1.02pt overfull box in Table 2. `paper.html` regenerated with
  the pandoc command in the handoff; `artifact/paper.md` edited by hand with the same changes, and the page rebuilt.

## Prior work found by the hostile novelty check (2026-11-28)
The check (`spikes/R-poly/RESULT.md`) found no earlier proof of W, Lemma K or the classification, but four relatives the
paper did not cite. Each is now cited and compared; what was and was not read is in each entry's `checknote`.
- **Papadimitriou 1979** (JACM 26(4)): serializability is NP-complete under uninterpreted (Herbrand) semantics, Thm 1
  read; his §7.2 names interpreted transactions as open. New paragraph "Transactions: serializability and recovery":
  his question depends only on the read/write structure, ours on what each step computes, which is where W lives.
- **Schek, Weikum and Ye 1993** (PODS, pp. 300–311): (prefix-)reducibility. Bibliographic data checked on DBLP and the
  abstract read; the full text returned 403 and was **not read**, so the paper says only what the abstract supports and
  no longer calls their criteria syntactic.
- **Demaine, Iacono and Langerman 2007** (TALG 3(2)) and **Chung, Demaine, Hendrickson and Lynch 2022** (ISAAC):
  retroactive data structures. Read: Lemmas 1–2 (commutative, and commutative plus invertible, operations make
  retroactivity free) and the Ω(r) and m^{1−o(1)} lower bounds. New paragraph "Retroactive data structures": they ask
  for fast updates to a fixed structure; W admits steps that neither commute nor invert (Lemma K), and we ask a
  decision question about one history.
- **Bachor, Dekker and Behnke 2025** (ICAPS, Lemma 2): checking that a given plan is perfectly justified in a given
  domain is coNP-complete; they correct Fink's NP to coNP. Added to "Known, and not claimed" and to item (i) of
  "Is the corollary new?". Their proof and the operator arity in it were **not read**. Bachor and Behnke 2024 (AAAI)
  is cited for context only; its content was not read.
- Intro gained one paragraph naming the four relatives and pointing to §8. The related-work search paragraph records
  the 2026-11-28 check.
- Rebuilt: **30 pages** (was 29), 41 bibliography entries, no undefined references, the same 1.02pt overfull box.
  `paper.html` regenerated with the handoff's pandoc command; `artifact/paper.md` updated by splicing the changed
  paragraphs and the regenerated reference list; the page rebuilt.

## The finished 6-cell pass (2026-11-28)
- The pass over the 4,420 classes finished: 2,411 gain a map-only chain (114,204 maps), right on 48,220 of 48,220 CNFs
  (7,612 UNSAT), clause-input plant wrong on 4,096; 1,761 no certificate, 225 at the limit, 23 no swap. Source:
  `spikes/open2/alone/ALONE.md`, `nw6r-final/`.
- "coNP-complete alone" goes from at least 2,399 to **at least 4,715 classes (223,932 maps)** in the abstract, §5.2,
  Table 2 row 13 (2,188 on 5 cells, 2,527 more on 6) and R3 (2,093 of the 4,620 unsettled on 6 cells). It stays a lower
  bound: the unsettled classes may yield on more cells, and none is shown easy.
- Rebuilt with the same commands; `artifact/paper.md` edited with the same sentences; the page rebuilt and republished.


## Revision of 3 December 2026: proof markers for the Lean formalization

The Lean 4 + Mathlib development in `lean/` (main `6a65b8a`: build green, 133 theorems on standard axioms only, no
`sorry`) proves most results that this draft marked [paper proof]. The markers are updated to say so.

- Two markers added to Section 1.3: **[Lean]** and **[Lean, cost model]** (running times, complexity classes and
  reduction sizes in the cost model of `Cost.lean`, assumptions M1–M6, not over Turing machines).
- Abstract, contributions 1–5, and the statements of Lemma 6, Theorems 8, 13, 14, 23, 29, 35, 39, Lemmas 16, 26, 28,
  37, 42, Propositions 17, 22, 36 and Corollaries 19, 31, 32, 33 carry the new markers; Verus markers are kept beside
  them where they applied.
- Theorem 14: items 1–3 are [Lean]; the running time is [Lean, cost model] with a weaker bound (the Lean programs
  recompute the Cov tables inline and use targets of width 2k); the bound stated in the theorem stays a paper
  argument. Corollary 19's O(n³N³) likewise stays a paper argument.
- Table 2 status column, Section 9 (new paragraph "Lean", rewritten "What is paper-only"), the Artifact paragraph and
  the Limitations item on paper-only proofs are updated. `CLAIMS.md` gains LEAN / LEAN-CM in its status column with the
  Lean names.
- No statement, proof or number changed. Build: `latexmk -pdf` clean (no undefined references or citations; the same
  1.02pt overfull box in Table 2), 31 pages; `paper.html` by the pandoc recipe, which reproduces the previous
  `paper.html` byte for byte from the previous `paper.tex`.
