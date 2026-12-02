import DeletionEquivalence.Core

/-!
# Theorem 39 (paper, "Budgets make it hard"): the budgeted one-swap lemma and the reduction

* `one_swap_budget`: the budgeted form of the one-swap lemma (paper, Lemma "One-swap lemma", second sentence). With a
  deletion budget `b` and nothing after the swapped pair, `u y z ≡_del^{≤b} u z y` iff no deletion set of size `≤ b`
  inside `u` drives `u` into `B(y, z)`.
* `budget_delEq_iff`: correctness of the reduction from multicoloured independent set. For every graph whose vertices
  carry one of `k` colours, the Boolean histories of the paper (footprint `≤ 2`, `k + 1` copies of each check step)
  are deletion-equivalent within budget `k` iff the graph has no independent set with one vertex of each colour.

The complexity-class statements of Theorem 39 (coNP-completeness, W[1]-hardness of the complement, the XP bound) are
not formalized: that the instance has polynomial size and that `b = k` is a parameter-preserving choice is by
inspection.
-/

namespace DeletionEquivalence.Budget

open Classical DeletionEquivalence

variable {S L O : Type*}

/-- Deletion-equivalence within a deletion budget `b` (paper, Definition "Observers, deletion-equivalence"): the runs
agree for every set `Dl` of at most `b` deleted labels. -/
def DelEqB (σ : L → S → S) (obs : S → O) (s₀ : S) (h₁ h₂ : List L) (b : ℕ) : Prop :=
  ∀ Dl : Finset L, Dl.card ≤ b → obs (run σ {l | l ∉ Dl} h₁ s₀) = obs (run σ {l | l ∉ Dl} h₂ s₀)

/-- Budgeted subsequence reachability: at most `b` labels of `u` deleted. -/
def ReachB (σ : L → S → S) (s : S) (u : List L) (P : Set S) (b : ℕ) : Prop :=
  ∃ Dl : Finset L, Dl.card ≤ b ∧ (∀ l ∈ Dl, l ∈ u) ∧ run σ {l | l ∉ Dl} u s ∈ P

/-- **Budgeted one-swap lemma** (paper, Lemma "One-swap lemma", the budget sentence), any deterministic steps. -/
theorem one_swap_budget (σ : L → S → S) (s₀ : S) (u : List L) (y z : L) (b : ℕ) (hyu : y ∉ u) (hzu : z ∉ u) :
    DelEqB σ id s₀ (u ++ [y, z]) (u ++ [z, y]) b ↔ ¬ ReachB σ s₀ u (badSwap (σ y) (σ z)) b := by
  constructor
  · rintro hdel ⟨Dl, hc, hsub, hB⟩
    have hy : y ∉ Dl := fun h => hyu (hsub y h)
    have hz : z ∉ Dl := fun h => hzu (hsub z h)
    have := hdel Dl hc
    simp only [id, run_append, run_cons, run_nil, Set.mem_ofPred_eq, hy, hz, not_false_eq_true,
      if_true] at this
    exact hB this
  · intro hnr Dl hc
    simp only [id, run_append, run_cons, run_nil, Set.mem_ofPred_eq]
    by_cases hy : y ∈ Dl
    · simp [hy]
    by_cases hz : z ∈ Dl
    · simp [hz]
    simp only [hy, hz, not_false_eq_true, if_true]
    by_contra hne
    apply hnr
    refine ⟨Dl.filter (· ∈ u), (Finset.card_filter_le _ _).trans hc,
      fun l hl => (Finset.mem_filter.mp hl).2, ?_⟩
    have : run σ {l | l ∉ Dl.filter (· ∈ u)} u s₀ = run σ {l | l ∉ Dl} u s₀ :=
      run_congr σ u (fun l hl => by simp [Finset.mem_filter, hl]) s₀
    rw [this]
    exact hne

/-! ### The reduction from multicoloured independent set -/

namespace MIS

/-- Cells: `x_v` per vertex, `col_i` per colour, `e_p` per edge, `t`, `w`. -/
inductive Cell (V : Type*) (k : ℕ)
  | x (v : V) | col (i : Fin k) | e (p : V × V) | t | w

/-- Labels: `Q_v`, `C_v`, the two edge steps, the `k + 1` copies `A γ c` of `t := t ∧ γ`, and `Y`, `Z`. -/
inductive Lbl (V : Type*) (k : ℕ)
  | Q (v : V) | C (v : V) | E1 (p : V × V) | E2 (p : V × V) | A (γ : Cell V k) (c : Fin (k + 1)) | Y | Z

variable {V : Type*} {k : ℕ} (colour : V → Fin k)

/-- The steps; each is Boolean with footprint `≤ 2`. -/
noncomputable def step : Lbl V k → (Cell V k → Bool) → (Cell V k → Bool)
  | .Q v, s => Function.update s (.x v) false
  | .C v, s => Function.update s (.col (colour v)) (s (.col (colour v)) || s (.x v))
  | .E1 p, s => Function.update s (.e p) (s (.e p) || !s (.x p.1))
  | .E2 p, s => Function.update s (.e p) (s (.e p) || !s (.x p.2))
  | .A γ _, s => Function.update s .t (s .t && s γ)
  | .Y, s => Function.update s .w (s .w || s .t)
  | .Z, s => Function.update s .w false

/-- Start: `x_v = 1`, `t = 1`, everything else `0`. -/
def init : Cell V k → Bool
  | .x _ => true
  | .col _ => false
  | .e _ => false
  | .t => true
  | .w => false

/-- The check cells. -/
def checks (E : List (V × V)) : List (Cell V k) := (List.finRange k).map .col ++ E.map .e

/-- The AND copies. -/
def ands (E : List (V × V)) : List (Lbl V k) :=
  (checks E).flatMap (fun γ => (List.finRange (k + 1)).map (.A γ))

/-- The edge steps. -/
def edges (E : List (V × V)) : List (Lbl V k) := E.flatMap (fun p => [.E1 p, .E2 p])

/-- The prefix `u`. -/
def pre (vs : List V) (E : List (V × V)) : List (Lbl V k) :=
  vs.map .Q ++ vs.map .C ++ edges E ++ ands E

/-- A multicoloured independent set: one vertex of each colour, no edge with both ends chosen. -/
def MCIS (E : List (V × V)) : Prop :=
  ∃ sel : Fin k → V, (∀ i, colour (sel i) = i) ∧ ∀ p ∈ E, ¬ ((∃ i, sel i = p.1) ∧ ∃ j, sel j = p.2)

/-- The one cell a label writes. -/
def writes : Lbl V k → Cell V k
  | .Q v => .x v
  | .C v => .col (colour v)
  | .E1 p => .e p
  | .E2 p => .e p
  | .A _ _ => .t
  | .Y => .w
  | .Z => .w

lemma step_frame (l : Lbl V k) (c : Cell V k) (hc : c ≠ writes colour l) (s : Cell V k → Bool) :
    step colour l s c = s c := by
  cases l <;> simp only [writes] at hc <;> simp [step, Function.update_apply, hc]

lemma run_frame (K : Set (Lbl V k)) (L : List (Lbl V k)) (c : Cell V k) (hc : ∀ l ∈ L, c ≠ writes colour l)
    (s : Cell V k → Bool) : run (step colour) K L s c = s c := by
  induction L generalizing s with
  | nil => rfl
  | cons l L ih =>
    simp only [run_cons]
    rw [ih (fun l' hl' => hc l' (by simp [hl']))]
    split_ifs
    · exact step_frame colour l c (hc l (by simp)) s
    · rfl

variable (K : Set (Lbl V k))

lemma seg1_x (L : List V) (s : Cell V k → Bool) (v : V) :
    run (step colour) K (L.map .Q) s (.x v) = (s (.x v) && !decide (v ∈ L ∧ Lbl.Q v ∈ K)) := by
  induction L generalizing s with
  | nil => simp
  | cons u L ih =>
    simp only [List.map_cons, run_cons, ih]
    by_cases huv : u = v
    · subst huv
      by_cases hu : Lbl.Q u ∈ K <;> simp [hu, step]
    · by_cases hu : Lbl.Q u ∈ K <;> simp [hu, step, Function.update_apply, Ne.symm huv, huv]

lemma seg2_col (L : List V) (s : Cell V k → Bool) (i : Fin k) :
    run (step colour) K (L.map .C) s (.col i) =
      (s (.col i) || decide (∃ v ∈ L, colour v = i ∧ Lbl.C v ∈ K ∧ s (.x v) = true)) := by
  induction L generalizing s with
  | nil => simp
  | cons u L ih =>
    simp only [List.map_cons, run_cons, ih]
    by_cases hu : Lbl.C u ∈ K
    · by_cases hci : colour u = i
      · subst hci
        simp only [hu, if_true, step, Function.update_apply, Cell.x.injEq, reduceCtorEq, if_false,
          if_true]
        cases h1 : s (.col (colour u)) <;> cases h2 : s (.x u) <;> simp [h2, hu]
      · simp only [hu, if_true, step, Function.update_apply, Cell.col.injEq, Ne.symm hci, if_false,
          reduceCtorEq]
        congr 1
        simp [hci]
    · simp only [hu, if_false]
      congr 1
      simp [hu]

lemma seg3_e (L : List (V × V)) (s : Cell V k → Bool) (p : V × V) :
    run (step colour) K (edges L) s (.e p) =
      (s (.e p) || decide (p ∈ L ∧ ((Lbl.E1 p ∈ K ∧ s (.x p.1) = false) ∨
        (Lbl.E2 p ∈ K ∧ s (.x p.2) = false)))) := by
  induction L generalizing s with
  | nil => simp [edges]
  | cons q L ih =>
    simp only [edges, List.flatMap_cons, List.cons_append, List.nil_append, run_cons] at ih ⊢
    rw [ih]
    by_cases hqp : q = p
    · subst hqp
      by_cases h1 : Lbl.E1 q ∈ K <;> by_cases h2 : Lbl.E2 q ∈ K <;>
        cases hx1 : s (.x q.1) <;> cases hx2 : s (.x q.2) <;> cases he : s (.e q) <;>
        simp [h1, h2, step, Function.update_apply, hx1, hx2, he]
    · by_cases h1 : Lbl.E1 q ∈ K <;> by_cases h2 : Lbl.E2 q ∈ K <;>
        simp [h1, h2, step, Function.update_apply, Ne.symm hqp, hqp]

lemma seg4_t (L : List (Lbl V k)) (hL : ∀ l ∈ L, ∃ γ c, γ ≠ .t ∧ l = .A γ c) (s : Cell V k → Bool) :
    run (step colour) K L s .t =
      (s .t && decide (∀ γ c, Lbl.A γ c ∈ L → Lbl.A γ c ∈ K → s γ = true)) := by
  induction L generalizing s with
  | nil => simp
  | cons l L ih =>
    obtain ⟨γ, c, hγ, rfl⟩ := hL l (by simp)
    simp only [run_cons]
    rw [ih (fun l' hl' => hL l' (by simp [hl']))]
    have hLγ : ∀ γ' c', Lbl.A γ' c' ∈ L → γ' ≠ .t := fun γ' c' h => by
      obtain ⟨γ'', c'', h1, h2⟩ := hL _ (List.mem_cons_of_mem _ h)
      cases h2; exact h1
    by_cases hk : Lbl.A γ c ∈ K
    · simp only [hk, if_true, step, Function.update_self]
      have hs : ∀ γ', γ' ≠ Cell.t → Function.update s .t (s .t && s γ) γ' = s γ' :=
        fun γ' h => Function.update_of_ne h _ _
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, fun γ' c' hm hk' => ?_⟩
        rcases List.mem_cons.mp hm with e | hm
        · cases e; exact h2
        · rw [← hs γ' (hLγ γ' c' hm)]; exact h3 γ' c' hm hk'
      · rintro ⟨h1, h3⟩
        refine ⟨⟨h1, h3 γ c (by simp) hk⟩, fun γ' c' hm hk' => ?_⟩
        rw [hs γ' (hLγ γ' c' hm)]; exact h3 γ' c' (List.mem_cons_of_mem _ hm) hk'
    · simp only [hk, if_false]
      congr 1
      simp only [decide_eq_decide]
      constructor
      · intro h γ' c' hm hk'
        rcases List.mem_cons.mp hm with e | hm
        · cases e; exact absurd hk' hk
        · exact h γ' c' hm hk'
      · intro h γ' c' hm hk'
        exact h γ' c' (List.mem_cons_of_mem _ hm) hk'

/-! ### The four stages from `init` -/

variable (vs : List V) (E : List (V × V))

/-- After the `Q` steps. -/
noncomputable def s1 : Cell V k → Bool := run (step colour) K (vs.map .Q) init
/-- After the `C` steps. -/
noncomputable def s2 : Cell V k → Bool := run (step colour) K (vs.map .C) (s1 colour K vs)
/-- After the edge steps. -/
noncomputable def s3 : Cell V k → Bool := run (step colour) K (edges E) (s2 colour K vs)

lemma s1_x (hvs : ∀ v, v ∈ vs) (v : V) : s1 colour K vs (.x v) = decide (Lbl.Q v ∉ K) := by
  unfold s1; rw [seg1_x]; simp [init, hvs]

lemma s1_other (c : Cell V k) (hc : ∀ v, c ≠ .x v) : s1 colour K vs c = init c :=
  run_frame colour K _ c (fun l hl => by
    simp only [List.mem_map] at hl; obtain ⟨v, _, rfl⟩ := hl; exact hc v) _

lemma s2_x (v : V) : s2 colour K vs (.x v) = s1 colour K vs (.x v) :=
  run_frame colour K _ _ (fun l hl => by
    simp only [List.mem_map] at hl; obtain ⟨u, _, rfl⟩ := hl; simp [writes]) _

lemma s2_col (hvs : ∀ v, v ∈ vs) (i : Fin k) : s2 colour K vs (.col i) =
    decide (∃ v ∈ vs, colour v = i ∧ Lbl.C v ∈ K ∧ Lbl.Q v ∉ K) := by
  unfold s2; rw [seg2_col, s1_other colour K vs _ (by simp)]
  simp [init, s1_x colour K vs hvs]

lemma s2_e (p : V × V) : s2 colour K vs (.e p) = false := by
  unfold s2
  rw [run_frame colour K _ _ (fun l hl => by
    simp only [List.mem_map] at hl; obtain ⟨u, _, rfl⟩ := hl; simp [writes]),
    s1_other colour K vs _ (by simp)]
  rfl

lemma s2_t : s2 colour K vs .t = true := by
  unfold s2
  rw [run_frame colour K _ _ (fun l hl => by
    simp only [List.mem_map] at hl; obtain ⟨u, _, rfl⟩ := hl; simp [writes]),
    s1_other colour K vs _ (by simp)]
  rfl

lemma edges_writes (c : Cell V k) (hc : ∀ p, c ≠ .e p) : ∀ l ∈ (edges E : List (Lbl V k)), c ≠ writes colour l := by
  intro l hl
  simp only [edges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hl
  obtain ⟨p, _, rfl | rfl⟩ := hl <;> exact hc p

lemma s3_col (hvs : ∀ v, v ∈ vs) (i : Fin k) : s3 colour K vs E (.col i) =
    decide (∃ v ∈ vs, colour v = i ∧ Lbl.C v ∈ K ∧ Lbl.Q v ∉ K) := by
  unfold s3; rw [run_frame colour K _ _ (edges_writes colour E _ (by simp)), s2_col colour K vs hvs]

lemma s3_e (hvs : ∀ v, v ∈ vs) (p : V × V) : s3 colour K vs E (.e p) =
    decide (p ∈ E ∧ ((Lbl.E1 p ∈ K ∧ Lbl.Q p.1 ∈ K) ∨ (Lbl.E2 p ∈ K ∧ Lbl.Q p.2 ∈ K))) := by
  unfold s3; rw [seg3_e, s2_e, s2_x, s2_x, s1_x colour K vs hvs, s1_x colour K vs hvs]
  simp

lemma s3_t : s3 colour K vs E .t = true := by
  unfold s3; rw [run_frame colour K _ _ (edges_writes colour E _ (by simp)), s2_t]

lemma ands_shape : ∀ l ∈ (ands E : List (Lbl V k)), ∃ γ c, γ ≠ .t ∧ l = .A γ c := by
  intro l hl
  simp only [ands, checks, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_finRange,
    true_and] at hl
  obtain ⟨γ, hγ, c, rfl⟩ := hl
  refine ⟨γ, c, ?_, rfl⟩
  rcases hγ with ⟨i, rfl⟩ | ⟨p, _, rfl⟩ <;> simp

lemma final_t : run (step colour) K (pre vs E) init .t =
    decide (∀ γ c, Lbl.A γ c ∈ (ands E : List (Lbl V k)) → Lbl.A γ c ∈ K → s3 colour K vs E γ = true) := by
  have : run (step colour) K (pre vs E) init = run (step colour) K (ands E) (s3 colour K vs E) := by
    simp only [pre, run_append, s3, s2, s1]
  rw [this, seg4_t colour K _ (ands_shape E), s3_t]
  simp

lemma mem_ands (γ : Cell V k) (c : Fin (k + 1)) : Lbl.A γ c ∈ (ands E : List (Lbl V k)) ↔ γ ∈ checks E := by
  simp [ands]

/-- `k + 1` distinct copies do not all fit in a deletion set of size `≤ k`. -/
lemma copy_kept (Dl : Finset (Lbl V k)) (hc : Dl.card ≤ k) (γ : Cell V k) : ∃ c, Lbl.A γ c ∉ Dl := by
  by_contra h
  push_neg at h
  have hsub : (Finset.univ.image (Lbl.A γ)) ⊆ Dl := by
    intro l hl; simp only [Finset.mem_image] at hl; obtain ⟨c, _, rfl⟩ := hl; exact h c
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun a b e => by cases e; rfl), Finset.card_univ,
    Fintype.card_fin] at this
  omega

/-- Some deletion set of size `≤ k` inside `u` leaves `t = 1` iff the graph has a multicoloured independent set. -/
theorem budget_reach_iff (hvs : ∀ v, v ∈ vs) :
    ReachB (step colour) init (pre vs E) {s | s .t = true} k ↔ MCIS colour E := by
  constructor
  · rintro ⟨Dl, hc, _, ht⟩
    simp only [Set.mem_ofPred_eq] at ht
    rw [final_t, decide_eq_true_iff] at ht
    have hcheck : ∀ γ ∈ checks E, s3 colour {l | l ∉ Dl} vs E γ = true := by
      intro γ hγ
      obtain ⟨c, hcD⟩ := copy_kept Dl hc γ
      exact ht γ c ((mem_ands E γ c).mpr hγ) hcD
    have hcol : ∀ i : Fin k, ∃ v, colour v = i ∧ Lbl.Q v ∈ Dl := by
      intro i
      have := hcheck (.col i) (by simp [checks])
      rw [s3_col colour _ vs E hvs] at this
      simp only [Set.mem_ofPred_eq, not_not, decide_eq_true_eq] at this
      obtain ⟨v, _, hv, _, hq⟩ := this
      exact ⟨v, hv, hq⟩
    choose sel hsel hQ using hcol
    refine ⟨sel, hsel, ?_⟩
    rintro p hp ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have := hcheck (.e p) (by simp [checks, hp])
    rw [s3_e colour _ vs E hvs] at this
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at this
    rcases this.2 with ⟨_, h⟩ | ⟨_, h⟩
    · exact h (hi ▸ hQ i)
    · exact h (hj ▸ hQ j)
  · rintro ⟨sel, hsel, hind⟩
    refine ⟨Finset.univ.image (fun i => Lbl.Q (sel i)), ?_, ?_, ?_⟩
    · exact Finset.card_image_le.trans (by simp)
    · intro l hl
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hl
      obtain ⟨i, rfl⟩ := hl
      simp [pre, hvs]
    · simp only [Set.mem_ofPred_eq]
      rw [final_t, decide_eq_true_iff]
      intro γ c hγ _
      rw [mem_ands] at hγ
      simp only [checks, List.mem_append, List.mem_map, List.mem_finRange, true_and] at hγ
      rcases hγ with ⟨i, rfl⟩ | ⟨p, hp, rfl⟩
      · rw [s3_col colour _ vs E hvs]
        simp only [Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and, not_exists,
          not_not, decide_eq_true_eq]
        exact ⟨sel i, hvs _, hsel i, by simp, fun h => h i rfl⟩
      · rw [s3_e colour _ vs E hvs]
        simp only [Set.mem_ofPred_eq, Finset.mem_image, Finset.mem_univ, true_and, not_exists,
          decide_eq_true_eq]
        refine ⟨hp, ?_⟩
        by_cases h1 : ∃ i, sel i = p.1
        · exact Or.inr ⟨by simp, fun j e => hind p hp ⟨h1, j, Lbl.Q.inj e⟩⟩
        · exact Or.inl ⟨by simp, fun j e => h1 ⟨j, Lbl.Q.inj e⟩⟩

lemma badSwap_YZ : badSwap (step colour (.Y : Lbl V k)) (step colour .Z) = {s | s .t = true} := by
  ext s
  simp only [badSwap, step, Set.mem_ofPred_eq, Function.update_idem, Function.update_self]
  have ht : Function.update s (Cell.w : Cell V k) false .t = s .t := Function.update_of_ne (by simp) _ _
  rw [ht]
  constructor
  · intro h
    by_contra hst
    apply h
    simp only [Bool.not_eq_true] at hst
    simp [hst]
  · intro hst e
    have := congrFun e .w
    simp [hst] at this

/-- **Theorem 39, correctness of the reduction.** For every graph with vertices `vs` (all of `V`), edges `E` and a
colouring into `k` colours, the two histories `u Y Z` and `u Z Y` are deletion-equivalent within budget `k` iff the
graph has no multicoloured independent set. -/
theorem budget_delEq_iff (hvs : ∀ v, v ∈ vs) :
    DelEqB (step colour) id init (pre vs E ++ [.Y, .Z]) (pre vs E ++ [.Z, .Y]) k ↔ ¬ MCIS colour E := by
  rw [one_swap_budget _ _ _ _ _ _ (by simp [pre, edges, ands]) (by simp [pre, edges, ands]),
    badSwap_YZ, budget_reach_iff colour vs E hvs]

end MIS

end DeletionEquivalence.Budget
