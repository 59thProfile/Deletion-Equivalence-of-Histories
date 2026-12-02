import DeletionEquivalence.Verify

/-!
# From local maps to an instance of the step model

The hardness gadgets are written as maps on states over an (often infinite) cell type. This file turns them into
instances of the problem the algorithms take: a finite cell set `U`, and for every label a `Step` on `U` of footprint
`≤ K`.

`instance_of_local`: if every label of the two histories has a map that is local (`LocalOn`) on a set of at most `K`
cells inside `U`, then there are steps on the finite cell type `U`, of footprint `≤ K`, whose deletion-equivalence
relation (whole-state observation, start state `s₀` restricted to `U`) is exactly that of the original maps. With the
counts of `U` and of the labels, which each gadget file proves, this is the size half of a polynomial reduction in the
cost model (assumption (M5): a reduction is charged one unit per output symbol).
-/

namespace DeletionEquivalence

open Classical

variable {C D L : Type*}

/-- Glue a state on `U` to `s₀` outside `U`. -/
noncomputable def glue (U : Finset C) (s₀ : C → D) (x : U → D) : C → D :=
  fun c => if h : c ∈ U then x ⟨c, h⟩ else s₀ c

/-- The map on `U`-states induced by `g`. -/
noncomputable def restr (U : Finset C) (s₀ : C → D) (g : (C → D) → (C → D)) : (U → D) → (U → D) :=
  fun x c => g (glue U s₀ x) c

lemma glue_restrict (U : Finset C) (s₀ s : C → D) (hs : ∀ c, c ∉ U → s c = s₀ c) :
    glue U s₀ (fun c : U => s c) = s := by
  funext c; unfold glue; split_ifs with h
  · rfl
  · exact (hs c h).symm

lemma run_restr (U : Finset C) (act : L → (C → D) → (C → D)) (s₀ : C → D) (K : Set L) (h : List L)
    (hloc : ∀ l ∈ h, ∀ s c, c ∉ U → act l s c = s c) (s : C → D) (hs : ∀ c, c ∉ U → s c = s₀ c) :
    run (fun l => restr U s₀ (act l)) K h (fun c : U => s c) = (fun c : U => run act K h s c) ∧
    ∀ c, c ∉ U → run act K h s c = s₀ c := by
  induction h generalizing s with
  | nil => exact ⟨rfl, hs⟩
  | cons l h ih =>
    simp only [run_cons]
    have hl := hloc l (by simp)
    have hs' : ∀ c, c ∉ U → (if l ∈ K then act l s else s) c = s₀ c := by
      intro c hc; split_ifs
      · rw [hl s c hc]; exact hs c hc
      · exact hs c hc
    obtain ⟨e1, e2⟩ := ih (fun l' hl' => hloc l' (by simp [hl'])) _ hs'
    refine ⟨?_, e2⟩
    rw [← e1]
    congr 1
    split_ifs
    · funext c; simp only [restr]; rw [glue_restrict U s₀ s hs]
    · rfl

lemma run_congr_fun {S : Type*} (σ σ' : L → S → S) (K : Set L) (h : List L) (he : ∀ l ∈ h, σ l = σ' l)
    (s : S) : run σ K h s = run σ' K h s := by
  induction h generalizing s with
  | nil => rfl
  | cons l h ih =>
    simp only [run_cons]
    rw [he l (by simp)]
    exact ih (fun l' hl' => he l' (by simp [hl'])) _

/-- The trivial step, for labels outside the histories. -/
def Step.idStep (C D : Type*) : Step C D 0 := ⟨Fin.elim0, fun i => Fin.elim0 i, id⟩

/-- Steps on the finite cell type `U` with footprint `≤ K` whose runs are the restrictions of the original runs. -/
theorem instance_runs [DecidableEq C] [Nonempty D] (act : L → (C → D) → (C → D)) (fp : L → Finset C)
    (U : Finset C) (Kmax : ℕ) (s₀ : C → D) (h₁ h₂ : List L)
    (hloc : ∀ l ∈ h₁ ++ h₂, LocalOn (act l) (fp l)) (hsub : ∀ l ∈ h₁ ++ h₂, fp l ⊆ U)
    (hK : ∀ l ∈ h₁ ++ h₂, (fp l).card ≤ Kmax) :
    ∃ stepOf : L → Σ k, Step U D k, (∀ l ∈ h₁ ++ h₂, (stepOf l).1 ≤ Kmax) ∧
      (∀ (K : Set L) (h : List L), (∀ l ∈ h, l ∈ h₁ ++ h₂) →
        run (fun l => (stepOf l).2.act) K h (fun c : U => s₀ c) = (fun c : U => run act K h s₀ c) ∧
        ∀ c, c ∉ U → run act K h s₀ c = s₀ c) := by
  -- the maps on `U` are local on `fp l` viewed inside `U`
  have hout : ∀ l ∈ h₁ ++ h₂, ∀ s c, c ∉ U → act l s c = s c :=
    fun l hl s c hc => (hloc l hl).1 s c (fun h => hc (hsub l hl h))
  have hlocU : ∀ l ∈ h₁ ++ h₂, LocalOn (restr U s₀ (act l)) ((fp l).subtype (· ∈ U)) := by
    intro l hl
    refine ⟨fun x c hc => ?_, fun x x' hxx c hc => ?_⟩
    · simp only [restr]
      have hc' : c.1 ∉ fp l := fun h => hc (by simp [Finset.mem_subtype, h])
      rw [(hloc l hl).1 _ _ hc']; simp [glue, c.2]
    · simp only [restr]
      have hc' : c.1 ∈ fp l := by simpa [Finset.mem_subtype] using hc
      refine (hloc l hl).2 _ _ (fun c' hc'' => ?_) c.1 hc'
      have hU : c' ∈ U := hsub l hl hc''
      simp only [glue, hU, dite_true]
      exact hxx ⟨c', hU⟩ (by simp [Finset.mem_subtype, hc''])
  have hex : ∀ l, ∃ σ : Σ k, Step U D k,
      (l ∈ h₁ ++ h₂ → σ.1 ≤ Kmax ∧ σ.2.act = restr U s₀ (act l)) := by
    intro l
    by_cases hl : l ∈ h₁ ++ h₂
    · obtain ⟨σ, hσ⟩ := step_of_local (restr U s₀ (act l)) _ (hlocU l hl)
      refine ⟨⟨_, σ⟩, fun _ => ⟨?_, hσ⟩⟩
      show ((fp l).subtype (· ∈ U)).card ≤ Kmax
      rw [Finset.card_subtype]
      exact le_trans (Finset.card_filter_le _ _) (hK l hl)
    · exact ⟨⟨0, Step.idStep U D⟩, fun h => absurd h hl⟩
  choose stepOf hstep using hex
  refine ⟨stepOf, fun l hl => (hstep l hl).1, ?_⟩
  intro K h hh
  have e : run (fun l => (stepOf l).2.act) K h (fun c : U => s₀ c) =
      run (fun l => restr U s₀ (act l)) K h (fun c : U => s₀ c) :=
    run_congr_fun _ _ K h (fun l hl => (hstep l (hh l hl)).2) _
  rw [e]
  exact run_restr U act s₀ K h (fun l hl => hout l (hh l hl)) s₀ (fun _ _ => rfl)

/-- **The gadget is an instance of the step model**: steps on the finite cell type `U` with footprint `≤ K`, and
the same deletion-equivalence relation. -/
theorem instance_of_local [DecidableEq C] [Nonempty D] (act : L → (C → D) → (C → D)) (fp : L → Finset C)
    (U : Finset C) (Kmax : ℕ) (s₀ : C → D) (h₁ h₂ : List L)
    (hloc : ∀ l ∈ h₁ ++ h₂, LocalOn (act l) (fp l)) (hsub : ∀ l ∈ h₁ ++ h₂, fp l ⊆ U)
    (hK : ∀ l ∈ h₁ ++ h₂, (fp l).card ≤ Kmax) :
    ∃ stepOf : L → Σ k, Step U D k, (∀ l ∈ h₁ ++ h₂, (stepOf l).1 ≤ Kmax) ∧
      (DelEq act id s₀ h₁ h₂ ↔
        DelEq (fun l => (stepOf l).2.act) id (fun c : U => s₀ c) h₁ h₂) := by
  obtain ⟨stepOf, hk, hrun⟩ := instance_runs act fp U Kmax s₀ h₁ h₂ hloc hsub hK
  refine ⟨stepOf, hk, ?_⟩
  have r1 := fun K => hrun K h₁ (fun l hl => List.mem_append_left _ hl)
  have r2 := fun K => hrun K h₂ (fun l hl => List.mem_append_right _ hl)
  constructor
  · intro hd K
    simp only [id]
    rw [(r1 K).1, (r2 K).1, show run act K h₁ s₀ = run act K h₂ s₀ from hd K]
  · intro hd K
    simp only [id]
    funext c
    by_cases hc : c ∈ U
    · have := congrFun (hd K) ⟨c, hc⟩
      simp only [id] at this
      rw [(r1 K).1, (r2 K).1] at this
      exact this
    · rw [(r1 K).2 c hc, (r2 K).2 c hc]

/-- The same for deletion-equivalence within a budget `b`. -/
theorem instance_of_local_budget [DecidableEq C] [Nonempty D] (act : L → (C → D) → (C → D))
    (fp : L → Finset C) (U : Finset C) (Kmax : ℕ) (s₀ : C → D) (h₁ h₂ : List L)
    (hloc : ∀ l ∈ h₁ ++ h₂, LocalOn (act l) (fp l)) (hsub : ∀ l ∈ h₁ ++ h₂, fp l ⊆ U)
    (hK : ∀ l ∈ h₁ ++ h₂, (fp l).card ≤ Kmax) (b : ℕ) :
    ∃ stepOf : L → Σ k, Step U D k, (∀ l ∈ h₁ ++ h₂, (stepOf l).1 ≤ Kmax) ∧
      (Budget.DelEqB act id s₀ h₁ h₂ b ↔
        Budget.DelEqB (fun l => (stepOf l).2.act) id (fun c : U => s₀ c) h₁ h₂ b) := by
  obtain ⟨stepOf, hk, hrun⟩ := instance_runs act fp U Kmax s₀ h₁ h₂ hloc hsub hK
  refine ⟨stepOf, hk, ?_⟩
  have r1 := fun K => hrun K h₁ (fun l hl => List.mem_append_left _ hl)
  have r2 := fun K => hrun K h₂ (fun l hl => List.mem_append_right _ hl)
  constructor
  · intro hd Dl hDl
    simp only [id]
    rw [(r1 _).1, (r2 _).1, show run act {l | l ∉ Dl} h₁ s₀ = run act {l | l ∉ Dl} h₂ s₀ from hd Dl hDl]
  · intro hd Dl hDl
    simp only [id]
    funext c
    by_cases hc : c ∈ U
    · have := congrFun (hd Dl hDl) ⟨c, hc⟩
      simp only [id] at this
      rw [(r1 _).1, (r2 _).1] at this
      exact this
    · rw [(r1 _).2 c hc, (r2 _).2 c hc]

/-! ## Helpers for proving locality -/

lemma LocalOn.mono {g : (C → D) → (C → D)} {U U' : Finset C} (h : LocalOn g U) (hU : U ⊆ U') : LocalOn g U' := by
  refine ⟨fun s c hc => h.1 s c (fun h' => hc (hU h')), fun s s' hss c hc => ?_⟩
  by_cases hcU : c ∈ U
  · exact h.2 s s' (fun c' hc' => hss c' (hU hc')) c hcU
  · rw [h.1 s c hcU, h.1 s' c hcU]; exact hss c hc

/-- A conditional write of a constant to one cell, with a condition that reads only `U`. -/
lemma localOn_update_if [DecidableEq C] (P : (C → D) → Prop) (c : C) (v : D) (U : Finset C) (hc : c ∈ U)
    (hP : ∀ s s', (∀ c' ∈ U, s c' = s' c') → (P s ↔ P s')) :
    LocalOn (fun s => if P s then Function.update s c v else s) U := by
  refine ⟨fun s c' hc' => ?_, fun s s' hss c' hc' => ?_⟩
  · have : c' ≠ c := fun h => hc' (h ▸ hc)
    beta_reduce
    split_ifs <;> simp [Function.update_apply, this]
  · have hp := hP s s' hss
    beta_reduce
    by_cases h : P s
    · rw [if_pos h, if_pos (hp.mp h)]
      by_cases e : c' = c
      · subst e; simp
      · simp only [Function.update_apply, e, if_false]; exact hss c' hc'
    · rw [if_neg h, if_neg (fun h' => h (hp.mpr h'))]; exact hss c' hc'

lemma localOn_update [DecidableEq C] (c : C) (v : D) :
    LocalOn (fun s : C → D => Function.update s c v) {c} := by
  have := localOn_update_if (fun _ => True) c v {c} (Finset.mem_singleton_self c) (fun _ _ _ => Iff.rfl)
  simpa using this


/-- A write of a function of `U` to one cell of `U`. -/
lemma localOn_update_fn [DecidableEq C] (c : C) (F : (C → D) → D) (U : Finset C) (hc : c ∈ U)
    (hF : ∀ s s', (∀ c' ∈ U, s c' = s' c') → F s = F s') :
    LocalOn (fun s => Function.update s c (F s)) U := by
  refine ⟨fun s c' hc' => ?_, fun s s' hss c' hc' => ?_⟩
  · have : c' ≠ c := fun h => hc' (h ▸ hc)
    simp [Function.update_apply, this]
  · by_cases e : c' = c
    · subst e; simp only [Function.update_self]; exact hF s s' hss
    · simp only [Function.update_apply, e, if_false]; exact hss c' hc'


/-- A step's action is local on its footprint. -/
lemma Step.act_local [DecidableEq C] {k : ℕ} (σ : Step C D k) : LocalOn σ.act (Finset.univ.image σ.S) := by
  refine ⟨fun s c hc => σ.act_out s c (fun j hj => hc (by rw [← hj]; simp)), fun s s' h c hc => ?_⟩
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at hc
  obtain ⟨j, rfl⟩ := hc
  rw [σ.act_S, σ.act_S]
  congr 1; funext i; exact h _ (by simp)

end DeletionEquivalence
