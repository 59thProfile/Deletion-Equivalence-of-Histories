import DeletionEquivalence.Closure

/-!
# Closure theorem (b), the iff, and closure along a whole word

Paper, Section 3, Theorem "Closure" (b): if regression through a step keeps `D_w` for every `w`, the local map
satisfies W. Together with (a) this gives `W(f) ↔ ∀ w, ψ_σ(D_w) ⊆ D_w`, for any cell type (finite or not).
-/

namespace DeletionEquivalence

open Classical

variable {C D : Type*}

/-- Overwrite the footprint cells of `b` with the local values `g`. -/
noncomputable def Step.splice {k : ℕ} (σ : Step C D k) (g : Fin k → D) (b : C → D) : C → D := fun c =>
  if h : ∃ j, σ.S j = c then g h.choose else b c

lemma Step.splice_S {k : ℕ} (σ : Step C D k) (g : Fin k → D) (b : C → D) (j : Fin k) :
    σ.splice g b (σ.S j) = g j := by
  have h : ∃ j', σ.S j' = σ.S j := ⟨j, rfl⟩
  simp only [Step.splice, h, dite_true]
  rw [σ.inj h.choose_spec]

lemma Step.splice_out {k : ℕ} (σ : Step C D k) (g : Fin k → D) (b : C → D) (c : C) (hc : ¬ ∃ j, σ.S j = c) :
    σ.splice g b c = b c := by
  simp only [Step.splice, hc, dite_false]

lemma Step.splice_comp {k : ℕ} (σ : Step C D k) (g : Fin k → D) (b : C → D) : σ.splice g b ∘ σ.S = g := by
  funext j; exact σ.splice_S g b j

/-- **Closure theorem (b)** (paper, Theorem "Closure"(b), any cell type): if regression through the step keeps
`D_w` for every `w`, the local map satisfies W. Only `w = |A|` and the target `[x_{S(A)} = α]` are used. -/
theorem closure_b {k : ℕ} (σ : Step C D k)
    (h : ∀ (w : ℕ) (P : Set (C → D)), InDw w P → InDw w (regress σ.act P)) : SatW σ.f := by
  intro A α x hx
  rcases A.eq_empty_or_nonempty with hA | ⟨j₀, -⟩
  · exact ⟨∅, by simp, fun y _ => Or.inl (by simp [hA])⟩
  -- a global state whose footprint reads `x`
  let xh : C → D := σ.splice x (fun _ => x j₀)
  have hxh : xh ∘ σ.S = x := σ.splice_comp _ _
  let P : Set (C → D) := {s | ∀ j ∈ A, s (σ.S j) = α j}
  have hP : InDw A.card P := by
    intro s hs
    refine ⟨A.image σ.S, Finset.card_image_le, fun s' hag j hj => ?_⟩
    rw [← hag _ (Finset.mem_image_of_mem _ hj)]; exact hs j hj
  have hin : xh ∈ regress σ.act P := by
    rcases hx with hx | hx
    · left; intro j hj; rw [← hx j hj, ← hxh]; rfl
    · right; intro j hj
      show σ.act xh (σ.S j) = α j
      rw [σ.act_S, hxh]; exact hx j hj
  obtain ⟨T, hT, hc⟩ := h A.card P hP xh hin
  refine ⟨Finset.univ.filter (fun j => σ.S j ∈ T), ?_, ?_⟩
  · calc (Finset.univ.filter (fun j => σ.S j ∈ T)).card ≤ T.card :=
          Finset.card_le_card_of_injOn σ.S (fun j hj => by simpa using hj) (fun a _ b _ e => σ.inj e)
      _ ≤ A.card := hT
  · intro y hy
    let s' := σ.splice y xh
    have hs' : s' ∘ σ.S = y := σ.splice_comp _ _
    have hag : Agree T xh s' := by
      intro c hcT
      by_cases hcS : ∃ j, σ.S j = c
      · obtain ⟨j, rfl⟩ := hcS
        show xh (σ.S j) = σ.splice y xh (σ.S j)
        rw [σ.splice_S, show xh (σ.S j) = x j from congrFun hxh j]
        exact hy j (by simp [hcT])
      · exact (σ.splice_out y xh c hcS).symm
    rcases hc s' hag with hm | hm
    · left; intro j hj; rw [← hs']; exact hm j hj
    · right; intro j hj
      have := hm j hj
      rw [show σ.act s' (σ.S j) = σ.f (s' ∘ σ.S) j from σ.act_S s' j, hs'] at this
      exact this

/-- **Closure theorem, the iff** (paper, Theorem "Closure", "in particular"; any cell type):
`W(f) ↔ ∀ w, ψ_σ(D_w) ⊆ D_w`. -/
theorem closure_iff {k : ℕ} (σ : Step C D k) :
    SatW σ.f ↔ ∀ (w : ℕ) (P : Set (C → D)), InDw w P → InDw w (regress σ.act P) :=
  ⟨fun hW w P hP => closure_a σ hW w P hP, closure_b σ⟩

/-- Regression along a whole word of W steps keeps `D_w` (the invariant behind Theorem "Polynomial algorithm"). -/
theorem closure_word (steps : List (Σ k, Step C D k)) (hW : ∀ σ ∈ steps, SatW σ.2.f) (w : ℕ)
    (P : Set (C → D)) (hP : InDw w P) :
    InDw w (steps.foldr (fun σ Q => regress σ.2.act Q) P) := by
  induction steps with
  | nil => exact hP
  | cons σ steps ih =>
    exact closure_a σ.2 (hW σ (by simp)) w _ (ih (fun τ hτ => hW τ (by simp [hτ])))

end DeletionEquivalence
