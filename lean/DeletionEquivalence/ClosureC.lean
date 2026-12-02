import DeletionEquivalence.ClosureB

/-!
# Closure theorem for a fixed width `w` (paper, Theorem "Closure"(a) with `W_{min(w,k-1)}`, and (c))

`W_s` asks the condition of criterion W only at sets `A` of at most `s` footprint positions. Part (a) needs only
`W_{min(w,k-1)}` to keep `D_w` (`closure_a_fixed`). Part (c) is the converse for one `w`: on a finite cell set with
`N ≥ w + k - 1` cells and at least two values, if regression keeps `D_w` then `f` satisfies `W_{min(w,k-1)}`
(`closure_c`). The padding cylinder `R` of width `w - |A|` outside the footprint forces any certificate to spend
`w - |A|` cells on `R`.
-/

namespace DeletionEquivalence

open Classical

variable {C D : Type*}

/-- Criterion `W_s`: the condition of W at every `A` with `|A| ≤ s`. (At `A = ∅` and `A = [k]` it always holds,
`satW_at_empty`, `satW_at_univ`, so this is the paper's `W_s`, which asks `0 < |A| < k`.) -/
def SatWs {k : ℕ} (s : ℕ) (f : (Fin k → D) → (Fin k → D)) : Prop :=
  ∀ (A : Finset (Fin k)), A.card ≤ s → ∀ (α : Fin k → D), ∀ x ∈ Qset f A α,
    ∃ T : Finset (Fin k), T.card ≤ A.card ∧ ∀ y, Agree T x y → y ∈ Qset f A α

lemma satW_at_empty {k : ℕ} (f : (Fin k → D) → (Fin k → D)) (α : Fin k → D) (x : Fin k → D) :
    ∃ T : Finset (Fin k), T.card ≤ (∅ : Finset (Fin k)).card ∧ ∀ y, Agree T x y → y ∈ Qset f ∅ α :=
  ⟨∅, le_rfl, fun y _ => Or.inl (by simp)⟩

lemma satW_at_univ {k : ℕ} (f : (Fin k → D) → (Fin k → D)) (α : Fin k → D) (x : Fin k → D)
    (hx : x ∈ Qset f Finset.univ α) :
    ∃ T : Finset (Fin k), T.card ≤ (Finset.univ : Finset (Fin k)).card ∧
      ∀ y, Agree T x y → y ∈ Qset f Finset.univ α := by
  refine ⟨Finset.univ, le_rfl, fun y hy => ?_⟩
  have : y = x := funext fun i => (hy i (Finset.mem_univ i)).symm
  rw [this]; exact hx

/-- `W_{min(w,k-1)}` gives the condition of W at every `A` with `|A| ≤ w`. -/
lemma satWs_at {k : ℕ} {w : ℕ} {f : (Fin k → D) → (Fin k → D)} (hW : SatWs (min w (k - 1)) f)
    (A : Finset (Fin k)) (hA : A.card ≤ w) (α : Fin k → D) (x : Fin k → D) (hx : x ∈ Qset f A α) :
    ∃ T : Finset (Fin k), T.card ≤ A.card ∧ ∀ y, Agree T x y → y ∈ Qset f A α := by
  by_cases hk : A.card ≤ k - 1
  · exact hW A (le_min hA hk) α x hx
  · have hc : A.card = k := by have := Finset.card_le_univ A; simp at this; omega
    have hu : A = Finset.univ := Finset.eq_univ_of_card A (by simp [hc])
    subst hu; exact satW_at_univ f α x hx

/-- **Closure theorem (a), as stated** (paper, Theorem "Closure"(a); any cell type): if the local map satisfies
`W_{min(w,k-1)}`, regression through the step keeps `D_w`. -/
theorem closure_a_fixed {k : ℕ} (σ : Step C D k) (w : ℕ) (hW : SatWs (min w (k - 1)) σ.f)
    (P : Set (C → D)) (hP : InDw w P) : InDw w (regress σ.act P) := by
  intro s hs
  rcases hs with hs | hs
  · obtain ⟨T, hT, hc⟩ := hP s hs
    exact ⟨T, hT, fun s' h => Or.inl (hc s' h)⟩
  · obtain ⟨T, hT, hc⟩ := hP (σ.act s) hs
    let Tin : Finset C := T.filter (fun c => ∃ j, σ.S j = c)
    let Tout : Finset C := T.filter (fun c => ¬ ∃ j, σ.S j = c)
    let A : Finset (Fin k) := Finset.univ.filter (fun j => σ.S j ∈ T)
    let α : Fin k → D := fun j => σ.act s (σ.S j)
    have hA : A.card = Tin.card := by
      apply Finset.card_bij (fun j _ => σ.S j)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, Tin] at hj ⊢; exact ⟨hj, j, rfl⟩
      · intro a _ b _ h; exact σ.inj h
      · intro c hc; simp [Tin] at hc; obtain ⟨hcT, j, rfl⟩ := hc
        exact ⟨j, by simp [A, hcT], rfl⟩
    have hAw : A.card ≤ w := by
      have : Tin.card ≤ T.card := Finset.card_filter_le _ _
      omega
    have hx : s ∘ σ.S ∈ Qset σ.f A α := Or.inr (fun j _ => (σ.act_S s j).symm)
    obtain ⟨T', hT', hy⟩ := satWs_at hW A hAw α (s ∘ σ.S) hx
    refine ⟨Tout ∪ T'.image σ.S, ?_, ?_⟩
    · calc (Tout ∪ T'.image σ.S).card ≤ Tout.card + (T'.image σ.S).card := Finset.card_union_le _ _
        _ ≤ Tout.card + T'.card := by gcongr; exact Finset.card_image_le
        _ ≤ Tout.card + A.card := by omega
        _ = Tout.card + Tin.card := by rw [hA]
        _ = T.card := by
          rw [add_comm]; exact Finset.card_filter_add_card_filter_not _
        _ ≤ w := hT
    · intro s' hag
      have hloc : Agree T' (s ∘ σ.S) (s' ∘ σ.S) := fun j hj =>
        hag _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj))
      have hout : ∀ c ∈ T, (¬ ∃ j, σ.S j = c) → s' c = σ.act s c := by
        intro c hcT hc
        rw [σ.act_out s c (fun j hj => hc ⟨j, hj⟩)]
        exact (hag c (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hcT, hc⟩))).symm
      rcases hy (s' ∘ σ.S) hloc with h | h
      · left
        apply hc s'
        intro c hcT
        by_cases hin : ∃ j, σ.S j = c
        · obtain ⟨j, rfl⟩ := hin
          exact (h j (by simp [A, hcT])).symm
        · exact (hout c hcT hin).symm
      · right
        apply hc (σ.act s')
        intro c hcT
        by_cases hin : ∃ j, σ.S j = c
        · obtain ⟨j, rfl⟩ := hin
          rw [σ.act_S s' j]; exact (h j (by simp [A, hcT])).symm
        · rw [σ.act_out s' c (fun j hj => hin ⟨j, hj⟩)]; exact (hout c hcT hin).symm

/-- **Closure theorem (c)** (paper, Theorem "Closure"(c)): on a finite cell set with `N ≥ w + k - 1` cells and a
domain with at least two values, if regression through the step keeps `D_w`, the local map satisfies
`W_{min(w,k-1)}`. -/
theorem closure_c [Fintype C] [Nontrivial D] {k : ℕ} (σ : Step C D k) (w : ℕ)
    (hN : w + k - 1 ≤ Fintype.card C)
    (h : ∀ P : Set (C → D), InDw w P → InDw w (regress σ.act P)) : SatWs (min w (k - 1)) σ.f := by
  intro A hAs α x hx
  rcases A.eq_empty_or_nonempty with hA | ⟨j₀, hj₀⟩
  · subst hA; exact satW_at_empty σ.f α x
  have hA1 : 1 ≤ A.card := Finset.card_pos.mpr ⟨j₀, hj₀⟩
  have hAw : A.card ≤ w := le_trans hAs (min_le_left _ _)
  -- the cells outside the footprint, and a padding set `R` of `w - |A|` of them
  let Out : Finset C := Finset.univ \ Finset.univ.image σ.S
  have hOut : Out.card = Fintype.card C - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Finset.card_image_of_injective _ σ.inj, Finset.card_univ, Fintype.card_fin]
  have hk : k ≤ Fintype.card C := by
    have := Finset.card_le_univ (Finset.univ.image σ.S)
    rwa [Finset.card_image_of_injective _ σ.inj, Finset.card_univ, Fintype.card_fin] at this
  obtain ⟨R, hRO, hRc⟩ := Finset.exists_subset_card_eq (s := Out) (n := w - A.card) (by omega)
  have hRS : ∀ c ∈ R, ∀ j, σ.S j ≠ c := by
    intro c hc j hj
    have := hRO hc
    simp [Out, ← hj] at this
  obtain ⟨d₀⟩ := (inferInstance : Nonempty D)
  let xh : C → D := σ.splice x (fun _ => d₀)
  have hxh : xh ∘ σ.S = x := σ.splice_comp _ _
  let P : Set (C → D) := {s | (∀ j ∈ A, s (σ.S j) = α j) ∧ ∀ c ∈ R, s c = xh c}
  have hP : InDw w P := by
    intro s hs
    refine ⟨A.image σ.S ∪ R, ?_, fun s' hag => ⟨fun j hj => ?_, fun c hc => ?_⟩⟩
    · calc (A.image σ.S ∪ R).card ≤ (A.image σ.S).card + R.card := Finset.card_union_le _ _
        _ ≤ A.card + R.card := by gcongr; exact Finset.card_image_le
        _ ≤ w := by omega
    · rw [← hag _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj))]; exact hs.1 j hj
    · rw [← hag _ (Finset.mem_union_right _ hc)]; exact hs.2 c hc
  have hin : xh ∈ regress σ.act P := by
    rcases hx with hx | hx
    · left; exact ⟨fun j hj => by rw [← hx j hj, ← hxh]; rfl, fun c _ => rfl⟩
    · right
      refine ⟨fun j hj => ?_, fun c hc => σ.act_out xh c (hRS c hc)⟩
      show σ.act xh (σ.S j) = α j
      rw [σ.act_S, hxh]; exact hx j hj
  obtain ⟨T, hT, hc⟩ := h P hP xh hin
  -- every certificate fixes every cell of `R`
  have hRT : R ⊆ T := by
    intro c hcR
    by_contra hcT
    obtain ⟨d', hd'⟩ := exists_ne (xh c)
    let s' := Function.update xh c d'
    have hag : Agree T xh s' := fun c' hc' => by
      have : c' ≠ c := fun e => hcT (e ▸ hc')
      simp [s', Function.update_of_ne this]
    rcases hc s' hag with hm | hm
    · exact hd' (by simpa [s'] using hm.2 c hcR)
    · have := hm.2 c hcR
      rw [σ.act_out s' c (hRS c hcR)] at this
      exact hd' (by simpa [s'] using this)
  refine ⟨Finset.univ.filter (fun j => σ.S j ∈ T), ?_, ?_⟩
  · have hsub : (Finset.univ.filter (fun j => σ.S j ∈ T)).image σ.S ⊆ T \ R := by
      intro c hc
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      obtain ⟨j, hjT, rfl⟩ := hc
      exact Finset.mem_sdiff.mpr ⟨hjT, fun hR => hRS _ hR j rfl⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ σ.inj, Finset.card_sdiff_of_subset hRT] at h1
    omega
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
    · left; intro j hj; rw [← hs']; exact hm.1 j hj
    · right; intro j hj
      have := hm.1 j hj
      rw [show σ.act s' (σ.S j) = σ.f (s' ∘ σ.S) j from σ.act_S s' j, hs'] at this
      exact this

/-- `W_{k-1}` is `W`. -/
lemma satWs_iff_satW {k : ℕ} (f : (Fin k → D) → (Fin k → D)) : SatWs (k - 1) f ↔ SatW f := by
  constructor
  · intro hW A α x hx
    by_cases hk : A.card ≤ k - 1
    · exact hW A hk α x hx
    · have hc : A.card = k := by have := Finset.card_le_univ A; simp at this; omega
      have hu : A = Finset.univ := Finset.eq_univ_of_card A (by simp [hc])
      subst hu; exact satW_at_univ f α x hx
  · intro hW A _ α x hx; exact hW A α x hx

/-- **Closure theorem, the fixed-`w` iff** (paper, Theorem "Closure", last clause): when `N ≥ w + k - 1` and
`w ≥ k - 1`, `W(f) ↔ ψ_σ(D_w) ⊆ D_w`. -/
theorem closure_iff_fixed [Fintype C] [Nontrivial D] {k : ℕ} (σ : Step C D k) (w : ℕ)
    (hN : w + k - 1 ≤ Fintype.card C) (hw : k - 1 ≤ w) :
    SatW σ.f ↔ ∀ P : Set (C → D), InDw w P → InDw w (regress σ.act P) := by
  have hm : min w (k - 1) = k - 1 := min_eq_right hw
  constructor
  · intro hW P hP
    exact closure_a_fixed σ w (by rw [hm]; exact (satWs_iff_satW σ.f).mpr hW) P hP
  · intro h
    have := closure_c σ w hN h
    rw [hm] at this
    exact (satWs_iff_satW σ.f).mp this

end DeletionEquivalence
