import DeletionEquivalence.Core

/-!
# Cylinders, criterion W, Lemma K and the Closure theorem (a)

Paper, Section 3. A *cylinder* of width `≤ w` through a point fixes at most `w` coordinates. A local map
`f : (Fin k → D) → (Fin k → D)` satisfies **W** if for every set `A` of coordinates and every value `α`, the set
`Q_{f,A,α} = {x : x_A = α or f(x)_A = α}` is a union of cylinders of width `≤ |A|`; equivalently every point of `Q`
lies in such a cylinder contained in `Q`.
-/

namespace DeletionEquivalence

open Classical

variable {D : Type*}

/-- `x` and `y` agree on the coordinates in `T`. -/
def Agree {ι : Type*} (T : Finset ι) (x y : ι → D) : Prop := ∀ i ∈ T, x i = y i

/-- `Q_{f,A,α}`. -/
def Qset {k : ℕ} (f : (Fin k → D) → (Fin k → D)) (A : Finset (Fin k)) (α : Fin k → D) : Set (Fin k → D) :=
  {x | (∀ i ∈ A, x i = α i) ∨ (∀ i ∈ A, f x i = α i)}

/-- Criterion **W**. -/
def SatW {k : ℕ} (f : (Fin k → D) → (Fin k → D)) : Prop :=
  ∀ (A : Finset (Fin k)) (α : Fin k → D), ∀ x ∈ Qset f A α,
    ∃ T : Finset (Fin k), T.card ≤ A.card ∧ ∀ y, Agree T x y → y ∈ Qset f A α

/-- **Lemma K** (paper, Lemma "Lemma K"): over a two-valued domain, every map on two cells satisfies W. -/
theorem lemmaK [Fintype D] (hD : Fintype.card D = 2) (f : (Fin 2 → D) → (Fin 2 → D)) : SatW f := by
  intro A α x hx
  have two : ∀ a b c : D, a ≠ b → a ≠ c → b = c := by
    intro a b c hab hac
    by_contra hbc
    have : ({a, b, c} : Finset D).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
    have := Finset.card_le_univ ({a, b, c} : Finset D)
    omega
  rcases Nat.lt_or_ge A.card 2 with hA | hA
  · rcases Nat.lt_or_ge A.card 1 with hA0 | hA1
    · -- A = ∅: Q is everything
      refine ⟨∅, by simp, fun y _ => Or.inl ?_⟩
      have : A = ∅ := Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hA0)
      simp [this]
    · -- A = {a}
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp (by omega : A.card = 1)
      by_cases hxa : x a = α a
      · exact ⟨{a}, by simp, fun y hy => Or.inl (by
          intro i hi; rw [Finset.mem_singleton] at hi; subst hi; rw [← hy i (by simp), hxa])⟩
      · -- fix the other cell
        let b : Fin 2 := if a = 0 then 1 else 0
        have hba : b ≠ a := by fin_cases a <;> simp [b]
        refine ⟨{b}, by simp, fun y hy => ?_⟩
        by_cases hya : y a = x a
        · have : y = x := by
            funext i
            by_cases hi : i = a
            · subst hi; exact hya
            · have : i = b := by fin_cases a <;> fin_cases i <;> simp_all [b]
              subst this; exact (hy _ (by simp)).symm
          rw [this]; exact hx
        · exact Or.inl (by
            intro i hi; simp at hi; subst hi
            exact two (x i) (y i) (α i) (Ne.symm hya) hxa)
  · -- A is everything: fix all coordinates
    refine ⟨A, le_rfl, fun y hy => ?_⟩
    have hle : A.card ≤ 2 := by simpa using Finset.card_le_univ A
    have hAu : A = Finset.univ := Finset.eq_univ_of_card A (by simp; omega)
    have : y = x := by funext i; exact (hy i (by simp [hAu])).symm
    rw [this]; exact hx

/-! ## Global states and the Closure theorem (a) -/

variable {C : Type*}

/-- A step on global states `C → D`: footprint `S` (injective) and local map `f`. -/
structure Step (C D : Type*) (k : ℕ) where
  S : Fin k → C
  inj : Function.Injective S
  f : (Fin k → D) → (Fin k → D)

/-- The action of a step on a global state. -/
noncomputable def Step.act {k : ℕ} (σ : Step C D k) (s : C → D) : C → D := fun c =>
  if h : ∃ j, σ.S j = c then σ.f (s ∘ σ.S) h.choose else s c

lemma Step.act_S {k : ℕ} (σ : Step C D k) (s : C → D) (j : Fin k) : σ.act s (σ.S j) = σ.f (s ∘ σ.S) j := by
  have h : ∃ j', σ.S j' = σ.S j := ⟨j, rfl⟩
  simp only [Step.act, h, dite_true]
  rw [σ.inj h.choose_spec]

lemma Step.act_out {k : ℕ} (σ : Step C D k) (s : C → D) (c : C) (hc : ∀ j, σ.S j ≠ c) : σ.act s c = s c := by
  have h : ¬ ∃ j, σ.S j = c := fun ⟨j, hj⟩ => hc j hj
  simp only [Step.act, h, dite_false]

/-- `D_w`: sets of global states that are unions of cylinders of width `≤ w`. -/
def InDw (w : ℕ) (P : Set (C → D)) : Prop :=
  ∀ s ∈ P, ∃ T : Finset C, T.card ≤ w ∧ ∀ s', Agree T s s' → s' ∈ P

/-- **Closure theorem (a)** (paper, Theorem "Closure"(a), with W in place of `W_{min(w,k-1)}`, any cell set):
if the local map satisfies W, regression through the step keeps `D_w`. -/
theorem closure_a {k : ℕ} (σ : Step C D k) (hW : SatW σ.f) (w : ℕ) (P : Set (C → D)) (hP : InDw w P) :
    InDw w (regress σ.act P) := by
  intro s hs
  rcases hs with hs | hs
  · obtain ⟨T, hT, hc⟩ := hP s hs
    exact ⟨T, hT, fun s' h => Or.inl (hc s' h)⟩
  · obtain ⟨T, hT, hc⟩ := hP (σ.act s) hs
    -- split T into the cells outside and inside the footprint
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
    have hx : s ∘ σ.S ∈ Qset σ.f A α := Or.inr (fun j _ => (σ.act_S s j).symm)
    obtain ⟨T', hT', hy⟩ := hW A α (s ∘ σ.S) hx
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
      · -- s' itself is in the cylinder of σ s
        left
        apply hc s'
        intro c hcT
        by_cases hin : ∃ j, σ.S j = c
        · obtain ⟨j, rfl⟩ := hin
          exact (h j (by simp [A, hcT])).symm
        · exact (hout c hcT hin).symm
      · -- σ s' is in the cylinder of σ s
        right
        apply hc (σ.act s')
        intro c hcT
        by_cases hin : ∃ j, σ.S j = c
        · obtain ⟨j, rfl⟩ := hin
          rw [σ.act_S s' j]; exact (h j (by simp [A, hcT])).symm
        · rw [σ.act_out s' c (fun j hj => hin ⟨j, hj⟩)]; exact (hout c hcT hin).symm

end DeletionEquivalence
