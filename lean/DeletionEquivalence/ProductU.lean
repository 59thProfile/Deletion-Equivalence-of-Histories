import DeletionEquivalence.Closure

/-!
# Theorem U: the product core of W

Notes, `CONGRUENCE.md` §4, Theorem U. The two-run product `f × f` (the same map on two copies of the footprint)
satisfies W iff `f` is *unary*: every output coordinate depends on at most one input coordinate. The Lean statement
holds for every finite footprint type and every domain, with no size hypotheses: when `f` is not unary, the footprint
has at least two cells and the domain at least two values automatically.
-/

namespace DeletionEquivalence

open Classical

variable {D : Type*} {ι : Type*}

/-- `Q_{f,A,α}` over an arbitrary footprint type. -/
def QsetOn (f : (ι → D) → (ι → D)) (A : Finset ι) (α : ι → D) : Set (ι → D) :=
  {x | (∀ i ∈ A, x i = α i) ∨ (∀ i ∈ A, f x i = α i)}

/-- Criterion W over an arbitrary footprint type (for `ι = Fin k` it is `SatW`). -/
def SatWOn (f : (ι → D) → (ι → D)) : Prop :=
  ∀ (A : Finset ι) (α : ι → D), ∀ x ∈ QsetOn f A α,
    ∃ T : Finset ι, T.card ≤ A.card ∧ ∀ y, Agree T x y → y ∈ QsetOn f A α

lemma satWOn_fin_iff {k : ℕ} (f : (Fin k → D) → (Fin k → D)) : SatWOn f ↔ SatW f := Iff.rfl

/-- `f` is unary: each output coordinate is determined by one input coordinate. -/
def Unary (f : (ι → D) → (ι → D)) : Prop :=
  ∀ j, ∃ i, ∀ x y : ι → D, x i = y i → f x j = f y j

/-- The two-run product `f × f`. -/
def prodMap (f : (ι → D) → (ι → D)) : (ι ⊕ ι → D) → (ι ⊕ ι → D) :=
  fun z => Sum.elim (f (z ∘ Sum.inl)) (f (z ∘ Sum.inr))

/-- Unary maps satisfy W. -/
theorem satWOn_of_unary (f : (ι → D) → (ι → D)) (hf : Unary f) : SatWOn f := by
  choose r hr using hf
  intro A α x hx
  rcases hx with hx | hx
  · exact ⟨A, le_rfl, fun y hy => Or.inl (fun i hi => (hy i hi) ▸ hx i hi)⟩
  · refine ⟨A.image r, Finset.card_image_le, fun y hy => Or.inr (fun i hi => ?_)⟩
    rw [← hx i hi]
    exact (hr i x y (hy _ (Finset.mem_image_of_mem r hi))).symm

/-- The product of a unary map is unary. -/
theorem unary_prodMap (f : (ι → D) → (ι → D)) (hf : Unary f) : Unary (prodMap f) := by
  choose r hr using hf
  intro j
  rcases j with j | j
  · exact ⟨Sum.inl (r j), fun x y h => hr j (x ∘ Sum.inl) (y ∘ Sum.inl) h⟩
  · exact ⟨Sum.inr (r j), fun x y h => hr j (x ∘ Sum.inr) (y ∘ Sum.inr) h⟩

/-- Step 2 of the (⇒) proof: a coordinate that reads at least two inputs has a point with no width-≤1 cylinder
inside its own value class. -/
lemma exists_no_width_one [Nonempty ι] (g : (ι → D) → D)
    (hg : ¬ ∃ i, ∀ x y : ι → D, x i = y i → g x = g y) :
    ∃ y : ι → D, ∀ T : Finset ι, T.card ≤ 1 → ¬ ∀ y', Agree T y y' → g y' = g y := by
  by_contra hcon
  push_neg at hcon
  choose T hT hc using hcon
  obtain ⟨a, b, hab⟩ : ∃ a b : ι → D, g a ≠ g b := by
    by_contra h; push_neg at h
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact hg ⟨i, fun x y _ => h x y⟩
  -- every certificate fixes exactly one cell
  have hne : ∀ y, (T y).Nonempty := by
    intro y
    by_contra he
    rw [Finset.not_nonempty_iff_eq_empty] at he
    have ha := hc y a (by rw [he]; intro i hi; simp at hi)
    have hb := hc y b (by rw [he]; intro i hi; simp at hi)
    exact hab (ha.trans hb.symm)
  have hone : ∀ y, ∃ c, T y = {c} := fun y =>
    Finset.card_eq_one.mp (le_antisymm (hT y) (Finset.card_pos.mpr (hne y)))
  choose c hcy using hone
  -- two points in different classes certify on the same cell
  have same : ∀ y₁ y₂, g y₁ ≠ g y₂ → c y₁ = c y₂ := by
    intro y₁ y₂ h12
    by_contra hc12
    let p := Function.update y₂ (c y₁) (y₁ (c y₁))
    have h1 : g p = g y₁ := hc y₁ p (by
      rw [hcy y₁]; intro i hi; rw [Finset.mem_singleton] at hi; subst hi; simp [p])
    have h2 : g p = g y₂ := hc y₂ p (by
      rw [hcy y₂]; intro i hi; rw [Finset.mem_singleton] at hi; subst hi
      simp [p, Function.update_of_ne (Ne.symm hc12)])
    exact h12 (h1.symm.trans h2)
  have all : ∀ y, c y = c a := by
    intro y
    by_cases hy : g y = g a
    · rw [same y b (hy ▸ hab), same a b hab]
    · exact same y a hy
  refine hg ⟨c a, fun x y hxy => (hc x y ?_).symm⟩
  rw [hcy x]; intro i hi; rw [Finset.mem_singleton] at hi; subst hi; rw [all x]; exact hxy

/-- **Theorem U** (`CONGRUENCE.md` §4): the two-run product `f × f` satisfies W iff `f` is unary. Any footprint
type, any domain. -/
theorem prod_satW_iff_unary (f : (ι → D) → (ι → D)) : SatWOn (prodMap f) ↔ Unary f := by
  constructor
  swap
  · exact fun hf => satWOn_of_unary _ (unary_prodMap f hf)
  intro hW
  by_contra hU
  simp only [Unary, not_forall, not_exists] at hU
  obtain ⟨j, hj⟩ := hU
  haveI : Nonempty ι := ⟨j⟩
  let g : (ι → D) → D := fun x => f x j
  have hg : ¬ ∃ i, ∀ x y : ι → D, x i = y i → g x = g y := by
    rintro ⟨i, hi⟩
    obtain ⟨x, y, hxy, hne⟩ := hj i
    exact hne (hi x y hxy)
  -- Step 1: a slice `x_j = u` with a point of value `v ≠ u` and a point `z` of value `≠ v`
  obtain ⟨x, z, v, hz, hxj, hgx, hgz⟩ : ∃ x z : ι → D, ∃ v : D, x j = z j ∧ x j ≠ v ∧ g x = v ∧ g z ≠ v := by
    obtain ⟨x₁, x₂, h12, hne⟩ := hj j
    by_cases hu : g x₁ = x₁ j
    · exact ⟨x₂, x₁, g x₂, h12.symm, fun e => hne (hu.trans (h12.trans e)), rfl, hne⟩
    · exact ⟨x₁, x₂, g x₁, h12, fun e => hu e.symm, rfl, Ne.symm hne⟩
  -- Step 2: a point `y` with no width-≤1 certificate in its class; `w = g y`
  obtain ⟨y, hy⟩ := exists_no_width_one g hg
  -- Step 3: the witness for `A = {X_j, Y_j}`, `α = (v, g y)`, at the point `(x, y)`
  let A : Finset (ι ⊕ ι) := {Sum.inl j, Sum.inr j}
  let α : ι ⊕ ι → D := Sum.elim (fun _ => v) (fun _ => g y)
  let P₀ : ι ⊕ ι → D := Sum.elim x y
  have hpl : ∀ q r : ι → D, (Sum.elim q r : ι ⊕ ι → D) ∘ Sum.inl = q := fun _ _ => rfl
  have hpr : ∀ q r : ι → D, (Sum.elim q r : ι ⊕ ι → D) ∘ Sum.inr = r := fun _ _ => rfl
  have memQ : ∀ q r : ι → D, Sum.elim q r ∈ QsetOn (prodMap f) A α → (q j = v ∧ r j = g y) ∨ (g q = v ∧ g r = g y) := by
    intro q r h
    rcases h with h | h
    · exact Or.inl ⟨h (Sum.inl j) (by simp [A]), h (Sum.inr j) (by simp [A])⟩
    · refine Or.inr ⟨?_, ?_⟩
      · have := h (Sum.inl j) (by simp [A]); simp only [prodMap, Sum.elim_inl, hpl] at this; exact this
      · have := h (Sum.inr j) (by simp [A]); simp only [prodMap, Sum.elim_inr, hpr] at this; exact this
  have hP₀ : P₀ ∈ QsetOn (prodMap f) A α := by
    right; intro i hi
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simp only [prodMap, Sum.elim_inl, P₀, hpl, α]; exact hgx
    · simp only [prodMap, Sum.elim_inr, P₀, hpr, α]; rfl
  obtain ⟨T, hT, hc⟩ := hW A α P₀ hP₀
  have hA2 : A.card ≤ 2 := Finset.card_insert_le _ _
  let TY : Finset ι := T.preimage Sum.inr Sum.inr_injective.injOn
  -- the `Y` part of the certificate certifies `y` inside its class
  have hTY : ∀ y', Agree TY y y' → g y' = g y := by
    intro y' hy'
    have hag : Agree T P₀ (Sum.elim x y') := by
      intro t ht
      rcases t with i | i
      · rfl
      · exact hy' i (by simpa [TY] using ht)
    rcases memQ x y' (hc _ hag) with h | h
    · exact absurd h.1 hxj
    · exact h.2
  have hTY2 : 2 ≤ TY.card := by
    by_contra h; exact hy TY (by omega) hTY
  -- so the `X` part is empty
  have hX : ∀ i, Sum.inl i ∉ T := by
    intro i hi
    have hsub : insert (Sum.inl i) (TY.map ⟨Sum.inr, Sum.inr_injective⟩) ⊆ T := by
      intro t ht
      simp only [Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk] at ht
      rcases ht with rfl | ⟨i', hi', rfl⟩
      · exact hi
      · simpa [TY] using hi'
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_map] at hcard
    omega
  -- then `(z, y)` is in the cylinder but not in `Q`
  have hag : Agree T P₀ (Sum.elim z y) := by
    intro t ht
    rcases t with i | i
    · exact absurd ht (hX i)
    · rfl
  rcases memQ z y (hc _ hag) with h | h
  · exact hxj (hz.trans h.1)
  · exact hgz h.1

end DeletionEquivalence
