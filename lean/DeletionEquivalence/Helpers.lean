import DeletionEquivalence.Closure
import DeletionEquivalence.AndWitness

/-!
# Proposition 22, Lemma 26 (helpers satisfy W) and Lemma 28 (an AND witness excludes W)

Paper, Sections 4 and 6. `WAt f A α` is criterion W at one coordinate set `A` and one value tuple `α`; `SatW f` is
`WAt f A α` for every `A` and `α` (`satW_iff`).

* `prop22`: for a map on two cells `(a, b)` over any domain, W at `A = {a}` with value `v` holds iff every point `x`
  with `x_a ≠ v` and `f(x)_a = v` lies in a full row or a full column.
* `lemma26_set`, `lemma26_cond`: the one-cell sets `c := δ` and the two-cell conditional sets "if `c = β` then
  `c' := δ`" satisfy W, over any domain.
* `lemma28`: if `f` has an AND witness at `a` with value `v`, W fails at `A = {a}`, so `f` does not satisfy W.
-/

namespace DeletionEquivalence

open Classical

variable {D : Type*}

/-- Criterion W at one coordinate set `A` and one value tuple `α`. -/
def WAt {k : ℕ} (f : (Fin k → D) → (Fin k → D)) (A : Finset (Fin k)) (α : Fin k → D) : Prop :=
  ∀ x ∈ Qset f A α, ∃ T : Finset (Fin k), T.card ≤ A.card ∧ ∀ y, Agree T x y → y ∈ Qset f A α

lemma satW_iff {k : ℕ} (f : (Fin k → D) → (Fin k → D)) : SatW f ↔ ∀ A α, WAt f A α := Iff.rfl

/-- A point that already agrees with `α` on `A` has the certificate `A`. -/
lemma cert_self {k : ℕ} (f : (Fin k → D) → (Fin k → D)) (A : Finset (Fin k)) (α : Fin k → D) (x : Fin k → D)
    (hx : ∀ i ∈ A, x i = α i) : ∀ y, Agree A x y → y ∈ Qset f A α :=
  fun y hy => Or.inl (fun i hi => (hy i hi).symm.trans (hx i hi))

/-- On two cells, a state that agrees with `x` at `a` is `x` with `b` updated. -/
lemma two_update_b (x y : Fin 2 → D) (a b : Fin 2) (hab : a ≠ b) (h : y a = x a) :
    y = Function.update x b (y b) := by
  funext i
  have : i = a ∨ i = b := by omega
  rcases this with rfl | rfl
  · simp [Function.update, hab, h]
  · simp

/-- **Proposition 22 (domain `d`, two cells).** Let `f` act on cells `(a, b)` over any domain. W holds at `A = {a}`
with value `v` iff every point `x` with `x_a ≠ v` and `f(x)_a = v` lies in a full row (`f(x[b := c])_a = v` for every
`c`) or a full column (`f(x[a := u'])_a = v` for every `u' ≠ v`). -/
theorem prop22 (f : (Fin 2 → D) → (Fin 2 → D)) (a b : Fin 2) (hab : a ≠ b) (α : Fin 2 → D) :
    WAt f {a} α ↔
      ∀ x : Fin 2 → D, x a ≠ α a → f x a = α a →
        (∀ c, f (Function.update x b c) a = α a) ∨ (∀ u', u' ≠ α a → f (Function.update x a u') a = α a) := by
  have hQ : ∀ y, y ∈ Qset f {a} α ↔ y a = α a ∨ f y a = α a := by
    intro y; simp [Qset]
  constructor
  · intro hW x hxa hfx
    obtain ⟨T, hT, hy⟩ := hW x ((hQ x).2 (Or.inr hfx))
    rw [Finset.card_singleton] at hT
    by_cases hbT : b ∈ T
    · -- `T = {b}`: a full column
      right
      intro u' hu'
      have hTb : T = {b} := by
        obtain ⟨c, hc⟩ := Finset.card_le_one_iff_subset_singleton.mp hT
        have : b = c := Finset.mem_singleton.mp (hc hbT)
        subst this; exact Finset.Subset.antisymm hc (by simpa using hbT)
      have hmem := hy (Function.update x a u') (by
        intro i hi; rw [hTb, Finset.mem_singleton] at hi; subst hi; simp [Ne.symm hab])
      rcases (hQ _).1 hmem with h | h
      · simp at h; exact absurd h hu'
      · exact h
    · -- `T ⊆ {a}`: a full row
      left
      intro c
      have hmem := hy (Function.update x b c) (by
        intro i hi
        have : i ≠ b := fun e => hbT (e ▸ hi)
        simp [Function.update, this])
      rcases (hQ _).1 hmem with h | h
      · simp [Function.update, hab] at h; exact absurd h hxa
      · exact h
  · intro h x hx
    rcases (hQ x).1 hx with hxa | hfx
    · exact ⟨{a}, le_rfl, cert_self f {a} α x (by simpa using hxa)⟩
    by_cases hxa : x a = α a
    · exact ⟨{a}, le_rfl, cert_self f {a} α x (by simpa using hxa)⟩
    rcases h x hxa hfx with hrow | hcol
    · refine ⟨{a}, le_rfl, fun y hy => (hQ y).2 (Or.inr ?_)⟩
      have hya : y a = x a := (hy a (by simp)).symm
      rw [two_update_b x y a b hab hya]; exact hrow _
    · refine ⟨{b}, by simp, fun y hy => (hQ y).2 ?_⟩
      have hyb : y b = x b := (hy b (by simp)).symm
      by_cases hya : y a = α a
      · exact Or.inl hya
      · right
        rw [two_update_b x y b a (Ne.symm hab) hyb]; exact hcol _ hya

/-- On two cells, every set of coordinates is `∅`, `{0}`, `{1}` or `{0, 1}`. -/
lemma finset_fin2 (A : Finset (Fin 2)) : A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = Finset.univ := by
  decide +revert

/-- W at the empty set and at the full set holds for every map. -/
lemma wAt_empty {k : ℕ} (f : (Fin k → D) → (Fin k → D)) (α : Fin k → D) : WAt f ∅ α :=
  fun x _ => ⟨∅, by simp, fun y _ => Or.inl (by simp)⟩

lemma wAt_univ {k : ℕ} (f : (Fin k → D) → (Fin k → D)) (α : Fin k → D) : WAt f Finset.univ α :=
  fun x hx => ⟨Finset.univ, le_rfl, fun y hy => by
    have : y = x := funext fun i => (hy i (Finset.mem_univ i)).symm
    rw [this]; exact hx⟩

/-- The one-cell set `c := δ`. -/
def setMap (δ : D) : (Fin 1 → D) → (Fin 1 → D) := fun _ _ => δ

/-- The two-cell conditional set "if `c = β` then `c' := δ`" on the footprint `(c, c')`. -/
def condSetMap [DecidableEq D] (β δ : D) : (Fin 2 → D) → (Fin 2 → D) := fun y =>
  fun i => if i = 1 ∧ y 0 = β then δ else y i

/-- **Lemma 26, one-cell sets.** -/
theorem lemma26_set (δ : D) : SatW (setMap δ) := by
  intro A α x hx
  rcases hx with hx | hx
  · exact ⟨A, le_rfl, cert_self _ A α x hx⟩
  · exact ⟨∅, by simp, fun y _ => Or.inr (fun i hi => by simpa [setMap] using hx i hi)⟩

/-- **Lemma 26, two-cell conditional sets** (paper, Lemma "Helpers satisfy W"), over any domain. -/
theorem lemma26_cond [DecidableEq D] (β δ : D) : SatW (condSetMap β δ) := by
  intro A α
  rcases finset_fin2 A with rfl | rfl | rfl | rfl
  · exact wAt_empty _ α
  · -- `A = {c}`: the coordinate `f_c` is the identity
    intro x hx
    refine ⟨{0}, le_rfl, cert_self _ {0} α x ?_⟩
    rcases hx with h | h
    · exact h
    · intro i hi; have := h i hi; simp at hi; subst hi; simpa [condSetMap] using this
  · -- `A = {c'}`: Proposition 22 with `a = c'`, `b = c`
    refine (prop22 (condSetMap β δ) 1 0 (by decide) α).2 ?_
    intro x hxa hfx
    right
    intro u' _
    have hx0 : x 0 = β := by
      by_contra h; simp [condSetMap, h] at hfx; exact hxa hfx
    have hδ : δ = α 1 := by simpa [condSetMap, hx0] using hfx
    simp [condSetMap, Function.update, hx0, hδ]
  · exact wAt_univ _ α

/-- **Lemma 28 (an AND witness excludes W).** If `f` has an AND witness at `a` with value `v`, W fails at
`A = {a}`: `Q_{f,{a},v}` is not a union of cylinders of width `≤ 1`. -/
theorem lemma28 {k : ℕ} {f : (Fin k → D) → (Fin k → D)} (W : AndWitness.Witness f) :
    ¬ WAt f {W.a} (fun _ => W.v) := by
  intro hW
  have hQ : ∀ y, y ∈ Qset f {W.a} (fun _ => W.v) ↔ y W.a = W.v ∨ f y W.a = W.v := by
    intro y; simp [Qset]
  obtain ⟨T, hT, hy⟩ := hW W.x ((hQ _).2 (Or.inr W.i1))
  rw [Finset.card_singleton] at hT
  have agree_upd : ∀ (z : Fin k → D) (j : Fin k) (c : D), j ∉ T → Agree T z (Function.update z j c) := by
    intro z j c hj i hi
    have : i ≠ j := fun e => hj (e ▸ hi)
    simp [Function.update, this]
  by_cases hp : W.p ∈ T
  · have hq : W.q ∉ T := by
      intro hq
      exact W.hpq (Finset.card_le_one.mp hT _ hp _ hq)
    rcases (hQ _).1 (hy _ (agree_upd W.x W.q W.q' hq)) with h | h
    · exact W.iii.2.2.1 h
    · exact W.ii.2.1 h
  · by_cases hq : W.q ∈ T
    · rcases (hQ _).1 (hy _ (agree_upd W.x W.p W.p' hp)) with h | h
      · exact W.iii.2.1 h
      · exact W.ii.1 h
    · have hag : Agree T W.x (Function.update (Function.update W.x W.p W.p') W.q W.q') := by
        intro i hi
        have h1 : i ≠ W.p := fun e => hp (e ▸ hi)
        have h2 : i ≠ W.q := fun e => hq (e ▸ hi)
        simp [Function.update, h1, h2]
      rcases (hQ _).1 (hy _ hag) with h | h
      · exact W.iii.2.2.2 h
      · exact W.ii.2.2 h

/-- Lemma 28, as a statement about criterion W. -/
theorem not_satW_of_andWitness {k : ℕ} {f : (Fin k → D) → (Fin k → D)} (W : AndWitness.Witness f) : ¬ SatW f :=
  fun h => lemma28 W (h _ _)

end DeletionEquivalence
