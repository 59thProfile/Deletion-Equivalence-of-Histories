import DeletionEquivalence.Closure

/-!
# Proposition 22 (domain `d`, two cells)

Paper, Section 4. `WAt f A α` is criterion W at one coordinate set `A` and one value tuple `α`; `SatW f` is
`WAt f A α` for every `A` and `α` (`satW_iff`). `prop22`: for a map on two cells `(a, b)` over any domain, W at
`A = {a}` with value `v` holds iff every point `x` with `x_a ≠ v` and `f(x)_a = v` lies in a full row or a full column.
The "in particular" sentence of the proposition (overwrites, unary maps and conditional sets satisfy W) is proved for
conditional sets in `Helpers.condSet_satW`.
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

end DeletionEquivalence
