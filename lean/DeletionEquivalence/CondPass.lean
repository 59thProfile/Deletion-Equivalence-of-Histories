import Mathlib

/-!
# The conditional-passing lemma (Theorem 8 of the cause note)

`CAUSE-NOTE.md` §3, "Lemma (conditional passing)". A two-input coordinate `g(p, q)` (carrier `p`, control `q`)
*passes conditionally* if some relabelling `h` sees the difference between two carrier values under one control value
and not under another. If `g` reads both inputs, it passes conditionally iff it is not in XOR form
`g = enc(α(p) ⊕ β(q))`. This is the classification step of the dichotomy over any finite domain; the Lean statement
holds over any domain.
-/

namespace DeletionEquivalence

open Classical

variable {D : Type*}

/-- `g` reads both inputs. -/
def ReadsBoth (g : D → D → D) : Prop :=
  (∃ p q q', g p q ≠ g p q') ∧ (∃ p p' q, g p q ≠ g p' q)

/-- XOR form: two values `s ≠ t` and bits `α(p)`, `β(q)` with `g(p,q) = t` iff `α(p) ⊕ β(q)`. -/
def XorForm (g : D → D → D) : Prop :=
  ∃ s t : D, s ≠ t ∧ ∃ α β : D → Bool, ∀ p q, g p q = if xor (α p) (β q) then t else s

/-- Conditional passing. -/
def PassesCond (g : D → D → D) : Prop :=
  ∃ a b c c' : D, ∃ h : D → D, h (g a c) ≠ h (g b c) ∧ h (g a c') = h (g b c')

/-- If `g` does not pass conditionally, two rows that differ in one column carry the same pair of values in every
column. -/
lemma same_pair_of_not_passes (g : D → D → D) (hg : ¬ PassesCond g) (a b c c' : D) (hne : g a c ≠ g b c) :
    (g a c' = g a c ∧ g b c' = g b c) ∨ (g a c' = g b c ∧ g b c' = g a c) := by
  by_contra hset
  apply hg
  refine ⟨a, b, c, c', fun x => if x = g a c' ∨ x = g b c' then g a c' else x, ?_, by simp⟩
  push_neg at hset
  obtain ⟨h1, h2⟩ := hset
  dsimp only
  split_ifs <;> grind

/-- **Conditional-passing lemma** (`CAUSE-NOTE.md`, Theorem 8): for a coordinate that reads both inputs,
passing conditionally is exactly failing to be in XOR form. -/
theorem passesCond_iff_not_xorForm (g : D → D → D) (hr : ReadsBoth g) : PassesCond g ↔ ¬ XorForm g := by
  constructor
  · -- an XOR-form coordinate cannot pass: its two rows agree or swap `s` and `t` in every column
    rintro ⟨a, b, c, c', h, h1, h2⟩ ⟨s, t, hst, α, β, hf⟩
    rw [hf, hf] at h1 h2
    generalize α a = xa at *; generalize α b = xb at *
    generalize β c = yc at *; generalize β c' = yc' at *
    cases xa <;> cases xb <;> cases yc <;> cases yc' <;> simp_all
  · intro hx
    by_contra hp
    apply hx
    obtain ⟨⟨p₀, q₁, q₂, hq⟩, ⟨p₁, p₂, q₀, hpq⟩⟩ := hr
    have F := same_pair_of_not_passes g hp
    -- a row that differs from row `p₀` somewhere differs everywhere, by swapping `s = g p₀ q₁` and `t = g p₀ q₂`
    have swap : ∀ b, (∃ c, g p₀ c ≠ g b c) → ∀ q,
        (g p₀ q = g p₀ q₁ ∨ g p₀ q = g p₀ q₂) ∧ (g b q = if g p₀ q = g p₀ q₂ then g p₀ q₁ else g p₀ q₂) := by
      rintro b ⟨c, hc⟩ q
      have hall : ∀ c', g p₀ c' ≠ g b c' := fun c' e => by rcases F p₀ b c c' hc with h | h <;> grind
      have e1 := F p₀ b q₁ q (hall q₁)
      have e2 := F p₀ b q₂ q (hall q₂)
      have e12 := F p₀ b q₁ q₂ (hall q₁)
      have hq' := hall q
      grind
    -- some row differs from row `p₀`
    obtain ⟨b₀, hb₀⟩ : ∃ b, ∃ c, g p₀ c ≠ g b c := by
      by_cases h1 : g p₀ q₀ = g p₁ q₀
      · exact ⟨p₂, q₀, h1 ▸ hpq⟩
      · exact ⟨p₁, q₀, h1⟩
    refine ⟨g p₀ q₁, g p₀ q₂, hq, fun b => decide (∃ c, g p₀ c ≠ g b c), fun q => decide (g p₀ q = g p₀ q₂), ?_⟩
    intro b q
    have hcol := (swap b₀ hb₀ q).1
    by_cases hb : ∃ c, g p₀ c ≠ g b c
    · have := (swap b hb q).2
      simp only [hb, decide_true]
      by_cases e : g p₀ q = g p₀ q₂ <;> simp_all
    · push_neg at hb
      simp only [show ¬ ∃ c, g p₀ c ≠ g b c from by push_neg; exact hb, decide_false]
      rw [← hb q]
      by_cases e : g p₀ q = g p₀ q₂
      · simp [e]
      · simp only [e, decide_false, Bool.false_xor, Bool.false_eq_true, ite_false]
        exact hcol.resolve_right e

end DeletionEquivalence
