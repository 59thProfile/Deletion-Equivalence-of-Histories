import Mathlib

/-!
# The Canon Lemma (paper, Lemma "Canon Lemma")

For each cell `c` let `O_c ⊆ 𝔹 × 𝔹` be a set of pairs, `A_c = {a : (a,·) ∈ O_c}`, `B_c = {b : (·,b) ∈ O_c}`,
`X_c = [∃ (a,b) ∈ O_c, a ≠ b]` and `canon_c = {(a,b) ∈ A_c × B_c : a = b ∨ X_c}`. A *pick* from a family `R` is a pair
of states `a, b` with `(a c, b c) ∈ R_c` for every cell.

* `canon_lemma`: if every `O_c` contains a diagonal pair, then for every Boolean `F` a pick from the `O_c` with
  `F a ≠ F b` exists iff a pick from the `canon_c` with `F a ≠ F b` exists. Any finite cell type.
* `canon_needs_diagonal`: the hypothesis is needed: with two cells, `O_1 = O_2 = {(0,1),(1,0)}` and `F` the parity,
  no `O`-pick separates, while a canon pick does.
-/

namespace DeletionEquivalence.Canon

open Classical

variable {C : Type*} [Fintype C]

/-- `canon_c`. -/
def canon (O : C → Set (Bool × Bool)) (c : C) : Set (Bool × Bool) :=
  {p | (∃ b, (p.1, b) ∈ O c) ∧ (∃ a, (a, p.2) ∈ O c) ∧ (p.1 = p.2 ∨ ∃ q ∈ O c, q.1 ≠ q.2)}

/-- A separating pick from `R`. -/
def SepPick (R : C → Set (Bool × Bool)) (F : (C → Bool) → Bool) : Prop :=
  ∃ a b : C → Bool, (∀ c, (a c, b c) ∈ R c) ∧ F a ≠ F b

lemma O_sub_canon (O : C → Set (Bool × Bool)) (c : C) : O c ⊆ canon O c := by
  rintro ⟨x, y⟩ h
  refine ⟨⟨y, h⟩, ⟨x, h⟩, ?_⟩
  by_cases hxy : x = y
  · exact Or.inl hxy
  · exact Or.inr ⟨(x, y), h, hxy⟩

/-- The cells where a pick leaves `O`. -/
noncomputable def bad (O : C → Set (Bool × Bool)) (a b : C → Bool) : Finset C :=
  Finset.univ.filter (fun c => (a c, b c) ∉ O c)

lemma bool_ne {x y : Bool} (h : x ≠ y) : y = !x := by cases x <;> cases y <;> simp_all

/-- At a canon pair outside `O_c`, the other three pairs are in `O_c`. -/
lemma three_others (O : C → Set (Bool × Bool)) (hdiag : ∀ c, ∃ e, (e, e) ∈ O c) (c : C) (x y : Bool)
    (hc : (x, y) ∈ canon O c) (hn : (x, y) ∉ O c) :
    (x, !y) ∈ O c ∧ (!x, y) ∈ O c ∧ (!x, !y) ∈ O c := by
  obtain ⟨⟨b', hb'⟩, ⟨a', ha'⟩, hX⟩ := hc
  refine ⟨?_, ?_, ?_⟩
  · have : b' ≠ y := fun e => hn (e ▸ hb')
    have := bool_ne this.symm; rw [this] at hb'; exact hb'
  · have : a' ≠ x := fun e => hn (e ▸ ha')
    have := bool_ne this.symm; rw [this] at ha'; exact ha'
  · by_cases hxy : x = y
    · subst hxy
      obtain ⟨e, he⟩ := hdiag c
      have : e ≠ x := fun h => hn (h ▸ he)
      have := bool_ne this.symm; rw [this] at he; exact he
    · rcases hX with h | ⟨⟨q1, q2⟩, hq, hq12⟩
      · exact absurd h hxy
      · simp only at hq12
        have hq2 := bool_ne hq12
        have hy := bool_ne hxy
        subst hq2 hy
        cases x <;> cases q1 <;> simp_all

/-- One cell repaired: a separating canon pick with a bad cell gives a separating canon pick with fewer bad cells. -/
lemma repair (O : C → Set (Bool × Bool)) (hdiag : ∀ c, ∃ e, (e, e) ∈ O c) (F : (C → Bool) → Bool)
    (a b : C → Bool) (hab : ∀ c, (a c, b c) ∈ canon O c) (hF : F a ≠ F b) (c : C) (hc : c ∈ bad O a b) :
    ∃ a' b' : C → Bool, (∀ c, (a' c, b' c) ∈ canon O c) ∧ F a' ≠ F b' ∧ bad O a' b' ⊆ (bad O a b).erase c := by
  have hn : (a c, b c) ∉ O c := (Finset.mem_filter.mp hc).2
  obtain ⟨h1, h2, h3⟩ := three_others O hdiag c (a c) (b c) (hab c) hn
  have keep : ∀ (a' b' : C → Bool), (a' c, b' c) ∈ O c → (∀ d, d ≠ c → a' d = a d ∧ b' d = b d) →
      (∀ d, (a' d, b' d) ∈ canon O d) ∧ bad O a' b' ⊆ (bad O a b).erase c := by
    intro a' b' hc' hd
    refine ⟨fun d => ?_, fun d hd' => ?_⟩
    · by_cases e : d = c
      · subst e; exact O_sub_canon O d hc'
      · rw [(hd d e).1, (hd d e).2]; exact hab d
    · have hdb := (Finset.mem_filter.mp hd').2
      have e : d ≠ c := fun e => hdb (e ▸ hc')
      refine Finset.mem_erase.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [← (hd d e).1, ← (hd d e).2]; exact hdb
  set a₁ := Function.update a c (!a c)
  set b₁ := Function.update b c (!b c)
  have ha₁ : ∀ d, d ≠ c → a₁ d = a d := fun d e => Function.update_of_ne e _ _
  have hb₁ : ∀ d, d ≠ c → b₁ d = b d := fun d e => Function.update_of_ne e _ _
  by_cases hA : F a ≠ F b₁
  · obtain ⟨k1, k2⟩ := keep a b₁ (by simp [b₁, h1]) (fun d e => ⟨rfl, hb₁ d e⟩)
    exact ⟨a, b₁, k1, hA, k2⟩
  by_cases hB : F a₁ ≠ F b
  · obtain ⟨k1, k2⟩ := keep a₁ b (by simp [a₁, h2]) (fun d e => ⟨ha₁ d e, rfl⟩)
    exact ⟨a₁, b, k1, hB, k2⟩
  · push_neg at hA hB
    obtain ⟨k1, k2⟩ := keep a₁ b₁ (by simp [a₁, b₁, h3]) (fun d e => ⟨ha₁ d e, hb₁ d e⟩)
    refine ⟨a₁, b₁, k1, ?_, k2⟩
    rw [hB, ← hA]; exact fun h => hF h.symm

/-- **Canon Lemma.** -/
theorem canon_lemma (O : C → Set (Bool × Bool)) (hdiag : ∀ c, ∃ e, (e, e) ∈ O c) (F : (C → Bool) → Bool) :
    SepPick O F ↔ SepPick (canon O) F := by
  constructor
  · rintro ⟨a, b, hab, hF⟩
    exact ⟨a, b, fun c => O_sub_canon O c (hab c), hF⟩
  · rintro ⟨a, b, hab, hF⟩
    suffices H : ∀ n, ∀ a b : C → Bool, (bad O a b).card = n → (∀ c, (a c, b c) ∈ canon O c) → F a ≠ F b →
        SepPick O F from H _ a b rfl hab hF
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a b hn hab hF
      rcases Finset.eq_empty_or_nonempty (bad O a b) with he | ⟨c, hc⟩
      · refine ⟨a, b, fun c => ?_, hF⟩
        by_contra h
        have : c ∈ bad O a b := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        rw [he] at this; simp at this
      · obtain ⟨a', b', hab', hF', hsub⟩ := repair O hdiag F a b hab hF c hc
        have hlt : (bad O a' b').card < n := by
          rw [← hn]
          exact lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hc)
        exact ih _ hlt a' b' rfl hab' hF'

/-- **The diagonal hypothesis is needed.** Two cells, `O_c = {(0,1),(1,0)}`, `F` the parity. -/
theorem canon_needs_diagonal :
    ¬ SepPick (fun _ : Fin 2 => {p : Bool × Bool | p.1 ≠ p.2}) (fun s => s 0 ^^ s 1) ∧
      SepPick (canon (fun _ : Fin 2 => {p : Bool × Bool | p.1 ≠ p.2})) (fun s => s 0 ^^ s 1) := by
  constructor
  · rintro ⟨a, b, hab, hF⟩
    have h0 := hab 0
    have h1 := hab 1
    simp only [Set.mem_ofPred_eq] at h0 h1
    simp only at hF
    revert hF h0 h1
    generalize a 0 = a0; generalize a 1 = a1; generalize b 0 = b0; generalize b 1 = b1
    revert a0 a1 b0 b1; decide
  · refine ⟨fun _ => false, fun c => if c = 0 then true else false, fun c => ?_, by decide⟩
    refine ⟨⟨!false, by simp⟩, ⟨!(if c = 0 then true else false), by simp⟩, Or.inr ⟨(false, true), by simp, by simp⟩⟩

end DeletionEquivalence.Canon
