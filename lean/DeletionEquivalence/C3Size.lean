import DeletionEquivalence.Chain3
import DeletionEquivalence.Instance

/-!
# Corollary 31: size of the reduction, and the instance in the step model

For the Boolean three-cell chain of `Chain3.lean` (CNF `φ` with `m` clauses, `occ` literal occurrences, variables
below `n`): every step is local on at most 3 cells (`step_local`), all footprints lie in a set of at most
`n + 2m + 2` cells (`card_U`), each history has `n + occ + m + 3` labels (`length_hist`), and so
(`chain3_instance`) the two histories form an instance of the Boolean step model with footprint `≤ 3`, which is
deletion-equivalent iff `φ` is unsatisfiable. With (M5), a polynomial reduction from CNF unsatisfiability.
-/

namespace DeletionEquivalence.Chain3

open Classical DeletionEquivalence

variable (φ : AndWitness.CNF)

/-- The footprint of each label. -/
noncomputable def fp : Lbl → Finset Cell
  | .T0 => {.t 0}
  | .X i => {.V i}
  | .L j idx => {.c j, .V (Chain3.lit φ j idx).1}
  | .A j => {.t (j + 1), .t j, .c j}
  | .Y => {.w, .t φ.length}
  | .Z => {.w}

lemma card_fp (l : Lbl) : (fp φ l).card ≤ 3 := by
  cases l with
  | T0 => simp [fp]
  | X i => simp [fp]
  | L j idx => exact le_trans Finset.card_le_two (by norm_num)
  | A j => exact Finset.card_le_three
  | Y => exact le_trans Finset.card_le_two (by norm_num)
  | Z => simp [fp]

/-- **Every step is local on its footprint, of size `≤ 3`.** -/
theorem step_local (l : Lbl) : LocalOn (step φ l) (fp φ l) := by
  cases l with
  | T0 => exact localOn_update_fn (U := fp φ .T0) (.t 0) (fun _ => true) (by simp [fp]) (fun _ _ _ => rfl)
  | X i => exact localOn_update_fn (U := fp φ (.X i)) (.V i) (fun _ => true) (by simp [fp]) (fun _ _ _ => rfl)
  | L j idx =>
    exact localOn_update_fn (U := fp φ (.L j idx)) (.c j)
      (fun s => s (.c j) || decide (s (.V (Chain3.lit φ j idx).1) = (Chain3.lit φ j idx).2)) (by simp [fp])
      (fun s s' h => by
        rw [h (.c j) (by simp [fp]), h (.V (Chain3.lit φ j idx).1) (by simp [fp])])
  | A j =>
    exact localOn_update_fn (U := fp φ (.A j)) (.t (j + 1)) (fun s => s (.t j) && s (.c j)) (by simp [fp])
      (fun s s' h => by rw [h (.t j) (by simp [fp]), h (.c j) (by simp [fp])])
  | Y =>
    exact localOn_update_fn (U := fp φ .Y) .w (fun s => s .w || s (.t φ.length)) (by simp [fp])
      (fun s s' h => by rw [h .w (by simp [fp]), h (.t φ.length) (by simp [fp])])
  | Z => exact localOn_update_fn (U := fp φ .Z) .w (fun _ => false) (by simp [fp]) (fun _ _ _ => rfl)

/-- The cells of the instance. -/
noncomputable def U (n m : ℕ) : Finset Cell :=
  (Finset.range n).image .V ∪ (Finset.range m).image .c ∪ (Finset.range (m + 1)).image .t ∪ {.w}

lemma card_U (n m : ℕ) : (U n m).card ≤ n + 2 * m + 2 := by
  unfold U
  have h1 := (Finset.card_image_le (s := Finset.range n) (f := Cell.V))
  have h2 := (Finset.card_image_le (s := Finset.range m) (f := Cell.c))
  have h3 := (Finset.card_image_le (s := Finset.range (m + 1)) (f := Cell.t))
  have u1 := Finset.card_union_le ((Finset.range n).image Cell.V) ((Finset.range m).image Cell.c)
  have u2 := Finset.card_union_le ((Finset.range n).image Cell.V ∪ (Finset.range m).image Cell.c)
    ((Finset.range (m + 1)).image Cell.t)
  have u3 := Finset.card_union_le ((Finset.range n).image Cell.V ∪ (Finset.range m).image Cell.c ∪
    (Finset.range (m + 1)).image Cell.t) {Cell.w}
  simp only [Finset.card_range, Finset.card_singleton] at h1 h2 h3 u3
  omega

lemma length_lits : (lits φ).length = (φ.map List.length).sum := by
  unfold lits
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_range]
  induction φ with
  | nil => rfl
  | cons cl φ ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [List.getD_cons_zero, List.map_cons, List.sum_cons]
    congr 1

/-- **Size of each history**: `n + occ + m + 3` labels. -/
theorem length_hist (n : ℕ) :
    (pre φ n ++ [Lbl.Y, Lbl.Z]).length = n + (φ.map List.length).sum + φ.length + 3 := by
  simp only [pre, List.length_append, List.length_cons, List.length_map, List.length_range, length_lits, ands,
    List.length_nil]
  omega

lemma lit_mem (j idx : ℕ) (hj : j < φ.length) (hidx : idx < (φ.getD j []).length) :
    Chain3.lit φ j idx ∈ φ.getD j [] := by
  unfold Chain3.lit
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hidx ⊢
  rw [List.getElem?_eq_getElem hidx, Option.getD_some]
  exact List.getElem_mem hidx

lemma getD_mem (j : ℕ) (hj : j < φ.length) : φ.getD j [] ∈ φ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj

/-- Every footprint of a label of the histories lies in `U`. -/
theorem fp_sub (n : ℕ) (hn : ∀ cl ∈ φ, ∀ l ∈ cl, l.1 < n) :
    ∀ l ∈ (pre φ n ++ [Lbl.Y, Lbl.Z]) ++ (pre φ n ++ [Lbl.Z, Lbl.Y]), fp φ l ⊆ U n φ.length := by
  have key : ∀ l ∈ pre φ n ++ [Lbl.Y, Lbl.Z], fp φ l ⊆ U n φ.length := by
    intro l hl
    simp only [pre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.cons_append] at hl
    rcases hl with hl | ((hl | hl) | hl) | hl | hl
    · subst hl; intro c hc; simp only [fp, Finset.mem_singleton] at hc; subst hc; simp [U]
    · simp only [List.mem_map, List.mem_range] at hl
      obtain ⟨i, hi, rfl⟩ := hl
      intro c hc; simp only [fp, Finset.mem_singleton] at hc; subst hc; simp [U, hi]
    · obtain ⟨j, idx, rfl⟩ := lits_shape φ l hl
      obtain ⟨hj, hidx⟩ := (mem_lits φ j idx).mp hl
      have hv := hn _ (getD_mem φ j hj) _ (lit_mem φ j idx hj hidx)
      intro c hc; simp only [fp, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · simp [U, hj]
      · simp [U, hv]
    · simp only [ands, List.mem_map, List.mem_range] at hl
      obtain ⟨j, hj, rfl⟩ := hl
      intro c hc; simp only [fp, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl
      · simp only [U, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
        exact Or.inl (Or.inr ⟨j + 1, by omega, rfl⟩)
      · simp only [U, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
        exact Or.inl (Or.inr ⟨j, by omega, rfl⟩)
      · simp [U, hj]
    · subst hl; intro c hc; simp only [fp, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · simp [U]
      · simp only [U, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_singleton]
        exact Or.inl (Or.inr ⟨φ.length, by omega, rfl⟩)
    · subst hl; intro c hc; simp only [fp, Finset.mem_singleton] at hc; subst hc; simp [U]
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact key l h
  · apply key
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    tauto

/-- **Corollary 31 in the step model**: a Boolean instance with at most `n + 2m + 2` cells, histories of
`n + occ + m + 3` labels and footprint `≤ 3`, deletion-equivalent iff `φ` is unsatisfiable. -/
theorem chain3_instance (n : ℕ) (hn : ∀ cl ∈ φ, ∀ l ∈ cl, l.1 < n) :
    ∃ stepOf : Lbl → Σ k', Step (U n φ.length) Bool k',
      (U n φ.length).card ≤ n + 2 * φ.length + 2 ∧
      (pre φ n ++ [Lbl.Y, Lbl.Z]).length = n + (φ.map List.length).sum + φ.length + 3 ∧
      (∀ l ∈ (pre φ n ++ [Lbl.Y, Lbl.Z]) ++ (pre φ n ++ [Lbl.Z, Lbl.Y]), (stepOf l).1 ≤ 3) ∧
      (DelEq (fun l => (stepOf l).2.act) id (fun c => init c) (pre φ n ++ [Lbl.Y, Lbl.Z])
        (pre φ n ++ [Lbl.Z, Lbl.Y]) ↔ ¬ AndWitness.Sat φ) := by
  obtain ⟨stepOf, hk, hiff⟩ := instance_of_local (step φ) (fp φ) (U n φ.length) 3 init _ _
    (fun l _ => step_local φ l) (fp_sub φ n hn) (fun l _ => card_fp φ l)
  exact ⟨stepOf, card_U n φ.length, length_hist φ n, hk, hiff.symm.trans (chain3_delEq_iff φ n hn)⟩

end DeletionEquivalence.Chain3
