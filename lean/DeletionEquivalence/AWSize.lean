import DeletionEquivalence.AndWitness
import DeletionEquivalence.Instance

/-!
# Theorem 29: size of the reduction, and the instance in the step model

For the AND-witness gadget of `AndWitness.lean` (map `f` on `k` cells, CNF `φ` with `m` clauses, `occ` literal
occurrences and variables below `n`):

* `step_local`: every label's map is local on its footprint `fp l`, of size `≤ max k 2`;
* `card_U`: all footprints lie in a set `U` of at most `n + m k + 1` cells;
* `length_pre`: each history has `n + occ + 2m + 2` labels;
* `andWitness_instance`: hence the two histories are an instance of the step model with `N ≤ n + m k + 1` cells,
  `n + occ + 2m + 2` labels per history and footprint `≤ max k 2`, which is deletion-equivalent iff `φ` is
  unsatisfiable. With the cost model's assumption (M5) (a reduction pays one unit per output symbol) this is a
  polynomial reduction from CNF unsatisfiability: Theorem 29's coNP-hardness, in the cost model. Membership is
  `delEq_coNP`.
-/

namespace DeletionEquivalence.AndWitness

open Classical DeletionEquivalence

variable {D : Type*} {k : ℕ} {f : (Fin k → D) → (Fin k → D)} (W : Witness f) (z₀ z₁ : D) (φ : CNF)

/-- The footprint of each label. -/
noncomputable def fp : Lbl → Finset (Cell k)
  | .X i => {.V i}
  | .lit j idx => {.V (lit φ j idx).1, .S j W.p}
  | .T 0 => {.S 0 W.q}
  | .T (j + 1) => {.S j W.a, .S (j + 1) W.q}
  | .G j => Finset.univ.image (.S j)
  | .Y => {.S (φ.length - 1) W.a, .w}
  | .Z => {.w}

lemma S_inj (j : ℕ) : Function.Injective (Cell.S (k := k) j) := fun a b h => by cases h; rfl

lemma card_fp (l : Lbl) : (fp W φ l).card ≤ max k 2 := by
  cases l with
  | X i => simp [fp]
  | lit j idx => exact le_trans (Finset.card_le_two) (le_max_right _ _)
  | T j => cases j with
    | zero => simp [fp]
    | succ j => exact le_trans (Finset.card_le_two) (le_max_right _ _)
  | G j =>
    simp only [fp]
    rw [Finset.card_image_of_injective _ (S_inj j), Finset.card_univ, Fintype.card_fin]
    exact le_max_left _ _
  | Y => exact le_trans (Finset.card_le_two) (le_max_right _ _)
  | Z => simp [fp]

/-- **Every step is local on its footprint.** -/
theorem step_local (l : Lbl) : LocalOn (step f W z₀ z₁ φ l) (fp W φ l) := by
  cases l with
  | X i =>
    have e : step f W z₀ z₁ φ (.X i) = fun s => Function.update s (.V i) z₁ := rfl
    rw [e]; exact localOn_update _ _
  | lit j idx =>
    have e : step f W z₀ z₁ φ (.lit j idx) = fun s =>
        if decide (s (.V (lit φ j idx).1) = z₁) = (lit φ j idx).2 then Function.update s (.S j W.p) (W.x W.p)
        else s := rfl
    rw [e]
    convert localOn_update_if (U := fp W φ (.lit j idx))
      (fun s : Cell k → D => decide (s (.V (lit φ j idx).1) = z₁) = (lit φ j idx).2) _ (W.x W.p)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (fun s s' h => by rw [h (.V (lit φ j idx).1) (Finset.mem_insert_self _ _)]) using 1
    funext s; congr
  | T j => cases j with
    | zero =>
      have e : step f W z₀ z₁ φ (.T 0) = fun s => Function.update s (.S 0 W.q) (W.x W.q) := rfl
      rw [e]; exact localOn_update _ _
    | succ j =>
      have e : step f W z₀ z₁ φ (.T (j + 1)) = fun s =>
          if s (.S j W.a) = W.v then Function.update s (.S (j + 1) W.q) (W.x W.q) else s := rfl
      rw [e]
      exact localOn_update_if (fun s : Cell k → D => s (.S j W.a) = W.v) _ _ _ (by simp [fp])
        (fun s s' h => by rw [h (.S j W.a) (by simp [fp])])
  | G j =>
    refine ⟨fun s c hc => ?_, fun s s' h c hc => ?_⟩
    · cases c with
      | S j' t =>
        have : j' ≠ j := fun e => hc (by subst e; simp [fp])
        simp [step, this]
      | V i => rfl
      | w => rfl
    · simp only [fp, Finset.mem_image, Finset.mem_univ, true_and] at hc
      obtain ⟨t, rfl⟩ := hc
      simp only [step, if_true]
      congr 1; funext t'
      exact h _ (by simp [fp])
  | Y =>
    have e : step f W z₀ z₁ φ .Y = fun s =>
        if s (.S (φ.length - 1) W.a) = W.v then Function.update s .w z₁ else s := rfl
    rw [e]
    exact localOn_update_if (fun s : Cell k → D => s (.S (φ.length - 1) W.a) = W.v) _ _ _ (by simp [fp]) (fun s s' h => by
      rw [h (.S (φ.length - 1) W.a) (by simp [fp])])
  | Z =>
    have e : step f W z₀ z₁ φ .Z = fun s => Function.update s .w z₀ := rfl
    rw [e]; exact localOn_update _ _

/-- The cells of the instance. -/
noncomputable def U (n m : ℕ) : Finset (Cell k) :=
  (Finset.range n).image .V ∪ (Finset.range m ×ˢ Finset.univ).image (fun p => Cell.S p.1 p.2) ∪ {.w}

lemma card_U (n m : ℕ) : (U n m : Finset (Cell k)).card ≤ n + m * k + 1 := by
  unfold U
  refine le_trans (Finset.card_union_le _ _) ?_
  refine add_le_add (le_trans (Finset.card_union_le _ _) (add_le_add ?_ ?_)) (by simp)
  · exact le_trans Finset.card_image_le (by simp)
  · exact le_trans Finset.card_image_le (by simp [Finset.card_product])

lemma length_xs (n : ℕ) : (xs n).length = n := by simp [xs]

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

lemma length_chain (m : ℕ) : (chain m).length = 2 * m := by
  unfold chain; rw [List.length_flatMap]; simp [mul_comm]

/-- **Size of each history**: `n + occ + 2m + 2` labels. -/
theorem length_pre (n : ℕ) :
    (pre φ n ++ [Lbl.Y, Lbl.Z]).length = n + (φ.map List.length).sum + 2 * φ.length + 2 := by
  simp only [pre, List.length_append, length_xs, length_lits, length_chain, List.length_cons, List.length_nil]

lemma lit_mem (j idx : ℕ) (hj : j < φ.length) (hidx : idx < (φ.getD j []).length) : lit φ j idx ∈ φ.getD j [] := by
  unfold lit
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hidx ⊢
  rw [List.getElem?_eq_getElem hidx, Option.getD_some]
  exact List.getElem_mem hidx

lemma getD_mem (j : ℕ) (hj : j < φ.length) : φ.getD j [] ∈ φ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj

/-- Every footprint of a label of the histories lies in `U`. -/
theorem fp_sub (hφ : φ ≠ []) (n : ℕ) (hn : ∀ cl ∈ φ, ∀ l ∈ cl, l.1 < n) :
    ∀ l ∈ (pre φ n ++ [.Y, .Z]) ++ (pre φ n ++ [.Z, .Y]), fp W φ l ⊆ U n φ.length := by
  have hm : 0 < φ.length := List.length_pos_iff.mpr hφ
  have key : ∀ l ∈ pre φ n ++ [Lbl.Y, Lbl.Z], fp W φ l ⊆ U n φ.length := by
    intro l hl
    simp only [pre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with ((hl | hl) | hl) | hl | hl
    · simp only [xs, List.mem_map, List.mem_range] at hl
      obtain ⟨i, hi, rfl⟩ := hl
      intro c hc; simp only [fp, Finset.mem_singleton] at hc; subst hc
      simp [U, hi]
    · obtain ⟨j, idx, rfl⟩ := lits_shape φ l hl
      obtain ⟨hj, hidx⟩ := (mem_lits φ j idx).mp hl
      have hv := hn _ (getD_mem φ j hj) _ (lit_mem φ j idx hj hidx)
      intro c hc; simp only [fp, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · simp [U, hv]
      · simp only [U, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
          Finset.mem_univ, and_true]
        exact Or.inl (Or.inr ⟨(j, W.p), hj, rfl⟩)
    · simp only [chain, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hl
      obtain ⟨j, hj, rfl | rfl⟩ := hl
      · intro c hc
        cases j with
        | zero =>
          simp only [fp, Finset.mem_singleton] at hc; subst hc
          simp only [U, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
            Finset.mem_univ, and_true]
          exact Or.inl (Or.inr ⟨(0, W.q), hj, rfl⟩)
        | succ j =>
          simp only [fp, Finset.mem_insert, Finset.mem_singleton] at hc
          simp only [U, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
            Finset.mem_univ, and_true]
          rcases hc with rfl | rfl
          · exact Or.inl (Or.inr ⟨(j, W.a), by omega, rfl⟩)
          · exact Or.inl (Or.inr ⟨(j + 1, W.q), hj, rfl⟩)
      · intro c hc
        simp only [fp, Finset.mem_image, Finset.mem_univ, true_and] at hc
        obtain ⟨t, rfl⟩ := hc
        simp only [U, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
          Finset.mem_univ, and_true]
        exact Or.inl (Or.inr ⟨(j, t), hj, rfl⟩)
    · subst hl
      intro c hc; simp only [fp, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · simp only [U, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range,
          Finset.mem_univ, and_true]
        exact Or.inl (Or.inr ⟨(φ.length - 1, W.a), by omega, rfl⟩)
      · simp [U]
    · subst hl
      intro c hc; simp only [fp, Finset.mem_singleton] at hc; subst hc; simp [U]
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact key l h
  · apply key
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    tauto

/-- **Theorem 29 in the step model**: the gadget is an instance with at most `n + m k + 1` cells, histories of
`n + occ + 2m + 2` labels and footprint `≤ max k 2`, and it is deletion-equivalent iff `φ` is unsatisfiable. -/
theorem andWitness_instance [DecidableEq D] [Nonempty D] (hz : z₀ ≠ z₁) (hφ : φ ≠ []) (n : ℕ)
    (hn : ∀ cl ∈ φ, ∀ l ∈ cl, l.1 < n) :
    ∃ stepOf : Lbl → Σ k', Step (U n φ.length : Finset (Cell k)) D k',
      (U n φ.length : Finset (Cell k)).card ≤ n + φ.length * k + 1 ∧
      (pre φ n ++ [Lbl.Y, Lbl.Z]).length = n + (φ.map List.length).sum + 2 * φ.length + 2 ∧
      (∀ l ∈ (pre φ n ++ [Lbl.Y, Lbl.Z]) ++ (pre φ n ++ [Lbl.Z, Lbl.Y]), (stepOf l).1 ≤ max k 2) ∧
      (DelEq (fun l => (stepOf l).2.act) id (fun c => init W z₀ c) (pre φ n ++ [Lbl.Y, Lbl.Z]) (pre φ n ++ [Lbl.Z, Lbl.Y]) ↔
        ¬ Sat φ) := by
  obtain ⟨stepOf, hk, hiff⟩ := instance_of_local (step f W z₀ z₁ φ) (fp W φ) (U n φ.length) (max k 2)
    (init W z₀) _ _ (fun l _ => step_local W z₀ z₁ φ l) (fp_sub W φ hφ n hn) (fun l _ => card_fp W φ l)
  exact ⟨stepOf, card_U n φ.length, length_pre φ n, hk,
    hiff.symm.trans (andWitness_delEq_iff W z₀ z₁ φ hz hφ n hn)⟩

end DeletionEquivalence.AndWitness
