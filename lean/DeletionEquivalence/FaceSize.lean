import DeletionEquivalence.AffHard
import DeletionEquivalence.Instance
import DeletionEquivalence.AWSize
import DeletionEquivalence.Helpers

/-!
# Theorem 35 and Proposition 36: size of the reduction, and the instance in the step model

For the AND-face gadget of `AndFace.lean` (a fixed duplicate-free word `ω` on a finite cell set `C'` whose steps are
local on at most `K` cells, CNF `φ` with `m` clauses, `occ` literal occurrences and variables below `n`):

* `step_local`: every label of the histories has a map local on its footprint, of size `≤ max K 2`;
* `card_U`: all footprints lie in a set of at most `n + m |C'| + 1` cells;
* `length_pre`: each history has `n + occ + m (|ω| + 1) + 2` labels;
* `andFace_instance`: so the histories are an instance of the step model, deletion-equivalent iff `φ` is
  unsatisfiable: with (M5), Theorem 35's coNP-hardness in the cost model, for a fixed word `ω`.
* `affHard_instance`: Proposition 36, the affine map `A` with the helpers: footprint `≤ 3`, at most `n + 5m + 1`
  cells over `GF(2)`.
* `cor32_instance` (Corollary 32): the gate on two cells over three values: footprint `≤ 2`, at most `n + 2m + 1`
  cells, and a single observed cell suffices (`cor32_delEq_w_iff`).
-/

namespace DeletionEquivalence.AndFace

open Classical DeletionEquivalence

variable {D : Type*} {C' Lω : Type*} {σω : Lω → (C' → D) → (C' → D)} {ω : List Lω} (W : Face σω ω) (z₀ z₁ : D)
  (φ : CNF) (fpω : Lω → Finset C')

/-- The footprint of each label. -/
noncomputable def fp : Lbl Lω → Finset (Cell C')
  | .X i => {.V i}
  | .lit j idx => {.V (lit φ j idx).1, .S j W.p}
  | .T 0 => {.S 0 W.q}
  | .T (j + 1) => {.S j W.a, .S (j + 1) W.q}
  | .G j l => (fpω l).image (.S j)
  | .Y => {.S (φ.length - 1) W.a, .w}
  | .Z => {.w}

lemma S_inj (j : ℕ) : Function.Injective (Cell.S (C' := C') j) := fun a b h => by cases h; rfl

lemma card_fp (K : ℕ) (hK : ∀ l ∈ ω, (fpω l).card ≤ K) (l : Lbl Lω) (hl : ∀ j l', l = .G j l' → l' ∈ ω) :
    (fp W φ fpω l).card ≤ max K 2 := by
  cases l with
  | X i => simp [fp]
  | lit j idx => exact le_trans (Finset.card_le_two) (le_max_right _ _)
  | T j => cases j with
    | zero => simp [fp]
    | succ j => exact le_trans (Finset.card_le_two) (le_max_right _ _)
  | G j l' =>
    simp only [fp]
    rw [Finset.card_image_of_injective _ (S_inj j)]
    exact le_trans (hK l' (hl j l' rfl)) (le_max_left _ _)
  | Y => exact le_trans (Finset.card_le_two) (le_max_right _ _)
  | Z => simp [fp]

/-- **Every step of the histories is local on its footprint.** -/
theorem step_local (hω : ∀ l ∈ ω, LocalOn (σω l) (fpω l)) (l : Lbl Lω) (hl : ∀ j l', l = .G j l' → l' ∈ ω) :
    LocalOn (step W z₀ z₁ φ l) (fp W φ fpω l) := by
  cases l with
  | X i =>
    have e : step W z₀ z₁ φ (.X i) = fun s => Function.update s (.V i) z₁ := rfl
    rw [e]; exact localOn_update _ _
  | lit j idx =>
    have e : step W z₀ z₁ φ (.lit j idx) = fun s =>
        if decide (s (.V (lit φ j idx).1) = z₁) = (lit φ j idx).2 then Function.update s (.S j W.p) (W.x W.p)
        else s := rfl
    rw [e]
    convert localOn_update_if (U := fp W φ fpω (.lit j idx))
      (fun s : Cell C' → D => decide (s (.V (lit φ j idx).1) = z₁) = (lit φ j idx).2) _ (W.x W.p)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (fun s s' h => by rw [h (.V (lit φ j idx).1) (Finset.mem_insert_self _ _)]) using 1
    funext s; congr
  | T j => cases j with
    | zero =>
      have e : step W z₀ z₁ φ (.T 0) = fun s => Function.update s (.S 0 W.q) (W.x W.q) := rfl
      rw [e]; exact localOn_update _ _
    | succ j =>
      have e : step W z₀ z₁ φ (.T (j + 1)) = fun s =>
          if s (.S j W.a) = W.v then Function.update s (.S (j + 1) W.q) (W.x W.q) else s := rfl
      rw [e]
      exact localOn_update_if (fun s : Cell C' → D => s (.S j W.a) = W.v) _ _ _ (by simp [fp])
        (fun s s' h => by rw [h (.S j W.a) (by simp [fp])])
  | G j l' =>
    have hl' := hω l' (hl j l' rfl)
    refine ⟨fun s c hc => ?_, fun s s' h c hc => ?_⟩
    · cases c with
      | S j' t =>
        by_cases e : j' = j
        · subst e
          have ht : t ∉ fpω l' := fun ht => hc (by simp [fp, ht])
          simp only [step, if_true]
          exact hl'.1 _ t ht
        · simp [step, e]
      | V i => rfl
      | w => rfl
    · simp only [fp, Finset.mem_image] at hc
      obtain ⟨t, ht, rfl⟩ := hc
      simp only [step, if_true]
      exact hl'.2 _ _ (fun t' ht' => h _ (by simp [fp, ht'])) t ht
  | Y =>
    have e : step W z₀ z₁ φ .Y = fun s =>
        if s (.S (φ.length - 1) W.a) = W.v then Function.update s .w z₁ else s := rfl
    rw [e]
    exact localOn_update_if (fun s : Cell C' → D => s (.S (φ.length - 1) W.a) = W.v) _ _ _ (by simp [fp])
      (fun s s' h => by rw [h (.S (φ.length - 1) W.a) (by simp [fp])])
  | Z =>
    have e : step W z₀ z₁ φ .Z = fun s => Function.update s .w z₀ := rfl
    rw [e]; exact localOn_update _ _

variable [Fintype C']

/-- The cells of the instance. -/
noncomputable def U (n m : ℕ) : Finset (Cell C') :=
  (Finset.range n).image .V ∪ (Finset.range m ×ˢ Finset.univ).image (fun p => Cell.S p.1 p.2) ∪ {.w}

lemma card_U (n m : ℕ) : (U n m : Finset (Cell C')).card ≤ n + m * Fintype.card C' + 1 := by
  unfold U
  refine le_trans (Finset.card_union_le _ _) ?_
  refine add_le_add (le_trans (Finset.card_union_le _ _) (add_le_add ?_ ?_)) (by simp)
  · exact le_trans Finset.card_image_le (by simp)
  · exact le_trans Finset.card_image_le (by simp [Finset.card_product])

omit [Fintype C'] in
lemma length_lits : (lits φ : List (Lbl Lω)).length = (φ.map List.length).sum := by
  unfold lits
  rw [List.length_flatMap]
  simp only [List.length_map, List.length_range]
  induction φ with
  | nil => rfl
  | cons cl φ ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [List.getD_cons_zero, List.map_cons, List.sum_cons]
    congr 1

omit [Fintype C'] in
/-- **Size of each history**: `n + occ + m (|ω| + 1) + 2` labels. -/
theorem length_pre (n : ℕ) :
    (pre ω φ n ++ [Lbl.Y, Lbl.Z]).length = n + (φ.map List.length).sum + φ.length * (ω.length + 1) + 2 := by
  simp only [pre, xs, chain, List.length_append, List.length_map, List.length_range, length_lits,
    List.length_flatMap, List.length_cons, List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]

omit [Fintype C'] in
lemma lit_mem (j idx : ℕ) (hj : j < φ.length) (hidx : idx < (φ.getD j []).length) : lit φ j idx ∈ φ.getD j [] := by
  unfold lit
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hidx ⊢
  rw [List.getElem?_eq_getElem hidx, Option.getD_some]
  exact List.getElem_mem hidx

omit [Fintype C'] in
lemma getD_mem (j : ℕ) (hj : j < φ.length) : φ.getD j [] ∈ φ := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact List.getElem_mem hj

/-- The labels of the histories, and the copies of `ω` among them. -/
lemma mem_hist (n : ℕ) (l : Lbl Lω) (hl : l ∈ (pre ω φ n ++ [Lbl.Y, Lbl.Z]) ++ (pre ω φ n ++ [Lbl.Z, Lbl.Y])) :
    l ∈ pre ω φ n ++ [Lbl.Y, Lbl.Z] := by
  rcases List.mem_append.mp hl with h | h
  · exact h
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto

omit [Fintype C'] in
lemma G_mem (n : ℕ) (l : Lbl Lω) (hl : l ∈ pre ω φ n ++ [Lbl.Y, Lbl.Z]) : ∀ j l', l = .G j l' → l' ∈ ω ∧ j < φ.length := by
  rintro j l' rfl
  simp only [pre, xs, lits, chain, List.mem_append, List.mem_map, List.mem_flatMap, List.mem_cons, List.mem_range,
    List.not_mem_nil, or_false, reduceCtorEq, false_and, exists_false, false_or, Lbl.G.injEq] at hl
  rcases hl with h | ⟨j', hj', l'', hl'', rfl, rfl⟩
  · simp at h
  · exact ⟨hl'', hj'⟩

/-- Every footprint of a label of the histories lies in `U`. -/
theorem fp_sub (hφ : φ ≠ []) (n : ℕ) (hn : ∀ cl ∈ φ, ∀ l ∈ cl, l.1 < n) :
    ∀ l ∈ (pre ω φ n ++ [Lbl.Y, Lbl.Z]) ++ (pre ω φ n ++ [Lbl.Z, Lbl.Y]), fp W φ fpω l ⊆ U n φ.length := by
  have hm : 0 < φ.length := List.length_pos_iff.mpr hφ
  have hS : ∀ j t, j < φ.length → (Cell.S j t : Cell C') ∈ U n φ.length := fun j t hj => by
    simp only [U, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_univ,
      and_true]
    exact Or.inl (Or.inr ⟨(j, t), hj, rfl⟩)
  intro l hl'
  have hl := mem_hist φ n l hl'
  have hG := G_mem φ n l hl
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
    · exact hS j W.p hj
  · simp only [chain, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map] at hl
    obtain ⟨j, hj, rfl | ⟨l', -, rfl⟩⟩ := hl
    · intro c hc
      cases j with
      | zero =>
        simp only [fp, Finset.mem_singleton] at hc; subst hc; exact hS 0 W.q hj
      | succ j =>
        simp only [fp, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact hS j W.a (by omega)
        · exact hS (j + 1) W.q hj
    · intro c hc
      simp only [fp, Finset.mem_image] at hc
      obtain ⟨t, -, rfl⟩ := hc
      exact hS j t hj
  · subst hl
    intro c hc; simp only [fp, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl
    · exact hS _ W.a (by omega)
    · simp [U]
  · subst hl
    intro c hc; simp only [fp, Finset.mem_singleton] at hc; subst hc; simp [U]

/-- **Theorem 35 in the step model**: for a fixed duplicate-free word whose steps are local on at most `K` cells, the
gadget is an instance with at most `n + m |C'| + 1` cells, histories of `n + occ + m (|ω| + 1) + 2` labels and
footprint `≤ max K 2`, deletion-equivalent iff `φ` is unsatisfiable. -/
theorem andFace_instance [Nonempty D] (hωn : ω.Nodup) (K : ℕ) (hω : ∀ l ∈ ω, LocalOn (σω l) (fpω l))
    (hK : ∀ l ∈ ω, (fpω l).card ≤ K) (hz : z₀ ≠ z₁) (hφ : φ ≠ []) (n : ℕ) (hn : ∀ cl ∈ φ, ∀ l ∈ cl, l.1 < n) :
    ∃ stepOf : Lbl Lω → Σ k', Step (U n φ.length : Finset (Cell C')) D k',
      (U n φ.length : Finset (Cell C')).card ≤ n + φ.length * Fintype.card C' + 1 ∧
      (pre ω φ n ++ [Lbl.Y, Lbl.Z]).length = n + (φ.map List.length).sum + φ.length * (ω.length + 1) + 2 ∧
      (∀ l ∈ (pre ω φ n ++ [Lbl.Y, Lbl.Z]) ++ (pre ω φ n ++ [Lbl.Z, Lbl.Y]), (stepOf l).1 ≤ max K 2) ∧
      (DelEq (fun l => (stepOf l).2.act) id (fun c => init W z₀ c) (pre ω φ n ++ [Lbl.Y, Lbl.Z])
        (pre ω φ n ++ [Lbl.Z, Lbl.Y]) ↔ ¬ Sat φ) := by
  obtain ⟨stepOf, hk, hiff⟩ := instance_of_local (step W z₀ z₁ φ) (fp W φ fpω) (U n φ.length) (max K 2)
    (init W z₀) _ _
    (fun l hl => step_local W z₀ z₁ φ fpω hω l (fun j l' e => (G_mem φ n l (mem_hist φ n l hl) j l' e).1))
    (fp_sub W φ fpω hφ n hn)
    (fun l hl => card_fp W φ fpω K hK l (fun j l' e => (G_mem φ n l (mem_hist φ n l hl) j l' e).1))
  exact ⟨stepOf, card_U n φ.length, length_pre φ n, hk,
    hiff.symm.trans (andFace_delEq_iff W z₀ z₁ φ hωn hz hφ n hn)⟩

end DeletionEquivalence.AndFace

namespace DeletionEquivalence.AffHard

open Classical DeletionEquivalence

/-- **Proposition 36 in the step model**: the affine map `A` with the helpers gives, for every CNF, an instance over
`GF(2)` with at most `n + 5m + 1` cells, histories of `n + occ + 4m + 2` labels and footprint `≤ 3`,
deletion-equivalent iff `φ` is unsatisfiable. -/
theorem affHard_instance (φ : AndFace.CNF) (hφ : φ ≠ []) (n : ℕ) (hn : ∀ cl ∈ φ, ∀ l ∈ cl, l.1 < n) :
    ∃ stepOf : AndFace.Lbl (Fin 3) → Σ k', Step (AndFace.U n φ.length : Finset (AndFace.Cell (Fin 5))) (ZMod 2) k',
      (AndFace.U n φ.length : Finset (AndFace.Cell (Fin 5))).card ≤ n + φ.length * 5 + 1 ∧
      (AndFace.pre ω φ n ++ [AndFace.Lbl.Y, AndFace.Lbl.Z]).length =
        n + (φ.map List.length).sum + φ.length * 4 + 2 ∧
      (∀ l ∈ (AndFace.pre ω φ n ++ [AndFace.Lbl.Y, AndFace.Lbl.Z]) ++
        (AndFace.pre ω φ n ++ [AndFace.Lbl.Z, AndFace.Lbl.Y]), (stepOf l).1 ≤ 3) ∧
      (DelEq (fun l => (stepOf l).2.act) id (fun c => AndFace.init face 0 c)
        (AndFace.pre ω φ n ++ [AndFace.Lbl.Y, AndFace.Lbl.Z])
        (AndFace.pre ω φ n ++ [AndFace.Lbl.Z, AndFace.Lbl.Y]) ↔ ¬ AndFace.Sat φ) := by
  let fpA : Fin 3 → Finset (Fin 5) := fun l =>
    if l = 0 then Finset.univ.image st1.S else if l = 1 then Finset.univ.image st2.S else Finset.univ.image st3.S
  have hloc : ∀ l ∈ ω, LocalOn (σω l) (fpA l) := by
    intro l _
    fin_cases l
    · exact Step.act_local st1
    · exact Step.act_local st2
    · exact Step.act_local st3
  have hK : ∀ l ∈ ω, (fpA l).card ≤ 3 := by
    intro l _
    fin_cases l
    · exact le_trans Finset.card_image_le (by simp)
    · exact le_trans Finset.card_image_le (by simp)
    · exact le_trans Finset.card_image_le (by simp)
  obtain ⟨stepOf, hU, hlen, hk, hiff⟩ := AndFace.andFace_instance face 0 1 φ fpA (by decide) 3
    hloc hK (by decide) hφ n hn
  exact ⟨stepOf, by simpa using hU, by simpa [ω] using hlen, fun l hl => by simpa using hk l hl, hiff⟩

end DeletionEquivalence.AffHard

namespace DeletionEquivalence.Helpers

open Classical DeletionEquivalence

/-- **Corollary 32 in the step model**: the gate on two cells over three values gives an instance with at most
`n + 2m + 1` cells, histories of `n + occ + 2m + 2` labels and footprint `≤ 2`, deletion-equivalent iff `φ` is
unsatisfiable. -/
theorem cor32_instance (φ : AndWitness.CNF) (hφ : φ ≠ []) (n : ℕ) (hn : ∀ cl ∈ φ, ∀ l ∈ cl, l.1 < n) :
    ∃ stepOf : AndWitness.Lbl → Σ k', Step (AndWitness.U n φ.length : Finset (AndWitness.Cell 2)) (Fin 3) k',
      (AndWitness.U n φ.length : Finset (AndWitness.Cell 2)).card ≤ n + φ.length * 2 + 1 ∧
      (AndWitness.pre φ n ++ [AndWitness.Lbl.Y, AndWitness.Lbl.Z]).length =
        n + (φ.map List.length).sum + 2 * φ.length + 2 ∧
      (∀ l ∈ (AndWitness.pre φ n ++ [AndWitness.Lbl.Y, AndWitness.Lbl.Z]) ++
        (AndWitness.pre φ n ++ [AndWitness.Lbl.Z, AndWitness.Lbl.Y]), (stepOf l).1 ≤ 2) ∧
      (DelEq (fun l => (stepOf l).2.act) id (fun c => AndWitness.init cor32_witness 0 c)
        (AndWitness.pre φ n ++ [AndWitness.Lbl.Y, AndWitness.Lbl.Z])
        (AndWitness.pre φ n ++ [AndWitness.Lbl.Z, AndWitness.Lbl.Y]) ↔ ¬ AndWitness.Sat φ) :=
  AndWitness.andWitness_instance cor32_witness 0 1 φ (by decide) hφ n hn

end DeletionEquivalence.Helpers
