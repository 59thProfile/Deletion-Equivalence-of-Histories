import DeletionEquivalence.Budget
import DeletionEquivalence.Instance

/-!
# Theorem 39: size of the reduction, and a parameterized reduction in the step model

For the multicoloured-independent-set gadget of `Budget.lean` (vertices listed in `vs`, edges `E`, `k` colours):
every step is Boolean and local on at most 2 cells (`step_local`); all footprints lie in a set of at most
`|vs| + k + |E| + 2` cells (`card_U`); each history has `2|vs| + 2|E| + (k + |E|)(k + 1) + 2` labels
(`length_hist`); and (`budget_instance`) the two histories form an instance of the Boolean step model with footprint
`≤ 2` that is deletion-equivalent within budget `k` iff the graph has no multicoloured independent set.

The new parameter (the budget) is `k`, the old parameter, and the size is polynomial in `|vs| + |E| + k`: with (M5)
this is a parameterized reduction from multicoloured independent set to the complement of budgeted
deletion-equivalence, i.e. W[1]-hardness of the complement, in the cost model. The `XP` algorithm is `budgetT`.
Membership of the complement in W[1] is open in the paper and is not claimed.
-/

namespace DeletionEquivalence.Budget.MIS

open Classical DeletionEquivalence

variable {V : Type*} {k : ℕ} (colour : V → Fin k)

/-- The footprint of each label. -/
noncomputable def fp : Lbl V k → Finset (Cell V k)
  | .Q v => {.x v}
  | .C v => {.col (colour v), .x v}
  | .E1 p => {.e p, .x p.1}
  | .E2 p => {.e p, .x p.2}
  | .A γ _ => {.t, γ}
  | .Y => {.w, .t}
  | .Z => {.w}

lemma card_fp (l : Lbl V k) : (fp colour l).card ≤ 2 := by
  cases l <;> first | exact Finset.card_le_two | simp [fp]

/-- **Every step is local on its footprint, of size `≤ 2`.** -/
theorem step_local (l : Lbl V k) : LocalOn (step colour l) (fp colour l) := by
  cases l with
  | Q v => exact localOn_update_fn (U := fp colour (.Q v)) (.x v) (fun _ => false) (by simp [fp]) (fun _ _ _ => rfl)
  | C v =>
    exact localOn_update_fn (U := fp colour (.C v)) (.col (colour v)) (fun s => s (.col (colour v)) || s (.x v))
      (by simp [fp]) (fun s s' h => by rw [h (.col (colour v)) (by simp [fp]), h (.x v) (by simp [fp])])
  | E1 p =>
    exact localOn_update_fn (U := fp colour (.E1 p)) (.e p) (fun s => s (.e p) || !s (.x p.1))
      (by simp [fp]) (fun s s' h => by rw [h (.e p) (by simp [fp]), h (.x p.1) (by simp [fp])])
  | E2 p =>
    exact localOn_update_fn (U := fp colour (.E2 p)) (.e p) (fun s => s (.e p) || !s (.x p.2))
      (by simp [fp]) (fun s s' h => by rw [h (.e p) (by simp [fp]), h (.x p.2) (by simp [fp])])
  | A γ c =>
    exact localOn_update_fn (U := fp colour (.A γ c)) .t (fun s => s .t && s γ)
      (by simp [fp]) (fun s s' h => by rw [h .t (by simp [fp]), h γ (by simp [fp])])
  | Y =>
    exact localOn_update_fn (U := fp colour .Y) .w (fun s => s .w || s .t)
      (by simp [fp]) (fun s s' h => by rw [h .w (by simp [fp]), h .t (by simp [fp])])
  | Z => exact localOn_update_fn (U := fp colour .Z) .w (fun _ => false) (by simp [fp]) (fun _ _ _ => rfl)

/-- The cells of the instance. -/
noncomputable def U (vs : List V) (E : List (V × V)) : Finset (Cell V k) :=
  vs.toFinset.image .x ∪ Finset.univ.image .col ∪ E.toFinset.image .e ∪ {.t, .w}

lemma card_U (vs : List V) (E : List (V × V)) : (U vs E : Finset (Cell V k)).card ≤ vs.length + k + E.length + 2 := by
  unfold U
  have h1 : (vs.toFinset.image (Cell.x (k := k))).card ≤ vs.length :=
    le_trans Finset.card_image_le (List.toFinset_card_le _)
  have h2 : ((Finset.univ : Finset (Fin k)).image (Cell.col (V := V))).card ≤ k :=
    le_trans Finset.card_image_le (by simp)
  have h3 : (E.toFinset.image (Cell.e (k := k))).card ≤ E.length :=
    le_trans Finset.card_image_le (List.toFinset_card_le _)
  have h4 : ({Cell.t, Cell.w} : Finset (Cell V k)).card ≤ 2 := Finset.card_le_two
  have u1 := Finset.card_union_le (vs.toFinset.image (Cell.x (k := k))) (Finset.univ.image (Cell.col (V := V)))
  have u2 := Finset.card_union_le (vs.toFinset.image (Cell.x (k := k)) ∪ Finset.univ.image (Cell.col (V := V)))
    (E.toFinset.image Cell.e)
  have u3 := Finset.card_union_le (vs.toFinset.image (Cell.x (k := k)) ∪ Finset.univ.image (Cell.col (V := V)) ∪
    E.toFinset.image Cell.e) {Cell.t, Cell.w}
  omega

/-- **Size of each history**: `2|vs| + 2|E| + (k + |E|)(k + 1) + 2` labels. -/
theorem length_hist (vs : List V) (E : List (V × V)) :
    (pre vs E ++ [Lbl.Y, Lbl.Z] : List (Lbl V k)).length = 2 * vs.length + 2 * E.length + (k + E.length) * (k + 1) + 2 := by
  simp only [pre, edges, ands, checks, List.length_append, List.length_map, List.length_flatMap, List.length_cons,
    List.length_nil, List.length_finRange, List.map_const', List.sum_replicate, smul_eq_mul]
  ring

/-- Every footprint of a label of the histories lies in `U`. -/
theorem fp_sub (vs : List V) (E : List (V × V)) (hvs : ∀ v, v ∈ vs) :
    ∀ l ∈ (pre vs E ++ [Lbl.Y, Lbl.Z]) ++ (pre vs E ++ [Lbl.Z, Lbl.Y]), fp colour l ⊆ (U vs E : Finset (Cell V k)) := by
  have hx : ∀ v, (Cell.x v : Cell V k) ∈ U vs E := fun v => by simp [U, hvs v]
  have hcol : ∀ i, (Cell.col i : Cell V k) ∈ U vs E := fun i => by simp [U]
  have he : ∀ p ∈ E, (Cell.e p : Cell V k) ∈ U vs E := fun p hp => by simp [U, hp]
  have ht : (Cell.t : Cell V k) ∈ U vs E := by simp [U]
  have hw : (Cell.w : Cell V k) ∈ U vs E := by simp [U]
  have key : ∀ l ∈ (pre vs E ++ [Lbl.Y, Lbl.Z] : List (Lbl V k)), fp colour l ⊆ U vs E := by
    intro l hl
    simp only [pre, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with (((hl | hl) | hl) | hl) | hl | hl
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hl
      intro c hc; simp only [fp, Finset.mem_singleton] at hc; subst hc; exact hx v
    · obtain ⟨v, -, rfl⟩ := List.mem_map.mp hl
      intro c hc; simp only [fp, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact hcol _
      · exact hx v
    · simp only [edges, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hl
      obtain ⟨p, hp, rfl | rfl⟩ := hl
      · intro c hc; simp only [fp, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact he p hp
        · exact hx _
      · intro c hc; simp only [fp, Finset.mem_insert, Finset.mem_singleton] at hc
        rcases hc with rfl | rfl
        · exact he p hp
        · exact hx _
    · simp only [ands, List.mem_flatMap, List.mem_map] at hl
      obtain ⟨γ, hγ, c, -, rfl⟩ := hl
      intro c' hc; simp only [fp, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact ht
      · simp only [checks, List.mem_append, List.mem_map] at hγ
        rcases hγ with ⟨i, -, rfl⟩ | ⟨p, hp, rfl⟩
        · exact hcol i
        · exact he p hp
    · subst hl; intro c hc; simp only [fp, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl
      · exact hw
      · exact ht
    · subst hl; intro c hc; simp only [fp, Finset.mem_singleton] at hc; subst hc; exact hw
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact key l h
  · apply key
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    tauto

/-- **Theorem 39 in the step model**: a Boolean instance with at most `|vs| + k + |E| + 2` cells, histories of
`2|vs| + 2|E| + (k + |E|)(k + 1) + 2` labels, footprint `≤ 2` and budget `k`, deletion-equivalent within budget
`k` iff there is no multicoloured independent set. -/
theorem budget_instance (vs : List V) (E : List (V × V)) (hvs : ∀ v, v ∈ vs) :
    ∃ stepOf : Lbl V k → Σ k', Step (U vs E : Finset (Cell V k)) Bool k',
      (U vs E : Finset (Cell V k)).card ≤ vs.length + k + E.length + 2 ∧
      (pre vs E ++ [Lbl.Y, Lbl.Z] : List (Lbl V k)).length =
        2 * vs.length + 2 * E.length + (k + E.length) * (k + 1) + 2 ∧
      (∀ l ∈ (pre vs E ++ [Lbl.Y, Lbl.Z]) ++ (pre vs E ++ [Lbl.Z, Lbl.Y]), (stepOf l).1 ≤ 2) ∧
      (DelEqB (fun l => (stepOf l).2.act) id (fun c : (U vs E : Finset (Cell V k)) => init c.1) (pre vs E ++ [Lbl.Y, Lbl.Z])
        (pre vs E ++ [Lbl.Z, Lbl.Y]) k ↔ ¬ MCIS colour E) := by
  obtain ⟨stepOf, hk, hiff⟩ := instance_of_local_budget (step colour) (fp colour) (U vs E) 2 init _ _
    (fun l _ => step_local colour l) (fp_sub colour vs E hvs) (fun l _ => card_fp colour l) k
  exact ⟨stepOf, card_U vs E, length_hist vs E, hk, hiff.symm.trans (budget_delEq_iff colour vs E hvs)⟩

end DeletionEquivalence.Budget.MIS
