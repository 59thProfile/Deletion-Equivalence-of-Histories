import DeletionEquivalence.ClosureC
import DeletionEquivalence.Core

/-!
# The cylinder algorithm (paper, Theorem "Polynomial algorithm", items 1 to 3)

A cylinder is a partial assignment `π : C → Option D`; its width is the size of its domain. For a step `σ = (S, f)`,
`reg σ π` is `{π}` if `π` fixes no footprint cell, and otherwise `{ρ ∪ τ̂ : τ ∈ Cov(f, L, α)}`, where `ρ` is `π` off
the footprint, `L` and `α` are the footprint positions `π` fixes and their values, and `Cov(f, L, α)` is the set of
local cylinders of width `≤ |L|` inside `Q_{f,L,α}`. The algorithm maps a target set `T` of cylinders backwards along
the word: `T_i = ⋃_{π ∈ T_{i+1}} reg σ_i π`.

Proved here, for a finite cell set `C` (`N = |C|`) and a finite nonempty domain `D` (`d = |D|`):
1. `alg_cover`, `alg_reach`: the union of `T_1` is exactly the set from which some subsequence reaches the target,
   when every step satisfies `W_{min(w, k_σ - 1)}` and the target cylinders have width `≤ w`;
2. `alg_width`, `card_alg_le`, `Mw_eq`, `Mw_le`: every cylinder has width `≤ w`, so `|T_i| ≤ M_w`, where
   `M_w = Σ_{j ≤ w} C(N, j) d^j ≤ (N d + 1)^w`;
3. `gen_le`: the procedure generates at most `|T| + n M_w (d + 1)^k` cylinders, `k` the largest footprint.
The running time (dictionary operations, the `Cov` tables) is not formalized.
-/

namespace DeletionEquivalence

open Classical

variable {C D : Type*}

/-- A cylinder: a partial assignment of values to cells. -/
abbrev Cy (C D : Type*) := C → Option D

/-- The states a cylinder contains. -/
def cyl (π : Cy C D) : Set (C → D) := {s | ∀ c v, π c = some v → s c = v}

/-- A local cylinder's states. -/
def lcyl {k : ℕ} (τ : Fin k → Option D) : Set (Fin k → D) := {x | ∀ j v, τ j = some v → x j = v}

/-- Width of a local cylinder. -/
noncomputable def lwidth {k : ℕ} (τ : Fin k → Option D) : ℕ := (Finset.univ.filter (fun j => (τ j).isSome)).card

/-- The states covered by a set of cylinders. -/
def cover (T : Finset (Cy C D)) : Set (C → D) := {s | ∃ π ∈ T, s ∈ cyl π}

section Alg

variable [Fintype C] [Fintype D] [Nonempty D]

/-- Domain of a cylinder. -/
noncomputable def dom (π : Cy C D) : Finset C := Finset.univ.filter (fun c => (π c).isSome)

lemma mem_dom (π : Cy C D) (c : C) : c ∈ dom π ↔ (π c).isSome := by
  unfold dom; rw [Finset.mem_filter]; simp

/-- Width of a cylinder. -/
noncomputable def width (π : Cy C D) : ℕ := (dom π).card

variable {k : ℕ}

/-- Footprint positions a cylinder fixes. -/
noncomputable def Lof (σ : Step C D k) (π : Cy C D) : Finset (Fin k) :=
  Finset.univ.filter (fun j => (π (σ.S j)).isSome)

/-- Their values. -/
noncomputable def αof (σ : Step C D k) (π : Cy C D) : Fin k → D :=
  fun j => (π (σ.S j)).getD (Classical.arbitrary D)

/-- The cylinder off the footprint. -/
noncomputable def ρof (σ : Step C D k) (π : Cy C D) : Cy C D :=
  fun c => if ∃ j, σ.S j = c then none else π c

/-- Lift a local cylinder onto the footprint, keeping `ρ` elsewhere. -/
noncomputable def lift (σ : Step C D k) (ρ : Cy C D) (τ : Fin k → Option D) : Cy C D :=
  fun c => if h : ∃ j, σ.S j = c then τ h.choose else ρ c

/-- `Cov(f, L, α)`: local cylinders of width `≤ |L|` inside `Q_{f,L,α}`. -/
noncomputable def Cov (f : (Fin k → D) → (Fin k → D)) (L : Finset (Fin k)) (α : Fin k → D) :
    Finset (Fin k → Option D) :=
  Finset.univ.filter (fun τ => lwidth τ ≤ L.card ∧ lcyl τ ⊆ Qset f L α)

/-- `reg_σ(π)`. -/
noncomputable def reg (σ : Step C D k) (π : Cy C D) : Finset (Cy C D) :=
  if Lof σ π = ∅ then {π} else (Cov σ.f (Lof σ π) (αof σ π)).image (lift σ (ρof σ π))

lemma lift_S (σ : Step C D k) (ρ : Cy C D) (τ : Fin k → Option D) (j : Fin k) :
    lift σ ρ τ (σ.S j) = τ j := by
  have h : ∃ j', σ.S j' = σ.S j := ⟨j, rfl⟩
  simp only [lift, h, dite_true]
  rw [σ.inj h.choose_spec]

lemma lift_out (σ : Step C D k) (ρ : Cy C D) (τ : Fin k → Option D) (c : C) (hc : ¬ ∃ j, σ.S j = c) :
    lift σ ρ τ c = ρ c := by
  simp only [lift, hc, dite_false]

/-- Membership in `cyl ρ` reads only cells off the footprint. -/
def offOK (σ : Step C D k) (π : Cy C D) (s : C → D) : Prop :=
  ∀ c v, (¬ ∃ j, σ.S j = c) → π c = some v → s c = v

lemma mem_cyl_iff (σ : Step C D k) (π : Cy C D) (s : C → D) :
    s ∈ cyl π ↔ offOK σ π s ∧ ∀ j ∈ Lof σ π, s (σ.S j) = αof σ π j := by
  constructor
  · intro h
    refine ⟨fun c v _ hv => h c v hv, fun j hj => ?_⟩
    simp only [Lof, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hj
    obtain ⟨v, hv⟩ := hj
    simp only [αof, hv, Option.getD_some]; exact h _ v hv
  · rintro ⟨h1, h2⟩ c v hv
    by_cases hc : ∃ j, σ.S j = c
    · obtain ⟨j, rfl⟩ := hc
      have hj : j ∈ Lof σ π := by simp [Lof, hv]
      have := h2 j hj
      simp only [αof, hv, Option.getD_some] at this; exact this
    · exact h1 c v hc hv

lemma offOK_act (σ : Step C D k) (π : Cy C D) (s : C → D) : offOK σ π (σ.act s) ↔ offOK σ π s := by
  constructor
  · intro h c v hc hv
    have := h c v hc hv
    rwa [σ.act_out s c (fun j hj => hc ⟨j, hj⟩)] at this
  · intro h c v hc hv
    rw [σ.act_out s c (fun j hj => hc ⟨j, hj⟩)]; exact h c v hc hv

lemma regress_cyl (σ : Step C D k) (π : Cy C D) :
    regress σ.act (cyl π) = {s | offOK σ π s ∧ s ∘ σ.S ∈ Qset σ.f (Lof σ π) (αof σ π)} := by
  ext s
  simp only [regress, Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, mem_cyl_iff σ π, offOK_act,
    Qset, Function.comp, σ.act_S]
  tauto

lemma mem_cyl_lift (σ : Step C D k) (π : Cy C D) (τ : Fin k → Option D) (s : C → D) :
    s ∈ cyl (lift σ (ρof σ π) τ) ↔ offOK σ π s ∧ s ∘ σ.S ∈ lcyl τ := by
  constructor
  · intro h
    refine ⟨fun c v hc hv => h c v (by rw [lift_out σ _ τ c hc]; simp [ρof, hc, hv]), fun j v hv => ?_⟩
    exact h (σ.S j) v (by rw [lift_S]; exact hv)
  · rintro ⟨h1, h2⟩ c v hv
    by_cases hc : ∃ j, σ.S j = c
    · obtain ⟨j, rfl⟩ := hc
      rw [lift_S] at hv; exact h2 j v hv
    · rw [lift_out σ _ τ c hc] at hv
      simp only [ρof, hc, if_false] at hv
      exact h1 c v hc hv

lemma card_Lof_add (σ : Step C D k) (π : Cy C D) : (dom (ρof σ π)).card + (Lof σ π).card ≤ width π := by
  have hdisj : Disjoint (dom (ρof σ π)) ((Lof σ π).image σ.S) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    simp only [Finset.mem_image] at hc'
    obtain ⟨j, _, rfl⟩ := hc'
    have hex : ∃ j', σ.S j' = σ.S j := ⟨j, rfl⟩
    rw [mem_dom, ρof, if_pos hex] at hc
    simp at hc
  have hsub : dom (ρof σ π) ∪ (Lof σ π).image σ.S ⊆ dom π := by
    intro c hc
    rcases Finset.mem_union.mp hc with hc | hc
    · rw [mem_dom, ρof] at hc
      rw [mem_dom]
      split_ifs at hc with h
      · simp at hc
      · exact hc
    · simp only [Finset.mem_image, Lof, Finset.mem_filter, Finset.mem_univ, true_and] at hc
      obtain ⟨j, hj, rfl⟩ := hc
      rw [mem_dom]; exact hj
  have := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ σ.inj] at this
  exact this

lemma width_lift_le (σ : Step C D k) (π : Cy C D) (τ : Fin k → Option D) :
    width (lift σ (ρof σ π) τ) ≤ (dom (ρof σ π)).card + lwidth τ := by
  have hsub : dom (lift σ (ρof σ π) τ) ⊆
      dom (ρof σ π) ∪ (Finset.univ.filter (fun j => (τ j).isSome)).image σ.S := by
    intro c hc
    simp only [dom, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    by_cases hS : ∃ j, σ.S j = c
    · obtain ⟨j, rfl⟩ := hS
      rw [lift_S] at hc
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (by simpa using hc))
    · rw [lift_out σ _ τ c hS] at hc
      exact Finset.mem_union_left _ (by simpa [dom] using hc)
  calc width (lift σ (ρof σ π) τ) ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := by gcongr; exact Finset.card_image_le

/-- Every cylinder `reg` produces is no wider than its input. -/
lemma width_reg_le (σ : Step C D k) (π : Cy C D) : ∀ π' ∈ reg σ π, width π' ≤ width π := by
  intro π' hπ'
  unfold reg at hπ'
  split_ifs at hπ' with hL
  · rw [Finset.mem_singleton.mp hπ']
  · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hπ'
    have hw : lwidth τ ≤ (Lof σ π).card := (Finset.mem_filter.mp hτ).2.1
    have := width_lift_le σ π τ
    have := card_Lof_add σ π
    omega

/-- `reg` is exact: its cylinders cover exactly `ψ_σ(cyl π)`, if `f` satisfies `W_{min(w,k-1)}` and
`width π ≤ w`. -/
lemma cover_reg (σ : Step C D k) (w : ℕ) (hW : SatWs (min w (k - 1)) σ.f) (π : Cy C D)
    (hπ : width π ≤ w) : cover (reg σ π) = regress σ.act (cyl π) := by
  rw [regress_cyl]
  ext s
  simp only [cover, Set.mem_ofPred_eq]
  unfold reg
  split_ifs with hL
  · simp only [Finset.mem_singleton, exists_eq_left, mem_cyl_iff σ π, hL, Finset.notMem_empty,
      IsEmpty.forall_iff, implies_true, and_true, Qset]
    simp
  · constructor
    · rintro ⟨π', hπ', hs⟩
      obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.mp hπ'
      rw [mem_cyl_lift] at hs
      exact ⟨hs.1, (Finset.mem_filter.mp hτ).2.2 hs.2⟩
    · rintro ⟨h1, h2⟩
      have hLw : (Lof σ π).card ≤ w := by have := card_Lof_add σ π; omega
      obtain ⟨T, hT, hy⟩ := satWs_at hW (Lof σ π) hLw (αof σ π) (s ∘ σ.S) h2
      let τ : Fin k → Option D := fun j => if j ∈ T then some (s (σ.S j)) else none
      have hτw : lwidth τ = T.card := by
        unfold lwidth; congr 1; ext j; simp [τ]
      have hτc : lcyl τ ⊆ Qset σ.f (Lof σ π) (αof σ π) := by
        intro y hyτ
        apply hy y
        intro j hj
        exact (hyτ j _ (by simp [τ, hj])).symm
      refine ⟨lift σ (ρof σ π) τ, Finset.mem_image.mpr ⟨τ, ?_, rfl⟩, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hτc⟩
      · rw [mem_cyl_lift]
        refine ⟨h1, fun j v hv => ?_⟩
        simp only [τ] at hv
        split_ifs at hv
        simpa using hv

/-- The algorithm: map the target backwards along the word. -/
noncomputable def alg : List (Σ k, Step C D k) → Finset (Cy C D) → Finset (Cy C D)
  | [], T => T
  | σ :: steps, T => (alg steps T).biUnion (reg σ.2)

/-- **Item 2, width**: every cylinder the algorithm produces has width `≤ w`. -/
theorem alg_width (steps : List (Σ k, Step C D k)) (T : Finset (Cy C D)) (w : ℕ)
    (hT : ∀ π ∈ T, width π ≤ w) : ∀ π ∈ alg steps T, width π ≤ w := by
  induction steps with
  | nil => exact hT
  | cons σ steps ih =>
    intro π hπ
    obtain ⟨π₀, h₀, hπ⟩ := Finset.mem_biUnion.mp hπ
    exact le_trans (width_reg_le σ.2 π₀ π hπ) (ih π₀ h₀)

lemma regress_cover_union {S : Type*} (f : S → S) {ι : Type*} (I : Finset ι) (P : ι → Set S) :
    regress f {s | ∃ i ∈ I, s ∈ P i} = {s | ∃ i ∈ I, s ∈ regress f (P i)} := by
  ext s; simp only [regress, Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    · exact ⟨i, hi, Or.inl h⟩
    · exact ⟨i, hi, Or.inr h⟩
  · rintro ⟨i, hi, h | h⟩
    · exact Or.inl ⟨i, hi, h⟩
    · exact Or.inr ⟨i, hi, h⟩

/-- **Item 1, exactness**: the cylinders of `T_1` cover exactly the regressed target. -/
theorem alg_cover (steps : List (Σ k, Step C D k)) (w : ℕ)
    (hW : ∀ σ ∈ steps, SatWs (min w (σ.1 - 1)) σ.2.f) (T : Finset (Cy C D)) (hT : ∀ π ∈ T, width π ≤ w) :
    cover (alg steps T) = steps.foldr (fun σ Q => regress σ.2.act Q) (cover T) := by
  induction steps with
  | nil => rfl
  | cons σ steps ih =>
    have ih' := ih (fun τ hτ => hW τ (by simp [hτ]))
    simp only [List.foldr_cons, alg]
    rw [← ih', cover, cover, regress_cover_union]
    ext s
    simp only [Set.mem_ofPred_eq, Finset.mem_biUnion]
    constructor
    · rintro ⟨π', ⟨π, hπ, hπ'⟩, hs⟩
      refine ⟨π, hπ, ?_⟩
      rw [← cover_reg σ.2 w (hW σ (by simp)) π (alg_width steps T w hT π hπ)]
      exact ⟨π', hπ', hs⟩
    · rintro ⟨π, hπ, hs⟩
      rw [← cover_reg σ.2 w (hW σ (by simp)) π (alg_width steps T w hT π hπ)] at hs
      obtain ⟨π', hπ', hs'⟩ := hs
      exact ⟨π', ⟨π, hπ, hπ'⟩, hs'⟩

/-- **Item 1, the decision**: for a duplicate-free word of labels, some subsequence reaches the target iff `s₀`
lies in a cylinder of `T_1`. -/
theorem alg_reach {L : Type*} (stepOf : L → Σ k, Step C D k) (u : List L) (hn : u.Nodup) (w : ℕ)
    (hW : ∀ l ∈ u, SatWs (min w ((stepOf l).1 - 1)) (stepOf l).2.f) (T : Finset (Cy C D))
    (hT : ∀ π ∈ T, width π ≤ w) (s₀ : C → D) :
    Reach (fun l => (stepOf l).2.act) s₀ u (cover T) ↔ ∃ π ∈ alg (u.map stepOf) T, s₀ ∈ cyl π := by
  have h1 := reach_eq_regress (fun l => (stepOf l).2.act) (cover T) u hn
  have h2 := alg_cover (u.map stepOf) w (by
    intro σ hσ
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hσ
    exact hW l hl) T hT
  rw [List.foldr_map] at h2
  have : s₀ ∈ {s | Reach (fun l => (stepOf l).2.act) s u (cover T)} ↔ s₀ ∈ cover (alg (u.map stepOf) T) := by
    rw [h1, h2]
  exact this

/-! ## Counts -/

/-- `M_w`: the number of cylinders of width `≤ w`. -/
noncomputable def Mw (C D : Type*) [Fintype C] [Fintype D] (w : ℕ) : ℕ :=
  (Finset.univ.filter (fun π : Cy C D => width π ≤ w)).card

/-- **Item 2, the set bound**: `|T_i| ≤ M_w`. -/
theorem card_alg_le (steps : List (Σ k, Step C D k)) (T : Finset (Cy C D)) (w : ℕ)
    (hT : ∀ π ∈ T, width π ≤ w) : (alg steps T).card ≤ Mw C D w :=
  Finset.card_le_card (fun π hπ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, alg_width steps T w hT π hπ⟩)

lemma card_dom_eq (s : Finset C) :
    (Finset.univ.filter (fun π : Cy C D => dom π = s)).card = Fintype.card D ^ s.card := by
  let g : (s → D) → Cy C D := fun h c => if hc : c ∈ s then some (h ⟨c, hc⟩) else none
  have hg : Function.Injective g := by
    intro h h' e
    funext ⟨c, hc⟩
    have := congrFun e c
    simpa [g, hc] using this
  have : Finset.univ.filter (fun π : Cy C D => dom π = s) = Finset.univ.image g := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hd
      have hin : ∀ c, c ∈ s ↔ (π c).isSome := by
        intro c; rw [← hd]; simp [dom]
      refine ⟨fun c => (π c.1).get ((hin c.1).mp c.2), ?_⟩
      funext c
      by_cases hc : c ∈ s
      · simp [g, hc]
      · have : (π c).isSome = false := by
          have := (hin c).not.mp hc; simpa using this
        simp only [g, hc, dite_false]
        exact (Option.not_isSome_iff_eq_none.mp (by simp [this])).symm
    · rintro ⟨h, rfl⟩
      ext c; by_cases hc : c ∈ s <;> simp [dom, g, hc]
  rw [this, Finset.card_image_of_injective _ hg, Finset.card_univ, Fintype.card_fun, Fintype.card_coe]

lemma card_width_eq (j : ℕ) :
    (Finset.univ.filter (fun π : Cy C D => width π = j)).card = (Fintype.card C).choose j * Fintype.card D ^ j := by
  rw [Finset.card_eq_sum_card_fiberwise (f := dom) (t := Finset.powersetCard j Finset.univ)]
  · have : ∀ s ∈ Finset.powersetCard j (Finset.univ : Finset C),
        ((Finset.univ.filter (fun π : Cy C D => width π = j)).filter (fun π => dom π = s)).card =
          Fintype.card D ^ j := by
      intro s hs
      rw [Finset.mem_powersetCard] at hs
      rw [Finset.filter_filter, ← hs.2, ← card_dom_eq s]
      congr 1
      apply Finset.filter_congr
      intro π _
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨by simp only [width, h], h⟩
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]
  · intro π hπ
    rw [Finset.mem_coe, Finset.mem_filter] at hπ
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hπ.2⟩

/-- `M_w = Σ_{j ≤ w} C(N, j) d^j`. -/
theorem Mw_eq (w : ℕ) :
    Mw C D w = ∑ j ∈ Finset.range (w + 1), (Fintype.card C).choose j * Fintype.card D ^ j := by
  unfold Mw
  rw [Finset.card_eq_sum_card_fiberwise (f := width) (t := Finset.range (w + 1))]
  · refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [← card_width_eq j, Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro π _
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨by rw [h]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), h⟩
  · intro π hπ
    rw [Finset.mem_coe, Finset.mem_filter] at hπ
    rw [Finset.mem_coe]
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hπ.2)

/-- `M_w ≤ (N d + 1)^w`. -/
theorem Mw_le (w : ℕ) : Mw C D w ≤ (Fintype.card C * Fintype.card D + 1) ^ w := by
  rw [Mw_eq, add_pow]
  refine Finset.sum_le_sum (fun j hj => ?_)
  have hjw : j ≤ w := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  calc (Fintype.card C).choose j * Fintype.card D ^ j
      ≤ Fintype.card C ^ j * Fintype.card D ^ j := Nat.mul_le_mul_right _ (Nat.choose_le_pow _ _)
    _ = (Fintype.card C * Fintype.card D) ^ j := (mul_pow _ _ _).symm
    _ ≤ (Fintype.card C * Fintype.card D) ^ j * 1 ^ (w - j) * w.choose j := by
        rw [one_pow, mul_one]; exact Nat.le_mul_of_pos_right _ (Nat.choose_pos hjw)

lemma card_reg_le (σ : Step C D k) (π : Cy C D) : (reg σ π).card ≤ (Fintype.card D + 1) ^ k := by
  unfold reg
  split_ifs
  · simp only [Finset.card_singleton]; exact Nat.one_le_pow _ _ (Nat.succ_pos _)
  · calc _ ≤ (Cov σ.f (Lof σ π) (αof σ π)).card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin k → Option D)).card := Finset.card_le_univ _
      _ = (Fintype.card D + 1) ^ k := by
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin]

/-- The number of cylinders the procedure generates: the target, plus every `reg` output at every stage. -/
noncomputable def gen : List (Σ k, Step C D k) → Finset (Cy C D) → ℕ
  | [], T => T.card
  | σ :: steps, T => gen steps T + ∑ π ∈ alg steps T, (reg σ.2 π).card

/-- **Item 3**: the procedure generates at most `|T| + n M_w (d + 1)^k` cylinders, `k` the largest footprint. -/
theorem gen_le (steps : List (Σ k, Step C D k)) (k : ℕ) (hk : ∀ σ ∈ steps, σ.1 ≤ k) (T : Finset (Cy C D))
    (w : ℕ) (hT : ∀ π ∈ T, width π ≤ w) :
    gen steps T ≤ T.card + steps.length * (Mw C D w * (Fintype.card D + 1) ^ k) := by
  induction steps with
  | nil => simp [gen]
  | cons σ steps ih =>
    have ih' := ih (fun τ hτ => hk τ (by simp [hτ]))
    have hstage : ∑ π ∈ alg steps T, (reg σ.2 π).card ≤ Mw C D w * (Fintype.card D + 1) ^ k := by
      calc ∑ π ∈ alg steps T, (reg σ.2 π).card ≤ ∑ π ∈ alg steps T, (Fintype.card D + 1) ^ k :=
            Finset.sum_le_sum (fun π _ => le_trans (card_reg_le σ.2 π)
              (Nat.pow_le_pow_right (Nat.succ_pos _) (hk σ (by simp))))
        _ = (alg steps T).card * (Fintype.card D + 1) ^ k := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ _ := Nat.mul_le_mul_right _ (card_alg_le steps T w hT)
    simp only [gen, List.length_cons]
    nlinarith

end Alg

end DeletionEquivalence
