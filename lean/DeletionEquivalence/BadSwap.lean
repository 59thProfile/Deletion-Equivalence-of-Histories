import DeletionEquivalence.Closure
import DeletionEquivalence.Core

/-!
# Proposition 17 (paper, "The bad-swap set as a DNF; tightness")

For steps `y, z` given as `Step`s (footprint and local map) on any cell type and any domain:

* `badSwap_disjoint`: if the footprints are disjoint, the steps commute, so `B(y,z) = ∅`.
* `badSwap_local`, `badSwap_inDw`: membership in `B(y,z)` depends only on the cells of `S_y ∪ S_z`, so `B(y,z)` is
  the union of the full assignments to those cells that lie in it, a union of cylinders of width `|S_y ∪ S_z|`.
* `badSwap_width3`: for footprints of size `≤ 2` that share a cell, that width is `≤ 3`.
* `example_B`, `example_not_D2`: the paper's example (`y` on cells `(1,2)`, `z` on `(2,3)`, both
  `(p,q) ↦ (0, p ∧ q)`) has `B = {(0,1,1)}`, which is not a union of cylinders of width `≤ 2`; so width 3 cannot be
  lowered.

The histogram over all 65,536 pairs (11,616 / 29,216 / 21,632 / 3,072) is an exhaustive computation and is not
formalized.
-/

namespace DeletionEquivalence.BadSwap

open Classical DeletionEquivalence

variable {C D : Type*} {k l : ℕ}

lemma act_out' (σ : Step C D k) (s : C → D) (c : C) (hc : c ∉ Set.range σ.S) : σ.act s c = s c :=
  σ.act_out s c (fun j hj => hc ⟨j, hj⟩)

/-- **Disjoint footprints commute.** -/
theorem commute_of_disjoint (y : Step C D k) (z : Step C D l) (h : ∀ i j, y.S i ≠ z.S j) (s : C → D) :
    z.act (y.act s) = y.act (z.act s) := by
  have hzy : ∀ t : C → D, (z.act t) ∘ y.S = t ∘ y.S := fun t => funext fun i =>
    z.act_out t (y.S i) (fun j e => h i j e.symm)
  have hyz : ∀ t : C → D, (y.act t) ∘ z.S = t ∘ z.S := fun t => funext fun j =>
    y.act_out t (z.S j) (fun i e => h i j e)
  funext c
  by_cases hy : ∃ i, y.S i = c
  · obtain ⟨i, rfl⟩ := hy
    rw [z.act_out _ _ (fun j e => h i j e.symm), y.act_S, y.act_S, hzy]
  by_cases hz : ∃ j, z.S j = c
  · obtain ⟨j, rfl⟩ := hz
    rw [z.act_S, y.act_out _ _ (fun i e => h i j e), z.act_S, hyz]
  · push_neg at hy hz
    rw [z.act_out _ _ hz, y.act_out _ _ hy, y.act_out _ _ hy, z.act_out _ _ hz]

/-- **Proposition 17, disjoint footprints**: `B(y,z) = ∅`. -/
theorem badSwap_disjoint (y : Step C D k) (z : Step C D l) (h : ∀ i j, y.S i ≠ z.S j) :
    badSwap y.act z.act = ∅ := by
  ext s
  simp only [badSwap, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_not]
  exact commute_of_disjoint y z h s

variable [DecidableEq C]

/-- The union of the two footprints. -/
noncomputable def U (y : Step C D k) (z : Step C D l) : Finset C :=
  Finset.univ.image y.S ∪ Finset.univ.image z.S

lemma act_agree (σ : Step C D k) (T : Finset C) (hT : ∀ j, σ.S j ∈ T) (s s' : C → D) (h : Agree T s s') :
    Agree T (σ.act s) (σ.act s') := by
  intro c hc
  by_cases hσ : ∃ j, σ.S j = c
  · obtain ⟨j, rfl⟩ := hσ
    rw [σ.act_S, σ.act_S]
    congr 1
    funext i
    exact h _ (hT i)
  · push_neg at hσ
    rw [σ.act_out _ _ hσ, σ.act_out _ _ hσ]
    exact h c hc

/-- **Proposition 17, locality**: two states that agree on `S_y ∪ S_z` are both in `B(y,z)` or both out. -/
theorem badSwap_local (y : Step C D k) (z : Step C D l) (s s' : C → D) (h : Agree (U y z) s s')
    (hs : s ∈ badSwap y.act z.act) : s' ∈ badSwap y.act z.act := by
  have hyU : ∀ j, y.S j ∈ U y z := fun j => Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hzU : ∀ j, z.S j ∈ U y z := fun j => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  intro hs'
  apply hs
  funext c
  by_cases hc : c ∈ U y z
  · have e1 := act_agree z _ hzU _ _ (act_agree y _ hyU s s' h) c hc
    have e2 := act_agree y _ hyU _ _ (act_agree z _ hzU s s' h) c hc
    rw [e1, e2]
    exact congrFun hs' c
  · have hyc : ∀ j, y.S j ≠ c := fun j e => hc (e ▸ hyU j)
    have hzc : ∀ j, z.S j ≠ c := fun j e => hc (e ▸ hzU j)
    rw [z.act_out _ _ hzc, y.act_out _ _ hyc, y.act_out _ _ hyc, z.act_out _ _ hzc]

/-- **Proposition 17, the DNF form**: `B(y,z)` is a union of cylinders of width `|S_y ∪ S_z|` (its full assignments
on those cells). -/
theorem badSwap_inDw (y : Step C D k) (z : Step C D l) :
    InDw (U y z).card (badSwap y.act z.act) :=
  fun s hs => ⟨U y z, le_rfl, fun s' h => badSwap_local y z s s' h hs⟩

/-- For footprints of size `≤ 2` sharing a cell, `|S_y ∪ S_z| ≤ 3`, so `B(y,z)` has width `≤ 3`. -/
theorem badSwap_width3 (y : Step C D k) (z : Step C D l) (hk : k ≤ 2) (hl : l ≤ 2) (i j : _)
    (hij : y.S i = z.S j) : InDw 3 (badSwap y.act z.act) := by
  have hcard : (U y z).card ≤ 3 := by
    have h1 : (Finset.univ.image y.S).card ≤ 2 := (Finset.card_image_le).trans (by simpa using hk)
    have h2 : (Finset.univ.image z.S).card ≤ 2 := (Finset.card_image_le).trans (by simpa using hl)
    have hi : 1 ≤ (Finset.univ.image y.S ∩ Finset.univ.image z.S).card :=
      Finset.card_pos.mpr ⟨y.S i, Finset.mem_inter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
        hij ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
    have := Finset.card_union_add_card_inter (Finset.univ.image y.S) (Finset.univ.image z.S)
    unfold U; omega
  intro s hs
  obtain ⟨T, hT, h⟩ := badSwap_inDw y z s hs
  exact ⟨T, hT.trans hcard, h⟩

/-! ### The tightness example -/

/-- The local map `(p, q) ↦ (0, p ∧ q)`. -/
def g (x : Fin 2 → Bool) : Fin 2 → Bool := ![false, x 0 && x 1]

/-- `y` on cells `(1, 2)` (indices `0, 1`). -/
def ey : Step (Fin 3) Bool 2 := ⟨![0, 1], by decide, g⟩
/-- `z` on cells `(2, 3)` (indices `1, 2`). -/
def ez : Step (Fin 3) Bool 2 := ⟨![1, 2], by decide, g⟩

lemma ey_act (s : Fin 3 → Bool) : ey.act s = ![false, s 0 && s 1, s 2] := by
  funext c; fin_cases c
  · exact ey.act_S s 0
  · exact ey.act_S s 1
  · exact ey.act_out s 2 (by decide)

lemma ez_act (s : Fin 3 → Bool) : ez.act s = ![s 0, false, s 1 && s 2] := by
  funext c; fin_cases c
  · exact ez.act_out s 0 (by decide)
  · exact ez.act_S s 0
  · exact ez.act_S s 1

/-- **The example**: `B = {(0,1,1)}`. -/
theorem example_B : badSwap ey.act ez.act = {s | s 0 = false ∧ s 1 = true ∧ s 2 = true} := by
  ext s
  simp only [badSwap, Set.mem_ofPred_eq, ey_act, ez_act]
  generalize s 0 = a; generalize s 1 = b; generalize s 2 = c
  revert a b c; decide

/-- **Width 3 cannot be lowered**: the example's `B` is not a union of cylinders of width `≤ 2`. -/
theorem example_not_D2 : ¬ InDw 2 (badSwap ey.act ez.act) := by
  rw [example_B]
  intro h
  obtain ⟨T, hT, hy⟩ := h ![false, true, true] (by decide)
  obtain ⟨c, hc⟩ : ∃ c, c ∉ T := by
    by_contra hall
    push_neg at hall
    have : (Finset.univ : Finset (Fin 3)) ⊆ T := fun c _ => hall c
    have := Finset.card_le_card this
    simp at this; omega
  have := hy (Function.update ![false, true, true] c (!(![false, true, true] c))) (fun i hi => by
    have : i ≠ c := fun e => hc (e ▸ hi)
    simp [Function.update_of_ne this])
  simp only [Set.mem_ofPred_eq] at this
  fin_cases c <;> simp [Function.update_apply] at this

end DeletionEquivalence.BadSwap
