import DeletionEquivalence.Alg
import DeletionEquivalence.Cost

/-!
# Running time of the cylinder algorithm (paper, Theorem "Polynomial algorithm", the running-time sentence)

The algorithm of `Alg.lean` written as a program in the cost model of `Cost.lean`:

* `covTest`: is a local cylinder `τ` in `Cov(f, L, α)`? Check its width, then test every point of the local cube
  (`d^k` points, each a membership test, one table lookup and a comparison on `L`).
* `regT`: split `π` along the footprint, test all `(d + 1)^k` local cylinders, lift the ones that pass.
* `stageT`: apply `regT` to every cylinder of `T_{i+1}` and insert the outputs into a dictionary.
* `algT`: all stages, last step first; `reachT`: then test the initial state against `T_1`.

Proved: `reachT_val` (the program decides `Reach`), and `reachT_cost` / `reachT_cost_poly`: for steps of footprint
`≤ k` satisfying `W_{min(w, k_σ - 1)}` and a duplicate-free target of width `≤ w`, the cost is at most
`n M_w B + M_w w cell`, with `B = (w + k) cell + (d + 1)^k (k cell + d^k (2 k cell + eval) + (w + k) cell + dict)`,
and so at most `(n + 1) (N d + 1)^w B'`. For fixed `k`, `d`, `w` and `dict = O(w)` this is the paper's
`O(n M_w (d + 1)^k w)` up to the `Cov` tables, which this program recomputes inline instead of precomputing.
-/

namespace DeletionEquivalence

open Classical Timed

variable {C D : Type*} [Fintype C] [Fintype D] [Nonempty D] (M : CostModel)

/-- All local cylinders on `k` positions, in a fixed order. -/
noncomputable def locals (k : ℕ) : List (Fin k → Option D) := (Finset.univ : Finset (Fin k → Option D)).toList

/-- All local points on `k` positions, in a fixed order. -/
noncomputable def points (k : ℕ) : List (Fin k → D) := (Finset.univ : Finset (Fin k → D)).toList

lemma foldl_and {α : Type*} (p : α → Bool) (l : List α) (b : Bool) :
    l.foldl (fun b a => b && p a) b = (b && l.all p) := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons, ih, List.all_cons, Bool.and_assoc]

variable {k : ℕ}

/-- Is `τ ∈ Cov(f, L, α)`? -/
noncomputable def covTest (f : (Fin k → D) → (Fin k → D)) (L : Finset (Fin k)) (α : Fin k → D)
    (τ : Fin k → Option D) : Timed Bool :=
  if lwidth τ ≤ L.card then
    bind (charge (k * M.cell) true) fun _ =>
      fold (fun b x => charge (2 * k * M.cell + M.eval) (b && decide (x ∈ lcyl τ → x ∈ Qset f L α)))
        (points k) true
  else charge (k * M.cell) false

lemma covTest_val (f : (Fin k → D) → (Fin k → D)) (L : Finset (Fin k)) (α : Fin k → D) (τ : Fin k → Option D) :
    (covTest M f L α τ).val = decide (τ ∈ Cov f L α) := by
  unfold covTest
  by_cases hw : lwidth τ ≤ L.card
  · rw [if_pos hw]
    simp only [bind_val, fold_val, charge_val]
    rw [foldl_and (fun x => decide (x ∈ lcyl τ → x ∈ Qset f L α)), Bool.true_and, Bool.eq_iff_iff,
      List.all_eq_true, decide_eq_true_iff]
    simp only [Cov, Finset.mem_filter, Finset.mem_univ, true_and, hw, points, Finset.mem_toList,
      decide_eq_true_iff, true_implies]
    exact ⟨fun h x hx => h x hx, fun h x hx => h hx⟩
  · rw [if_neg hw]; simp [Cov, hw]

lemma covTest_cost (f : (Fin k → D) → (Fin k → D)) (L : Finset (Fin k)) (α : Fin k → D) (τ : Fin k → Option D) :
    (covTest M f L α τ).cost ≤ k * M.cell + Fintype.card D ^ k * (2 * k * M.cell + M.eval) := by
  unfold covTest
  by_cases hw : lwidth τ ≤ L.card
  · rw [if_pos hw]
    simp only [bind_cost, charge_cost]
    have := fold_cost_le (fun b x => charge (2 * k * M.cell + M.eval)
      (b && decide (x ∈ lcyl τ → x ∈ Qset f L α))) (fun _ => True) (2 * k * M.cell + M.eval) (points k)
      (fun _ _ _ _ => trivial) (fun _ _ _ _ => le_refl _) true trivial
    have hl : (points k : List (Fin k → D)).length = Fintype.card D ^ k := by
      simp [points, Finset.length_toList]
    rw [hl] at this; omega
  · rw [if_neg hw]; simp

/-- Collect `g x` for the `x` that pass `p`. -/
lemma foldl_collect {α β : Type*} [DecidableEq β] (p : α → Bool) (g : α → β) (l : List α) (acc : List β) :
    (l.foldl (fun acc x => if p x then g x :: acc else acc) acc).toFinset =
      acc.toFinset ∪ ((l.filter p).map g).toFinset := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    by_cases ha : p a
    · simp only [ha, if_true, List.filter_cons_of_pos, List.map_cons, List.toFinset_cons]
      ext x; simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset]; tauto
    · simp only [ha, List.filter_cons_of_neg, Bool.false_eq_true, if_false, not_false_eq_true]

lemma foldl_collect_length {α β : Type*} (p : α → Bool) (g : α → β) (l : List α) (acc : List β) :
    (l.foldl (fun acc x => if p x then g x :: acc else acc) acc).length ≤ acc.length + l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.length_cons]
    by_cases ha : p a
    · simp only [ha, if_true]; have := ih (g a :: acc); simp at this; omega
    · simp only [ha]; have := ih acc; simp at this ⊢; omega

/-- `reg_σ(π)` as a program. -/
noncomputable def regT (σ : Step C D k) (π : Cy C D) : Timed (List (Cy C D)) :=
  if Lof σ π = ∅ then charge ((width π + k) * M.cell) [π] else
    bind (charge ((width π + k) * M.cell) ()) fun _ =>
      fold (fun acc τ => bind (covTest M σ.f (Lof σ π) (αof σ π) τ) fun ok =>
        bif ok then charge ((width π + k) * M.cell) (lift σ (ρof σ π) τ :: acc) else charge 0 acc) (locals k) []

lemma regT_val_eq (σ : Step C D k) (π : Cy C D) (h : Lof σ π ≠ ∅) :
    (regT M σ π).val = (locals k).foldl (fun acc τ =>
      if decide (τ ∈ Cov σ.f (Lof σ π) (αof σ π)) then lift σ (ρof σ π) τ :: acc else acc) [] := by
  unfold regT; rw [if_neg h]
  simp only [bind_val, charge_val, fold_val]
  congr 1; funext acc τ
  rw [covTest_val]
  by_cases h' : τ ∈ Cov σ.f (Lof σ π) (αof σ π) <;> simp [h']

lemma regT_val (σ : Step C D k) (π : Cy C D) : (regT M σ π).val.toFinset = reg σ π := by
  by_cases h : Lof σ π = ∅
  · unfold regT reg; rw [if_pos h, if_pos h]; simp
  · rw [regT_val_eq M σ π h, foldl_collect]
    simp only [List.toFinset_nil, Finset.empty_union, reg, h, if_false]
    ext π'
    simp only [List.mem_toFinset, List.mem_map, List.mem_filter, locals, Finset.mem_toList, Finset.mem_univ,
      true_and, decide_eq_true_eq, Finset.mem_image]

lemma regT_length (σ : Step C D k) (π : Cy C D) : (regT M σ π).val.length ≤ (Fintype.card D + 1) ^ k := by
  have hl : (locals k : List (Fin k → Option D)).length = (Fintype.card D + 1) ^ k := by
    simp [locals, Finset.length_toList, Fintype.card_fun, Fintype.card_option]
  by_cases h : Lof σ π = ∅
  · unfold regT; rw [if_pos h]; simp only [charge_val, List.length_singleton]
    exact Nat.one_le_pow _ _ (Nat.succ_pos _)
  · rw [regT_val_eq M σ π h]
    have := foldl_collect_length (fun τ => decide (τ ∈ Cov σ.f (Lof σ π) (αof σ π))) (lift σ (ρof σ π))
      (locals k) []
    simp only [List.length_nil, zero_add, hl] at this
    exact this

/-- The per-cylinder charge of a stage (without the dictionary). -/
def regBound (M : CostModel) (d k w : ℕ) : ℕ :=
  (w + k) * M.cell + (d + 1) ^ k * (k * M.cell + d ^ k * (2 * k * M.cell + M.eval) + (w + k) * M.cell)

lemma regT_cost (σ : Step C D k) (π : Cy C D) (w : ℕ) (hw : width π ≤ w) :
    (regT M σ π).cost ≤ regBound M (Fintype.card D) k w := by
  have hl : (locals k : List (Fin k → Option D)).length = (Fintype.card D + 1) ^ k := by
    simp [locals, Finset.length_toList, Fintype.card_fun, Fintype.card_option]
  have hc : (width π + k) * M.cell ≤ (w + k) * M.cell := Nat.mul_le_mul_right _ (by omega)
  unfold regT
  by_cases h : Lof σ π = ∅
  · rw [if_pos h]; simp only [charge_cost]; unfold regBound; omega
  · rw [if_neg h]; simp only [bind_cost, charge_cost]
    have := fold_cost_le (fun acc τ => bind (covTest M σ.f (Lof σ π) (αof σ π) τ) fun ok =>
        bif ok then charge ((width π + k) * M.cell) (lift σ (ρof σ π) τ :: acc) else charge 0 acc)
      (fun _ => True) (k * M.cell + Fintype.card D ^ k * (2 * k * M.cell + M.eval) + (w + k) * M.cell) (locals k)
      (fun _ _ _ _ => trivial) (fun acc τ _ _ => by
        simp only [bind_cost]
        have := covTest_cost M σ.f (Lof σ π) (αof σ π) τ
        cases (covTest M σ.f (Lof σ π) (αof σ π) τ).val <;> simp only [cond_true, cond_false, charge_cost] <;> omega) [] trivial
    rw [hl] at this
    unfold regBound; omega

/-- Insert into a dictionary of cylinders. -/
noncomputable def insT (acc : List (Cy C D)) (π : Cy C D) : Timed (List (Cy C D)) :=
  charge M.dict (if π ∈ acc then acc else π :: acc)

/-- One stage: `T_i = ⋃_{π ∈ T_{i+1}} reg_σ(π)`, deduplicated. -/
noncomputable def stageT (σ : Step C D k) (Tl : List (Cy C D)) : Timed (List (Cy C D)) :=
  fold (fun acc π => bind (regT M σ π) fun outs => fold (insT M) outs acc) Tl []

lemma insT_fold_val (outs acc : List (Cy C D)) :
    (fold (insT M) outs acc).val.toFinset = acc.toFinset ∪ outs.toFinset ∧
      (acc.Nodup → (fold (insT M) outs acc).val.Nodup) := by
  induction outs generalizing acc with
  | nil => simp [fold]
  | cons a outs ih =>
    simp only [fold, bind_val, insT, charge_val]
    obtain ⟨h1, h2⟩ := ih (if a ∈ acc then acc else a :: acc)
    refine ⟨?_, fun hn => h2 ?_⟩
    · rw [h1]; split_ifs with ha
      · ext x; simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons]; constructor
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inr h)
        · rintro (h | rfl | h)
          · exact Or.inl h
          · exact Or.inl ha
          · exact Or.inr h
      · ext x; simp only [Finset.mem_union, List.mem_toFinset, List.mem_cons]; tauto
    · split_ifs with ha
      · exact hn
      · exact List.nodup_cons.mpr ⟨ha, hn⟩

lemma stageT_val (σ : Step C D k) (Tl : List (Cy C D)) :
    (stageT M σ Tl).val.toFinset = Tl.toFinset.biUnion (reg σ) ∧ (stageT M σ Tl).val.Nodup := by
  suffices ∀ acc : List (Cy C D), acc.Nodup →
      (fold (fun acc π => bind (regT M σ π) fun outs => fold (insT M) outs acc) Tl acc).val.toFinset =
        acc.toFinset ∪ Tl.toFinset.biUnion (reg σ) ∧
      (fold (fun acc π => bind (regT M σ π) fun outs => fold (insT M) outs acc) Tl acc).val.Nodup by
    have := this [] List.nodup_nil
    simpa [stageT] using this
  induction Tl with
  | nil => intro acc hn; simp [fold, hn]
  | cons a Tl ih =>
    intro acc hn
    simp only [fold, bind_val]
    obtain ⟨h1, h2⟩ := insT_fold_val M (regT M σ a).val acc
    obtain ⟨h3, h4⟩ := ih _ (h2 hn)
    refine ⟨?_, h4⟩
    rw [h3, h1, regT_val, List.toFinset_cons, Finset.biUnion_insert, Finset.union_assoc]

/-- `M_w` bounds every duplicate-free list of cylinders of width `≤ w`. -/
lemma length_le_Mw (l : List (Cy C D)) (hn : l.Nodup) (w : ℕ) (hw : ∀ π ∈ l, width π ≤ w) :
    l.length ≤ Mw C D w := by
  rw [← List.toFinset_card_of_nodup hn]
  exact Finset.card_le_card (fun π hπ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    hw π (List.mem_toFinset.mp hπ)⟩)

lemma stageT_cost (σ : Step C D k) (Tl : List (Cy C D)) (w : ℕ) (hw : ∀ π ∈ Tl, width π ≤ w) :
    (stageT M σ Tl).cost ≤ Tl.length * (regBound M (Fintype.card D) k w + (Fintype.card D + 1) ^ k * M.dict) := by
  unfold stageT
  refine fold_cost_le _ (fun _ => True) _ Tl (fun _ _ _ _ => trivial) (fun acc π hπ _ => ?_) [] trivial
  simp only [bind_cost]
  have h1 := regT_cost M σ π w (hw π hπ)
  have h2 := fold_cost_le (insT M) (fun _ => True) M.dict (regT M σ π).val (fun _ _ _ _ => trivial)
    (fun _ _ _ _ => le_refl _) acc trivial
  have h3 := Nat.mul_le_mul_right M.dict (regT_length M σ π)
  omega

/-- All stages, last step first. -/
noncomputable def algT : List (Σ k, Step C D k) → List (Cy C D) → Timed (List (Cy C D))
  | [], T => charge 0 T
  | σ :: steps, T => bind (algT steps T) (stageT M σ.2)

lemma algT_val (steps : List (Σ k, Step C D k)) (T : List (Cy C D)) (hT : T.Nodup) :
    (algT M steps T).val.toFinset = alg steps T.toFinset ∧ (algT M steps T).val.Nodup := by
  induction steps with
  | nil => exact ⟨rfl, hT⟩
  | cons σ steps ih =>
    obtain ⟨h1, _⟩ := ih
    obtain ⟨h3, h4⟩ := stageT_val M σ.2 (algT M steps T).val
    refine ⟨?_, h4⟩
    simp only [algT, bind_val, alg]
    rw [h3, h1]

/-- The bound per stage. -/
def stageBound (M : CostModel) (d k w : ℕ) : ℕ := regBound M d k w + (d + 1) ^ k * M.dict

lemma regBound_mono (M : CostModel) (d k k' w : ℕ) (hd : 1 ≤ d) (hk : k ≤ k') :
    regBound M d k w ≤ regBound M d k' w := by
  unfold regBound
  have e1 : (d + 1) ^ k ≤ (d + 1) ^ k' := Nat.pow_le_pow_right (by omega) hk
  have e2 : d ^ k ≤ d ^ k' := Nat.pow_le_pow_right hd hk
  have e3 : (w + k) * M.cell ≤ (w + k') * M.cell := Nat.mul_le_mul_right _ (by omega)
  have e4 : k * M.cell ≤ k' * M.cell := Nat.mul_le_mul_right _ hk
  have e5 : 2 * k * M.cell + M.eval ≤ 2 * k' * M.cell + M.eval := by
    have := Nat.mul_le_mul_right M.cell (Nat.mul_le_mul_left 2 hk); omega
  have e6 : k * M.cell + d ^ k * (2 * k * M.cell + M.eval) + (w + k) * M.cell ≤
      k' * M.cell + d ^ k' * (2 * k' * M.cell + M.eval) + (w + k') * M.cell := by
    have := Nat.mul_le_mul e2 e5; omega
  have := Nat.mul_le_mul e1 e6
  omega

lemma stageBound_mono (M : CostModel) (d k k' w : ℕ) (hd : 1 ≤ d) (hk : k ≤ k') :
    stageBound M d k w ≤ stageBound M d k' w := by
  unfold stageBound
  have := regBound_mono M d k k' w hd hk
  have := Nat.mul_le_mul_right M.dict (Nat.pow_le_pow_right (show 0 < d + 1 by omega) hk)
  omega

lemma algT_width (steps : List (Σ k, Step C D k)) (T : List (Cy C D)) (hT : T.Nodup) (w : ℕ)
    (hw : ∀ π ∈ T, width π ≤ w) : ∀ π ∈ (algT M steps T).val, width π ≤ w := by
  intro π hπ
  have h := (algT_val M steps T hT).1
  have : π ∈ alg steps T.toFinset := by rw [← h]; exact List.mem_toFinset.mpr hπ
  exact alg_width steps T.toFinset w (fun π hπ => hw π (List.mem_toFinset.mp hπ)) π this

/-- **Running time of the stages**: at most `n M_w (B_reg + (d + 1)^k dict)`. -/
theorem algT_cost (steps : List (Σ k, Step C D k)) (k : ℕ) (hk : ∀ σ ∈ steps, σ.1 ≤ k) (T : List (Cy C D))
    (hT : T.Nodup) (w : ℕ) (hw : ∀ π ∈ T, width π ≤ w) :
    (algT M steps T).cost ≤ steps.length * (Mw C D w * stageBound M (Fintype.card D) k w) := by
  have hd : 1 ≤ Fintype.card D := Fintype.card_pos
  induction steps with
  | nil => simp [algT]
  | cons σ steps ih =>
    have ih' := ih (fun τ hτ => hk τ (by simp [hτ]))
    simp only [algT, bind_cost, List.length_cons]
    have hlen := length_le_Mw (algT M steps T).val (algT_val M steps T hT).2 w (algT_width M steps T hT w hw)
    have hs := stageT_cost M σ.2 (algT M steps T).val w (algT_width M steps T hT w hw)
    have hmono := stageBound_mono M (Fintype.card D) σ.1 k w hd (hk σ (by simp))
    have : (stageT M σ.2 (algT M steps T).val).cost ≤ Mw C D w * stageBound M (Fintype.card D) k w :=
      le_trans hs (Nat.mul_le_mul hlen (by unfold stageBound at hmono ⊢; exact hmono))
    nlinarith

/-- The decision: does `s₀` lie in a cylinder of `T_1`? Each test reads the cylinder's entries. -/
noncomputable def reachT (steps : List (Σ k, Step C D k)) (T : List (Cy C D)) (w : ℕ) (s₀ : C → D) : Timed Bool :=
  bind (algT M steps T) fun T₁ => fold (fun b π => charge (w * M.cell) (b || decide (s₀ ∈ cyl π))) T₁ false

lemma foldl_or {α : Type*} (p : α → Bool) (l : List α) (b : Bool) :
    l.foldl (fun b a => b || p a) b = (b || l.any p) := by
  induction l generalizing b with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons, ih, List.any_cons, Bool.or_assoc]

/-- **Correctness of the program**: for a duplicate-free word whose steps satisfy `W_{min(w, k_σ - 1)}` and a
duplicate-free target of width `≤ w`, `reachT` returns `true` iff some subsequence reaches the target. -/
theorem reachT_val {L : Type*} (stepOf : L → Σ k, Step C D k) (u : List L) (hn : u.Nodup) (w : ℕ)
    (hW : ∀ l ∈ u, SatWs (min w ((stepOf l).1 - 1)) (stepOf l).2.f) (T : List (Cy C D)) (hTn : T.Nodup)
    (hT : ∀ π ∈ T, width π ≤ w) (s₀ : C → D) :
    (reachT M (u.map stepOf) T w s₀).val = true ↔ Reach (fun l => (stepOf l).2.act) s₀ u (cover T.toFinset) := by
  rw [alg_reach stepOf u hn w hW T.toFinset (fun π hπ => hT π (List.mem_toFinset.mp hπ)) s₀]
  simp only [reachT, bind_val, fold_val, charge_val]
  rw [foldl_or (fun π => decide (s₀ ∈ cyl π))]
  simp only [Bool.false_or, List.any_eq_true, decide_eq_true_eq]
  rw [← (algT_val M (u.map stepOf) T hTn).1]
  simp

/-- **Running time** (paper, Theorem "Polynomial algorithm"): with `n = |u|`, footprints `≤ k` and target width `≤ w`,
the cost is at most `n M_w B + M_w w cell`, where `B` is `stageBound`. -/
theorem reachT_cost {L : Type*} (stepOf : L → Σ k, Step C D k) (u : List L) (k : ℕ)
    (hk : ∀ l ∈ u, (stepOf l).1 ≤ k) (w : ℕ) (T : List (Cy C D)) (hTn : T.Nodup) (hT : ∀ π ∈ T, width π ≤ w)
    (s₀ : C → D) :
    (reachT M (u.map stepOf) T w s₀).cost ≤
      u.length * (Mw C D w * stageBound M (Fintype.card D) k w) + Mw C D w * (w * M.cell) := by
  simp only [reachT, bind_cost]
  have h1 := algT_cost M (u.map stepOf) k (by
    intro σ hσ; obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hσ; exact hk l hl) T hTn w hT
  rw [List.length_map] at h1
  have h2 := fold_cost_le (fun b π => charge (w * M.cell) (b || decide (s₀ ∈ cyl π))) (fun _ => True)
    (w * M.cell) (algT M (u.map stepOf) T).val (fun _ _ _ _ => trivial) (fun _ _ _ _ => le_refl _) false trivial
  have h3 := length_le_Mw _ (algT_val M (u.map stepOf) T hTn).2 w (algT_width M _ T hTn w hT)
  have := Nat.mul_le_mul_right (w * M.cell) h3
  omega

/-- **Polynomial form**: the cost is at most `(n + 1) (N d + 1)^w (B + w cell)`, polynomial in `n` and `N` for
fixed `d`, `k`, `w` and charges. -/
theorem reachT_cost_poly {L : Type*} (stepOf : L → Σ k, Step C D k) (u : List L) (k : ℕ)
    (hk : ∀ l ∈ u, (stepOf l).1 ≤ k) (w : ℕ) (T : List (Cy C D)) (hTn : T.Nodup) (hT : ∀ π ∈ T, width π ≤ w)
    (s₀ : C → D) :
    (reachT M (u.map stepOf) T w s₀).cost ≤
      (u.length + 1) * (Fintype.card C * Fintype.card D + 1) ^ w *
        (stageBound M (Fintype.card D) k w + w * M.cell) := by
  have h := reachT_cost M stepOf u k hk w T hTn hT s₀
  have hM := Mw_le (C := C) (D := D) w
  set A := Mw C D w
  set P := (Fintype.card C * Fintype.card D + 1) ^ w
  set B := stageBound M (Fintype.card D) k w
  set c := w * M.cell
  calc _ ≤ u.length * (A * B) + A * c := h
    _ ≤ (u.length + 1) * A * (B + c) := by
        have : (u.length + 1) * A * (B + c) = u.length * (A * B) + A * c + (u.length * A * c + A * B) := by ring
        omega
    _ ≤ (u.length + 1) * P * (B + c) := by gcongr

end DeletionEquivalence
