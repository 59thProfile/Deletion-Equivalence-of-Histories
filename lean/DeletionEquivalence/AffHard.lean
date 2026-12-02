import DeletionEquivalence.AndFace
import DeletionEquivalence.Helpers
import DeletionEquivalence.Affine

/-!
# Proposition 36 (paper, "A Boolean affine map that is hard with helpers")

`A(x₀, x₁, x₂) = (0, x₀ ⊕ x₂ ⊕ 1, x₀ ⊕ x₁ ⊕ x₂ ⊕ 1)` over GF(2).

* `A_affine`: `A` is GF(2)-affine, so Theorem 23 (`affine_steps`) applies to words over `{A}` alone.
* `affine_no_witness`: no map whose coordinates are GF(2)-affine has an AND witness (in particular `A` has none).
* `face`: on five cells, the word `ω = ω₁ ω₂ ω₃` (`A` on `(c₂, c₃, c₄)`, the conditional set "if `c₁ = 1` then
  `c₄ := 0`", `A` on `(c₄, c₀, c₃)`) has an AND face for the target `[c₀ = 0]` at `x = (1,1,0,0,0)`, `p = c₁`
  (off value `0`), `q = c₂` (off value `1`). Each `ωᵢ` is the action of a `Step` on the five cells.
* `affHard_delEq_iff`: hence the reduction of Theorem 35 over `{A}` and the helpers is correct: the two histories are
  deletion-equivalent iff the CNF is unsatisfiable.

That this makes the problem coNP-complete is not formalized.
-/

namespace DeletionEquivalence.AffHard

open Classical DeletionEquivalence

/-- `A` as a local map on three cells. -/
def A (x : Fin 3 → ZMod 2) : Fin 3 → ZMod 2 := ![0, x 0 + x 2 + 1, x 0 + x 1 + x 2 + 1]

/-- `A` is GF(2)-affine. -/
theorem A_affine : AffineStep (p := 2) A := by
  intro c
  fin_cases c
  · exact ⟨0, 0, fun s => by simp [A]⟩
  · exact ⟨1, ![1, 0, 1], fun s => by simp [A, Fin.sum_univ_three]; ring⟩
  · exact ⟨1, ![1, 1, 1], fun s => by simp [A, Fin.sum_univ_three]; ring⟩

lemma two_eq_zero : ∀ a : ZMod 2, a + a = 0 := by decide

/-- **No GF(2)-affine coordinate has an AND witness.** -/
theorem affine_no_witness {k : ℕ} (f : (Fin k → ZMod 2) → (Fin k → ZMod 2)) (hf : AffineStep (p := 2) f) :
    IsEmpty (AndWitness.Witness f) := by
  refine ⟨fun W => ?_⟩
  obtain ⟨a₀, a, ha⟩ := hf W.a
  set xp := Function.update W.x W.p W.p'
  set xq := Function.update W.x W.q W.q'
  set xpq := Function.update xp W.q W.q'
  have h4 : ∀ u u' : ZMod 2, u + u' + u + u' = 0 := by decide
  have h4' : ∀ u u' : ZMod 2, u + u + u' + u' = 0 := by decide
  have h4'' : ∀ u : ZMod 2, u + u + u + u = 0 := by decide
  have key : ∀ i, W.x i + xp i + xq i + xpq i = 0 := by
    intro i
    by_cases hp : i = W.p
    · rw [hp]
      simp only [xp, xq, xpq, Function.update_of_ne W.hpq, Function.update_self]
      exact h4 _ _
    by_cases hq : i = W.q
    · rw [hq] at hp ⊢
      simp only [xp, xq, xpq, Function.update_of_ne hp, Function.update_self]
      exact h4' _ _
    · simp only [xp, xq, xpq, Function.update_of_ne hp, Function.update_of_ne hq]
      exact h4'' _
  have hsum : f W.x W.a + f xp W.a + f xq W.a + f xpq W.a = 0 := by
    rw [ha, ha, ha, ha]
    have : (a₀ + ∑ i, a i * W.x i) + (a₀ + ∑ i, a i * xp i) + (a₀ + ∑ i, a i * xq i) + (a₀ + ∑ i, a i * xpq i) =
        (a₀ + a₀) + (a₀ + a₀) + ∑ i, a i * (W.x i + xp i + xq i + xpq i) := by
      simp only [mul_add, Finset.sum_add_distrib]; ring
    rw [this]
    simp [key, two_eq_zero]
  have h1 := W.i1
  have h2 := W.ii
  revert hsum h1 h2
  generalize f W.x W.a = b0; generalize f xp W.a = b1; generalize f xq W.a = b2; generalize f xpq W.a = b3
  generalize W.v = v
  revert b0 b1 b2 b3 v; decide

/-- `A` itself has no AND witness. -/
theorem A_no_witness : IsEmpty (AndWitness.Witness A) := affine_no_witness A A_affine

/-! ### The word `ω` on five cells and its AND face -/

/-- `ω₁`: `A` on `(c₂, c₃, c₄)`. -/
def st1 : Step (Fin 5) (ZMod 2) 3 := ⟨![2, 3, 4], by decide, A⟩
/-- `ω₂`: "if `c₁ = 1` then `c₄ := 0`" on `(c₁, c₄)`. -/
def st2 : Step (Fin 5) (ZMod 2) 2 := ⟨![1, 4], by decide, Helpers.condSet 1 0⟩
/-- `ω₃`: `A` on `(c₄, c₀, c₃)`. -/
def st3 : Step (Fin 5) (ZMod 2) 3 := ⟨![4, 0, 3], by decide, A⟩

/-- The three labels of `ω` act as these steps. -/
noncomputable def σω : Fin 3 → (Fin 5 → ZMod 2) → (Fin 5 → ZMod 2)
  | 0 => st1.act
  | 1 => st2.act
  | 2 => st3.act

/-- The word `ω = ω₁ ω₂ ω₃`. -/
def ω : List (Fin 3) := [0, 1, 2]

/-- Closed forms of the three steps. -/
lemma σ0 (s : Fin 5 → ZMod 2) : σω 0 s = ![s 0, s 1, 0, s 2 + s 4 + 1, s 2 + s 3 + s 4 + 1] := by
  funext c
  fin_cases c
  · exact st1.act_out s 0 (by decide)
  · exact st1.act_out s 1 (by decide)
  · exact st1.act_S s 0
  · exact st1.act_S s 1
  · exact st1.act_S s 2

lemma σ1 (s : Fin 5 → ZMod 2) : σω 1 s = ![s 0, s 1, s 2, s 3, if s 1 = 1 then 0 else s 4] := by
  funext c
  fin_cases c
  · exact st2.act_out s 0 (by decide)
  · exact st2.act_S s 0
  · exact st2.act_out s 2 (by decide)
  · exact st2.act_out s 3 (by decide)
  · exact st2.act_S s 1

lemma σ2 (s : Fin 5 → ZMod 2) : σω 2 s = ![s 4 + s 3 + 1, s 1, s 2, s 4 + s 0 + s 3 + 1, 0] := by
  funext c
  fin_cases c
  · exact st3.act_S s 1
  · exact st3.act_out s 1 (by decide)
  · exact st3.act_out s 2 (by decide)
  · exact st3.act_S s 2
  · exact st3.act_S s 0

/-- The run of `ω` with kept set `K`, as an explicit function of which of the three labels are kept. -/
lemma run_ω (K : Set (Fin 3)) (s : Fin 5 → ZMod 2) :
    run σω K ω s = (fun s => if (2 : Fin 3) ∈ K then σω 2 s else s)
      ((fun s => if (1 : Fin 3) ∈ K then σω 1 s else s) ((fun s => if (0 : Fin 3) ∈ K then σω 0 s else s) s)) := by
  simp [ω, run_cons]

/-- The base point `x = (1, 1, 0, 0, 0)`. -/
def x0 : Fin 5 → ZMod 2 := ![1, 1, 0, 0, 0]

lemma notReach (y : Fin 5 → ZMod 2)
    (hy : ∀ b0 b1 b2 : Bool,
      (fun s => if b2 then σω 2 s else s) ((fun s => if b1 then σω 1 s else s)
        ((fun s => if b0 then σω 0 s else s) y)) 0 ≠ 0) :
    ¬ Reach σω y ω {s | s 0 = 0} := by
  rintro ⟨K, hK⟩
  rw [Set.mem_ofPred_eq, run_ω] at hK
  have := hy (decide ((0 : Fin 3) ∈ K)) (decide ((1 : Fin 3) ∈ K)) (decide ((2 : Fin 3) ∈ K))
  simp only [decide_eq_true_eq] at this
  exact this hK

/-- **Proposition 36, the AND face** of `P_ω` for the target `[c₀ = 0]`. -/
noncomputable def face : AndFace.Face σω ω where
  x := x0
  p := 1
  q := 2
  p' := 0
  q' := 1
  a := 0
  v := 0
  hpq := by decide
  hp' := by decide
  hq' := by decide
  inP := ⟨Set.univ, by
    show run σω Set.univ ω x0 0 = 0
    rw [run_ω]; simp only [Set.mem_univ, if_true, σ0, σ1, σ2, x0]; decide⟩
  notP := by
    refine ⟨?_, ?_, ?_⟩
    · convert notReach ![1, 0, 0, 0, 0] (by
        intro b0 b1 b2
        cases b0 <;> cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, ite_false, ite_true, σ0, σ1, σ2] <;>
          decide) using 2
      funext c; fin_cases c <;> simp [Function.update_apply, x0]
    · convert notReach ![1, 1, 1, 0, 0] (by
        intro b0 b1 b2
        cases b0 <;> cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, ite_false, ite_true, σ0, σ1, σ2] <;>
          decide) using 2
      funext c; fin_cases c <;> simp [Function.update_apply, x0]
    · convert notReach ![1, 0, 1, 0, 0] (by
        intro b0 b1 b2
        cases b0 <;> cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, ite_false, ite_true, σ0, σ1, σ2] <;>
          decide) using 2
      funext c; fin_cases c <;> simp [Function.update_apply, x0]

/-- **Proposition 36, hardness with helpers** (correctness of the reduction): the construction of Theorem 35 with
`ω` as the gate block is deletion-equivalent iff the CNF is unsatisfiable. -/
theorem affHard_delEq_iff (φ : AndFace.CNF) (hφ : φ ≠ []) (n : ℕ) (hn : ∀ cl ∈ φ, ∀ l ∈ cl, l.1 < n) :
    DelEq (AndFace.step face 0 1 φ) id (AndFace.init face 0)
      (AndFace.pre ω φ n ++ [.Y, .Z]) (AndFace.pre ω φ n ++ [.Z, .Y]) ↔ ¬ AndFace.Sat φ :=
  AndFace.andFace_delEq_iff face 0 1 φ (by decide) (by decide) hφ n hn

end DeletionEquivalence.AffHard
