import DeletionEquivalence.AndWitness
import DeletionEquivalence.AndFace
import DeletionEquivalence.Helpers

/-!
# Corollaries 31 and 32, the remark "Helpers change the complexity", and Proposition 36

Paper, Section 6. Each hardness statement here is the correctness of a reduction, obtained by instantiating Theorem 29
(`AndWitness.andWitness_delEq_iff`) or Theorem 35 (`AndFace.andFace_delEq_iff`) with a concrete map or word; as
elsewhere in this formalization, polynomial size and coNP membership are not formalized.

* `cor31_witness`, `cor31`: the Boolean three-cell gate `a := b ∧ c` has an AND witness, so the reduction over it
  and the helpers (all steps Boolean, footprint `≤ 3`) is correct. *Departure:* the paper proves Corollary 31 with a
  different concrete chain (`t_j := t_{j-1} ∧ c_j`, then `w := w ∨ t_m`); this is the chain of Theorem 29 instead.
* `cor32_witness`, `cor32`, `cor32_w`: the two-cell map over `{0,1,2}` of Corollary 32 has the stated AND witness,
  and the reduction is correct for whole-state observation and for the single observed cell `w`.
* `remark_helpers_witness`: `a := a + b (mod 3)` has the AND witness the remark states.
* `prop36_affine`, `prop36_noWitness`, `prop36_face`, `prop36`: Proposition 36's map `A` is GF(2)-affine, no
  coordinate of `A` has an AND witness, the word `ω` on five cells has the stated AND face, and so the reduction of
  Theorem 35 over `{A}` and the helpers is correct.
-/

namespace DeletionEquivalence.Corollaries

open Classical DeletionEquivalence

/-! ### Corollary 31 -/

/-- The Boolean three-cell AND gate `a := b ∧ c` on cells `(a, b, c)`. -/
def andGate : (Fin 3 → Bool) → (Fin 3 → Bool) := fun y => ![y 1 && y 2, y 1, y 2]

/-- Its AND witness: `x = (0, 1, 1)`, output `a`, value `1`, inputs `p = b` and `q = c`, both off at `0`. -/
def cor31_witness : AndWitness.Witness andGate where
  x := ![false, true, true]
  p := 1
  q := 2
  p' := false
  q' := false
  a := 0
  v := true
  hpq := by decide
  hp' := by decide
  hq' := by decide
  i1 := by decide
  ii := by decide
  iii := by decide

/-- **Corollary 31, reduction correctness** (Boolean cells, steps of footprint `≤ 3`): for every nonempty CNF whose
variables are below `n`, the histories of Theorem 29 over `a := b ∧ c` and the helpers are deletion-equivalent iff
the CNF is unsatisfiable. -/
theorem cor31 (φ : AndWitness.CNF) (hφ : φ ≠ []) (n : ℕ) (hn : ∀ cl ∈ φ, ∀ l ∈ cl, l.1 < n) :
    DelEq (AndWitness.step andGate cor31_witness false true φ) id (AndWitness.init cor31_witness false)
      (AndWitness.pre φ n ++ [.Y, .Z]) (AndWitness.pre φ n ++ [.Z, .Y]) ↔ ¬ AndWitness.Sat φ :=
  AndWitness.andWitness_delEq_iff cor31_witness false true φ (by decide) hφ n hn

/-- The AND gate does not satisfy W (Lemma 28). -/
theorem andGate_not_satW : ¬ SatW andGate := not_satW_of_andWitness cor31_witness

/-! ### Corollary 32 -/

/-- The two-cell map over `{0,1,2}`: `(t, c) ↦ (t, 2 if t = 1 ∧ c = 1 else 0)`. -/
def gateD3 : (Fin 2 → Fin 3) → (Fin 2 → Fin 3) := fun y => ![y 0, if y 0 = 1 ∧ y 1 = 1 then 2 else 0]

/-- Its AND witness, as the paper states it: `x = (1, 1)`, `a = c`, `v = 2`, `p' = q' = 0`. -/
def cor32_witness : AndWitness.Witness gateD3 where
  x := ![1, 1]
  p := 0
  q := 1
  p' := 0
  q' := 0
  a := 1
  v := 2
  hpq := by decide
  hp' := by decide
  hq' := by decide
  i1 := by decide
  ii := by decide
  iii := by decide

/-- **Corollary 32, reduction correctness** (two cells, three values), whole-state observation. -/
theorem cor32 (φ : AndWitness.CNF) (hφ : φ ≠ []) (n : ℕ) (hn : ∀ cl ∈ φ, ∀ l ∈ cl, l.1 < n) :
    DelEq (AndWitness.step gateD3 cor32_witness 0 1 φ) id (AndWitness.init cor32_witness 0)
      (AndWitness.pre φ n ++ [.Y, .Z]) (AndWitness.pre φ n ++ [.Z, .Y]) ↔ ¬ AndWitness.Sat φ :=
  AndWitness.andWitness_delEq_iff cor32_witness 0 1 φ (by decide) hφ n hn

/-- **Corollary 32, reduction correctness**, with the single observed cell `w`. -/
theorem cor32_w (φ : AndWitness.CNF) (hφ : φ ≠ []) (n : ℕ) (hn : ∀ cl ∈ φ, ∀ l ∈ cl, l.1 < n) :
    DelEq (AndWitness.step gateD3 cor32_witness 0 1 φ) (fun s => s .w) (AndWitness.init cor32_witness 0)
      (AndWitness.pre φ n ++ [.Y, .Z]) (AndWitness.pre φ n ++ [.Z, .Y]) ↔ ¬ AndWitness.Sat φ :=
  AndWitness.andWitness_delEq_w_iff cor32_witness 0 1 φ (by decide) hφ n hn

/-! ### Remark "Helpers change the complexity" -/

/-- `a := a + b (mod 3)` on cells `(a, b)`. -/
def addMod3 : (Fin 2 → Fin 3) → (Fin 2 → Fin 3) := fun y => ![y 0 + y 1, y 1]

/-- The AND witness the remark states: `x = (1, 1)`, `v = 2`, `p' = 0`, `q' = 0`. -/
def remark_helpers_witness : AndWitness.Witness addMod3 where
  x := ![1, 1]
  p := 0
  q := 1
  p' := 0
  q' := 0
  a := 0
  v := 2
  hpq := by decide
  hp' := by decide
  hq' := by decide
  i1 := by decide
  ii := by decide
  iii := by decide

/-! ### Proposition 36 -/

/-- `A(x₀, x₁, x₂) = (0, x₀ ⊕ x₂ ⊕ 1, x₀ ⊕ x₁ ⊕ x₂ ⊕ 1)`. -/
def affA : (Fin 3 → Bool) → (Fin 3 → Bool) := fun x =>
  ![false, xor (xor (x 0) (x 2)) true, xor (xor (xor (x 0) (x 1)) (x 2)) true]

/-- **Proposition 36, `A` is GF(2)-affine**: `A(x ⊕ y ⊕ z) = A x ⊕ A y ⊕ A z`. -/
theorem prop36_affine (x y z : Fin 3 → Bool) :
    affA (fun i => xor (xor (x i) (y i)) (z i)) = fun i => xor (xor (affA x i) (affA y i)) (affA z i) := by
  funext i
  fin_cases i <;> simp [affA] <;> cases x 0 <;> cases x 1 <;> cases x 2 <;> cases y 0 <;> cases y 1 <;>
    cases y 2 <;> cases z 0 <;> cases z 1 <;> cases z 2 <;> decide

/-- **Proposition 36, no coordinate of `A` has an AND witness.** -/
theorem prop36_noWitness : IsEmpty (AndWitness.Witness affA) := by
  constructor
  intro W
  -- over GF(2) the four corners of an affine coordinate xor to zero
  have key : ∀ (x : Fin 3 → Bool) (p q a : Fin 3), p ≠ q →
      xor (xor (affA x a) (affA (Function.update x p (!x p)) a))
        (xor (affA (Function.update x q (!x q)) a)
          (affA (Function.update (Function.update x p (!x p)) q (!x q)) a)) = false := by
    decide
  have hp : W.p' = !W.x W.p := by
    have := W.hp'; revert this; cases W.p' <;> cases W.x W.p <;> decide
  have hq : W.q' = !W.x W.q := by
    have := W.hq'; revert this; cases W.q' <;> cases W.x W.q <;> decide
  have k := key W.x W.p W.q W.a W.hpq
  rw [← hp, ← hq, W.i1] at k
  obtain ⟨h1, h2, h3⟩ := W.ii
  revert k h1 h2 h3
  cases W.v <;> cases affA (Function.update W.x W.p W.p') W.a <;> cases affA (Function.update W.x W.q W.q') W.a <;>
    cases affA (Function.update (Function.update W.x W.p W.p') W.q W.q') W.a <;> decide

/-- The word `ω = ω₁ ω₂ ω₃` on cells `c₀, …, c₄`: `ω₁ = A` on `(c₂, c₃, c₄)`, `ω₂` = "if `c₁ = 1` then `c₄ := 0`",
`ω₃ = A` on `(c₄, c₀, c₃)`; each label acts by `Step.act`. -/
noncomputable def omegaAct : Fin 3 → (Fin 5 → Bool) → (Fin 5 → Bool)
  | 0 => (⟨![2, 3, 4], by decide, affA⟩ : Step (Fin 5) Bool 3).act
  | 1 => (⟨![1, 4], by decide, condSetMap true false⟩ : Step (Fin 5) Bool 2).act
  | 2 => (⟨![4, 0, 3], by decide, affA⟩ : Step (Fin 5) Bool 3).act

lemma omega0 (s : Fin 5 → Bool) :
    omegaAct 0 s = ![s 0, s 1, false, xor (xor (s 2) (s 4)) true, xor (xor (xor (s 2) (s 3)) (s 4)) true] := by
  funext c
  let σ : Step (Fin 5) Bool 3 := ⟨![2, 3, 4], by decide, affA⟩
  show σ.act s c = _
  fin_cases c
  · exact σ.act_out s 0 (by decide)
  · exact σ.act_out s 1 (by decide)
  · exact σ.act_S s 0
  · exact σ.act_S s 1
  · exact σ.act_S s 2

lemma omega1 (s : Fin 5 → Bool) :
    omegaAct 1 s = ![s 0, s 1, s 2, s 3, if s 1 = true then false else s 4] := by
  funext c
  let σ : Step (Fin 5) Bool 2 := ⟨![1, 4], by decide, condSetMap true false⟩
  show σ.act s c = _
  fin_cases c
  · exact σ.act_out s 0 (by decide)
  · rw [show (⟨1, by decide⟩ : Fin 5) = σ.S 0 from rfl, σ.act_S s 0]; simp [σ, condSetMap]
  · exact σ.act_out s 2 (by decide)
  · exact σ.act_out s 3 (by decide)
  · rw [show (⟨4, by decide⟩ : Fin 5) = σ.S 1 from rfl, σ.act_S s 1]
    simp [σ, condSetMap]

lemma omega2 (s : Fin 5 → Bool) :
    omegaAct 2 s = ![xor (xor (s 4) (s 3)) true, s 1, s 2, xor (xor (xor (s 4) (s 0)) (s 3)) true, false] := by
  funext c
  let σ : Step (Fin 5) Bool 3 := ⟨![4, 0, 3], by decide, affA⟩
  show σ.act s c = _
  fin_cases c
  · exact σ.act_S s 1
  · exact σ.act_out s 1 (by decide)
  · exact σ.act_out s 2 (by decide)
  · exact σ.act_S s 2
  · exact σ.act_S s 0

/-- The word, in order. -/
def omegaWord : List (Fin 3) := [0, 1, 2]

/-- `Reach(s, ω, [c₀ = 0])`, decided by the eight kept sets. -/
lemma reach_omega_iff (s : Fin 5 → Bool) :
    Reach omegaAct s omegaWord {t | t 0 = false} ↔
      ∃ b₀ b₁ b₂ : Bool,
        (let s₁ := if b₀ then omegaAct 0 s else s
         let s₂ := if b₁ then omegaAct 1 s₁ else s₁
         let s₃ := if b₂ then omegaAct 2 s₂ else s₂
         s₃ 0 = false) := by
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨decide ((0 : Fin 3) ∈ K), decide ((1 : Fin 3) ∈ K), decide ((2 : Fin 3) ∈ K), ?_⟩
    simpa [omegaWord, run] using hK
  · rintro ⟨b₀, b₁, b₂, h⟩
    refine ⟨{l | (l = 0 ∧ b₀) ∨ (l = 1 ∧ b₁) ∨ (l = 2 ∧ b₂)}, ?_⟩
    simpa [omegaWord, run] using h

/-- The point `x = (1, 1, 0, 0, 0)`. -/
def x36 : Fin 5 → Bool := ![true, true, false, false, false]

/-- **Proposition 36, the AND face**: with `p = c₁` (off value 0) and `q = c₂` (off value 1), among the four corners
exactly `x` lies in `P_ω = {s : Reach(s, ω, [c₀ = 0])}`. -/
theorem prop36_corners :
    Reach omegaAct x36 omegaWord {t | t 0 = false} ∧
    ¬ Reach omegaAct (Function.update x36 1 false) omegaWord {t | t 0 = false} ∧
    ¬ Reach omegaAct (Function.update x36 2 true) omegaWord {t | t 0 = false} ∧
    ¬ Reach omegaAct (Function.update (Function.update x36 1 false) 2 true) omegaWord {t | t 0 = false} := by
  simp only [reach_omega_iff, omega0, omega1, omega2]
  decide

/-- The AND face as the structure Theorem 35 takes. -/
noncomputable def prop36_face : AndFace.Face omegaAct omegaWord where
  x := x36
  p := 1
  q := 2
  p' := false
  q' := true
  a := 0
  v := false
  hpq := by decide
  hp' := by decide
  hq' := by decide
  inP := by convert prop36_corners.1
  notP := by convert prop36_corners.2

/-- **Proposition 36, hardness with the helpers (reduction correctness)**: the reduction of Theorem 35 with copies of
`ω` (steps `A` and one conditional set) and the helpers is correct: for every nonempty CNF whose variables are below
`n`, the two histories are deletion-equivalent iff the CNF is unsatisfiable. -/
theorem prop36 (φ : AndFace.CNF) (hφ : φ ≠ []) (n : ℕ) (hn : ∀ cl ∈ φ, ∀ l ∈ cl, l.1 < n) :
    DelEq (AndFace.step prop36_face false true φ) id (AndFace.init prop36_face false)
      (AndFace.pre omegaWord φ n ++ [.Y, .Z]) (AndFace.pre omegaWord φ n ++ [.Z, .Y]) ↔ ¬ AndFace.Sat φ :=
  AndFace.andFace_delEq_iff prop36_face false true φ (by decide) (by decide) hφ n hn

end DeletionEquivalence.Corollaries
