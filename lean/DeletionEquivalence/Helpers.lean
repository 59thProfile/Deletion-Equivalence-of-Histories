import DeletionEquivalence.AndWitness
import DeletionEquivalence.ClosureC
import DeletionEquivalence.Alg

/-!
# The helper class, the AND-witness lemma, and Corollaries 32 and 33 (paper, Section "The AND-witness theorem")

* `const_satW`, `condSet_satW`: Lemma "Helpers satisfy W", for one-cell sets and two-cell conditional sets over any
  domain.
* `andWitness_not_satW`: Lemma "AND witness excludes W": a map with an AND witness at `a` fails W at `A = {a}`.
* `cor32_witness`, `cor32_delEq_iff`, `cor32_delEq_w_iff`: Corollary 32 (two cells, three values): the map
  `(t, c) ↦ (t, 2 if t = 1 ∧ c = 1 else 0)` has an AND witness, so the reduction of Theorem 29 applies to it, under
  whole-state observation and under the one-cell observer.
* `dichotomy_tractable`, `dichotomy_hard`, `dichotomy_incomplete`: Corollary 33. If every step satisfies W, the
  cylinder algorithm of Theorem 14 decides reachability exactly; a map with an AND witness fails W and carries the
  reduction of Theorem 29; and `a := a ∧ (b ⊕ c)` satisfies neither condition.

The complexity-class statements (P, coNP-completeness) are not formalized: Lean proves the correctness of the
algorithm and of the reduction.
-/

namespace DeletionEquivalence.Helpers

open DeletionEquivalence DeletionEquivalence.AndWitness

variable {D : Type*}

/-! ### Helpers satisfy W -/

/-- A map whose output does not depend on its input (in particular a one-cell set `c := δ`) satisfies W. -/
theorem const_satW {k : ℕ} (δ : Fin k → D) : SatW (fun _ : Fin k → D => δ) := by
  intro A α x hx
  refine ⟨A, le_rfl, fun y hy => ?_⟩
  rcases hx with h | h
  · exact Or.inl (fun i hi => (hy i hi).symm.trans (h i hi))
  · exact Or.inr h

/-- The two-cell conditional set "if `c = β` then `c' := δ`" on footprint `(c, c')`. -/
def condSet [DecidableEq D] (β δ : D) (x : Fin 2 → D) : Fin 2 → D :=
  fun j => if j = 0 then x 0 else if x 0 = β then δ else x 1

/-- **Lemma "Helpers satisfy W"**, conditional sets, any domain. -/
theorem condSet_satW [DecidableEq D] (β δ : D) : SatW (condSet β δ) := by
  intro A α x hx
  have h0 : ∀ y : Fin 2 → D, condSet β δ y 0 = y 0 := fun y => rfl
  have h1 : ∀ y : Fin 2 → D, condSet β δ y 1 = if y 0 = β then δ else y 1 := fun y => rfl
  have hA : A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = Finset.univ := by
    rcases Finset.eq_empty_or_nonempty A with h | h
    · exact Or.inl h
    by_cases a0 : (0 : Fin 2) ∈ A <;> by_cases a1 : (1 : Fin 2) ∈ A
    · right; right; right; ext j; fin_cases j <;> simp [a0, a1]
    · right; left; ext j; fin_cases j <;> simp [a0, a1]
    · right; right; left; ext j; fin_cases j <;> simp [a0, a1]
    · exfalso; obtain ⟨j, hj⟩ := h; fin_cases j <;> simp_all
  rcases hA with rfl | rfl | rfl | rfl
  · exact ⟨∅, le_rfl, fun y _ => Or.inl (by simp)⟩
  · -- `A = {c}`: the step does not change `c`
    refine ⟨{0}, le_rfl, fun y hy => Or.inl ?_⟩
    have hx0 : x 0 = α 0 := by
      rcases hx with h | h
      · exact h 0 (by simp)
      · have := h 0 (by simp); rwa [h0] at this
    simp only [Finset.mem_singleton, forall_eq]
    rw [← hy 0 (by simp)]; exact hx0
  · -- `A = {c'}`
    by_cases hx1 : x 1 = α 1
    · exact ⟨{1}, le_rfl, fun y hy => Or.inl (by
        simp only [Finset.mem_singleton, forall_eq]; rw [← hy 1 (by simp)]; exact hx1)⟩
    · have hf : (if x 0 = β then δ else x 1) = α 1 := by
        rcases hx with h | h
        · exact absurd (h 1 (by simp)) hx1
        · have := h 1 (by simp); rwa [h1] at this
      have hxb : x 0 = β := by
        by_contra hb; rw [if_neg hb] at hf; exact hx1 hf
      rw [if_pos hxb] at hf
      refine ⟨{0}, by simp, fun y hy => Or.inr ?_⟩
      simp only [Finset.mem_singleton, forall_eq, h1]
      have : y 0 = β := by rw [← hy 0 (by simp)]; exact hxb
      rw [if_pos this]; exact hf
  · exact ⟨Finset.univ, le_rfl, fun y hy => by
      have : y = x := funext fun j => (hy j (Finset.mem_univ j)).symm
      rw [this]; exact hx⟩

/-! ### An AND witness excludes W -/

/-- **Lemma "AND witness excludes W"**: a map with an AND witness at `a` fails W at `A = {a}`. -/
theorem andWitness_not_satW {k : ℕ} [DecidableEq D] {f : (Fin k → D) → (Fin k → D)} (W : Witness f) :
    ¬ SatW f := by
  classical
  intro h
  obtain ⟨T, hT, hy⟩ := h {W.a} (fun _ => W.v) W.x (Or.inr (by simp [W.i1]))
  have notQ : ∀ y, (y W.a ≠ W.v ∧ f y W.a ≠ W.v) → y ∉ Qset f {W.a} (fun _ => W.v) := by
    rintro y ⟨h1, h2⟩ (h | h)
    · exact h1 (h W.a (by simp))
    · exact h2 (h W.a (by simp))
  have hT1 : T.card ≤ 1 := by simpa using hT
  have hpq : ¬ (W.p ∈ T ∧ W.q ∈ T) := by
    rintro ⟨hp, hq⟩
    have : ({W.p, W.q} : Finset (Fin k)) ⊆ T := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi; rcases hi with rfl | rfl <;> assumption
    have := Finset.card_le_card this
    rw [Finset.card_pair W.hpq] at this
    omega
  by_cases hp : W.p ∈ T
  · -- `q` is free: `x^q` agrees with `x` on `T`
    have hq : W.q ∉ T := fun hq => hpq ⟨hp, hq⟩
    apply notQ (Function.update W.x W.q W.q') ⟨W.iii.2.2.1, W.ii.2.1⟩
    apply hy
    intro i hi
    have : i ≠ W.q := fun e => hq (e ▸ hi)
    simp [Function.update_of_ne this]
  by_cases hq : W.q ∈ T
  · apply notQ (Function.update W.x W.p W.p') ⟨W.iii.2.1, W.ii.1⟩
    apply hy
    intro i hi
    have : i ≠ W.p := fun e => hp (e ▸ hi)
    simp [Function.update_of_ne this]
  · apply notQ (Function.update (Function.update W.x W.p W.p') W.q W.q') ⟨W.iii.2.2.2, W.ii.2.2⟩
    apply hy
    intro i hi
    have h1 : i ≠ W.p := fun e => hp (e ▸ hi)
    have h2 : i ≠ W.q := fun e => hq (e ▸ hi)
    simp [Function.update_of_ne h1, Function.update_of_ne h2]

/-! ### Corollary 32: two cells, three values -/

/-- The map `(t, c) ↦ (t, 2 if t = 1 ∧ c = 1 else 0)` on `{0,1,2}²`. -/
def gate3 (x : Fin 2 → Fin 3) : Fin 2 → Fin 3 := fun j => if j = 0 then x 0 else if x 0 = 1 ∧ x 1 = 1 then 2 else 0

/-- Its AND witness: `x = (1, 1)`, `a = c`, `v = 2`, `p' = q' = 0`. -/
def cor32_witness : Witness gate3 where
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

/-- **Corollary 32**: for two-cell steps over a three-element domain, the reduction of Theorem 29 is correct with a
fixed finite library: the two histories are deletion-equivalent iff the CNF is unsatisfiable. -/
theorem cor32_delEq_iff (φ : CNF) (hφ : φ ≠ []) (n : ℕ) (hn : ∀ cl ∈ φ, ∀ l ∈ cl, l.1 < n) :
    DelEq (AndWitness.step gate3 cor32_witness 0 1 φ) id (AndWitness.init cor32_witness 0)
      (AndWitness.pre φ n ++ [.Y, .Z]) (AndWitness.pre φ n ++ [.Z, .Y]) ↔ ¬ Sat φ :=
  andWitness_delEq_iff cor32_witness 0 1 φ (by decide) hφ n hn

/-- **Corollary 32**, a single observed cell. -/
theorem cor32_delEq_w_iff (φ : CNF) (hφ : φ ≠ []) (n : ℕ) (hn : ∀ cl ∈ φ, ∀ l ∈ cl, l.1 < n) :
    DelEq (AndWitness.step gate3 cor32_witness 0 1 φ) (fun s => s .w) (AndWitness.init cor32_witness 0)
      (AndWitness.pre φ n ++ [.Y, .Z]) (AndWitness.pre φ n ++ [.Z, .Y]) ↔ ¬ Sat φ :=
  andWitness_delEq_w_iff cor32_witness 0 1 φ (by decide) hφ n hn

/-- The map of Corollary 32 fails W. -/
theorem gate3_not_satW : ¬ SatW gate3 := andWitness_not_satW cor32_witness

/-! ### Corollary 33: the dichotomy relative to the helpers -/

lemma satWs_of_satW {k : ℕ} {f : (Fin k → D) → (Fin k → D)} (h : SatW f) (s : ℕ) : SatWs s f :=
  fun A _ α x hx => h A α x hx

/-- **Corollary 33, tractable side** (correctness): if every step of the word satisfies W, the cylinder algorithm of
Theorem 14 decides reachability exactly, for every target given by cylinders of width `≤ w`. -/
theorem dichotomy_tractable {C : Type*} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Nonempty D]
    {L : Type*} (stepOf : L → Σ k, Step C D k) (u : List L) (hn : u.Nodup) (w : ℕ)
    (hW : ∀ l ∈ u, SatW (stepOf l).2.f) (T : Finset (Cy C D)) (hT : ∀ π ∈ T, width π ≤ w)
    (s₀ : C → D) :
    Reach (fun l => (stepOf l).2.act) s₀ u (cover T) ↔
      ∃ π ∈ alg (u.map stepOf) T, s₀ ∈ cyl π :=
  alg_reach stepOf u hn w (fun l hl => satWs_of_satW (hW l hl) _) T hT s₀

/-- **Corollary 33, hard side**: a map with an AND witness fails W, and the reduction of Theorem 29 over it and the
helpers is correct. -/
theorem dichotomy_hard {k : ℕ} [DecidableEq D] {f : (Fin k → D) → (Fin k → D)} (W : Witness f) (z₀ z₁ : D)
    (hz : z₀ ≠ z₁) (φ : CNF) (hφ : φ ≠ []) (n : ℕ) (hn : ∀ cl ∈ φ, ∀ l ∈ cl, l.1 < n) :
    ¬ SatW f ∧ (DelEq (AndWitness.step f W z₀ z₁ φ) id (AndWitness.init W z₀)
      (AndWitness.pre φ n ++ [.Y, .Z]) (AndWitness.pre φ n ++ [.Z, .Y]) ↔ ¬ Sat φ) :=
  ⟨andWitness_not_satW W, andWitness_delEq_iff W z₀ z₁ φ hz hφ n hn⟩

/-- `a := a ∧ (b ⊕ c)` on three Boolean cells. -/
def andXor (x : Fin 3 → Bool) : Fin 3 → Bool := fun j => if j = 0 then x 0 && (x 1 ^^ x 2) else x j

/-- The decidable form of "has an AND witness". -/
def HasAndWitness {k : ℕ} [DecidableEq D] (f : (Fin k → D) → (Fin k → D)) : Prop :=
  ∃ x : Fin k → D, ∃ p q : Fin k, ∃ p' q' : D, ∃ a : Fin k, ∃ v : D,
    p ≠ q ∧ p' ≠ x p ∧ q' ≠ x q ∧ f x a = v ∧
    (f (Function.update x p p') a ≠ v ∧ f (Function.update x q q') a ≠ v ∧
      f (Function.update (Function.update x p p') q q') a ≠ v) ∧
    (x a ≠ v ∧ Function.update x p p' a ≠ v ∧ Function.update x q q' a ≠ v ∧
      Function.update (Function.update x p p') q q' a ≠ v)

lemma hasAndWitness_of {k : ℕ} [DecidableEq D] {f : (Fin k → D) → (Fin k → D)} (W : Witness f) :
    HasAndWitness f :=
  ⟨W.x, W.p, W.q, W.p', W.q', W.a, W.v, W.hpq, W.hp', W.hq', W.i1, W.ii, W.iii⟩

lemma andXor_noWitness : ¬ HasAndWitness andXor := by
  unfold HasAndWitness andXor
  decide

lemma andXor_not_satW : ¬ SatW andXor := by
  intro h
  obtain ⟨T, hT, hy⟩ := h {0} (fun _ => false) ![true, false, false] (Or.inr (by decide))
  revert hT hy
  revert T
  simp only [Finset.card_singleton, Agree, Qset, Set.mem_ofPred_eq, Finset.mem_singleton, forall_eq,
    andXor]
  decide

/-- **Corollary 33, incompleteness**: `a := a ∧ (b ⊕ c)` fails W and has no AND witness. -/
theorem dichotomy_incomplete : ¬ SatW andXor ∧ IsEmpty (Witness andXor) :=
  ⟨andXor_not_satW, ⟨fun W => andXor_noWitness (hasAndWitness_of W)⟩⟩

end DeletionEquivalence.Helpers
