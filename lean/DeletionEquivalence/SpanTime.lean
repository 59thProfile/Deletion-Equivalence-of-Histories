import DeletionEquivalence.Affine
import DeletionEquivalence.SpanCause
import DeletionEquivalence.Cost

/-!
# Running time of the span algorithms (paper, Theorem "Affine steps"; cause note, Theorems 7 and 8, P side)

Both span algorithms are folds of `U ↦ U ⊔ U ∘ σ` along a word. Written as programs in the cost model, each stage is
charged by assumption (M6) of `Cost.lean`: `3 A³ field` for an ambient space of dimension `A`.

* `spanT_val`: the program computes the span algorithm's subspace; `spanT_cost`: it costs `n · 3 A³ field`.
* `affine_time`: for affine steps over `ZMod p` and a target on `≤ w` cells, the program decides reachability, every
  subspace lies in `L^{w(p-1)}`, of dimension `A ≤ binom(N + w(p-1), w(p-1)) ≤ (N + 1)^{w(p-1)}`, and the cost is
  `n · 3 A³ field + A² field`: polynomial in `n` and `N` for fixed `p`, `w`.
* `thm8_time`, `thm7_time`: the cause pipeline (span along `v` in the pair system, pull back through the diagonal,
  span along `u`) for one-hot affine steps (unary, XOR-form, GF(2)-affine): exact, inside spaces of dimension
  `≤ (2Nd + 1)²`, at cost `(|u| + |v| + 1) · 3 A³ field + A² field` with `A = (2Nd + 1)²`.

The proved part is exactness and the dimension bound that makes the charge honest; the operation count of Gaussian
elimination is the model's assumption (M6), not a theorem.
-/

namespace DeletionEquivalence

open Classical Timed

variable {L : Type*} (M : CostModel) {F X : Type*} [Field F] [AddCommGroup X] [Module F X]

/-- The span stage fold. -/
def foldSpan (φ : L → X →ₗ[F] X) (u : List L) (U : Submodule F X) : Submodule F X :=
  u.foldr (fun l U => U ⊔ U.map (φ l)) U

/-- The span algorithm as a program: one charged stage per label, last label first. -/
noncomputable def spanT (A : ℕ) (φ : L → X →ₗ[F] X) : List L → Submodule F X → Timed (Submodule F X)
  | [], U => charge 0 U
  | l :: u, U => bind (spanT A φ u U) fun U' => charge (3 * A ^ 3 * M.field) (U' ⊔ U'.map (φ l))

lemma spanT_val (A : ℕ) (φ : L → X →ₗ[F] X) (u : List L) (U : Submodule F X) :
    (spanT M A φ u U).val = foldSpan φ u U := by
  induction u with
  | nil => rfl
  | cons l u ih => simp only [spanT, bind_val, charge_val, ih, foldSpan, List.foldr_cons]

lemma spanT_cost (A : ℕ) (φ : L → X →ₗ[F] X) (u : List L) (U : Submodule F X) :
    (spanT M A φ u U).cost = u.length * (3 * A ^ 3 * M.field) := by
  induction u with
  | nil => simp [spanT]
  | cons l u ih => simp only [spanT, bind_cost, charge_cost, ih, List.length_cons]; ring

/-! ## Affine steps -/

section Affine

variable {C : Type*} [Fintype C] (p : ℕ) [Fact p.Prime]

/-- The affine span algorithm, plus the evaluation at `s₀`. -/
noncomputable def affineT (A : ℕ) (σ : L → (C → ZMod p) → (C → ZMod p)) (u : List L)
    (U : Submodule (ZMod p) ((C → ZMod p) → ZMod p)) (s₀ : C → ZMod p) : Timed Bool :=
  bind (spanT M A (fun l => (preF (σ l)).toLinearMap) u U) fun U' =>
    charge (A ^ 2 * M.field) (decide (∃ g ∈ U', g s₀ ≠ 0))

/-- **Theorem "Affine steps", with its running time** (in the cost model): the program decides subsequence
reachability; every subspace lies in `L^{w(p-1)}`, of dimension at most `A = binom(N + w(p-1), w(p-1))
≤ (N + 1)^{w(p-1)}`; and the cost is `n · 3 A³ field + A² field`. -/
theorem affine_time (σ : L → (C → ZMod p) → (C → ZMod p)) (hσ : ∀ l, AffineStep (σ l))
    (u : List L) (hn : u.Nodup) (P : Set (C → ZMod p)) (W : Finset C) (w : ℕ) (hW : W.card ≤ w)
    (hP : DependsOn P W) (s₀ : C → ZMod p) :
    let A := (Fintype.card C + w * (p - 1)).choose (w * (p - 1))
    let U₀ := Submodule.span (ZMod p) {targetInd P W}
    ((affineT M p A σ u U₀ s₀).val = true ↔ Reach σ s₀ u P) ∧
      spanAlgF σ u U₀ ≤ LA C p ^ (w * (p - 1)) ∧
      Module.finrank (ZMod p) (LA C p ^ (w * (p - 1)) : Submodule _ _) ≤ A ∧
      A ≤ (Fintype.card C + 1) ^ (w * (p - 1)) ∧
      (affineT M p A σ u U₀ s₀).cost = u.length * (3 * A ^ 3 * M.field) + A ^ 2 * M.field := by
  intro A U₀
  obtain ⟨h1, h2, h3, h4⟩ := affine_steps (p := p) σ hσ u hn P W w hW hP s₀
  have hv : (spanT M A (fun l => (preF (σ l)).toLinearMap) u U₀).val = spanAlgF σ u U₀ := by
    rw [spanT_val]; rfl
  refine ⟨?_, h2, h3, h4, ?_⟩
  · simp only [affineT, bind_val, charge_val, decide_eq_true_iff, hv]
    exact h1.symm
  · simp only [affineT, bind_cost, charge_cost, spanT_cost]

end Affine

/-! ## The cause note's Theorems 7 and 8, P side -/

section Cause

variable {C D : Type*} [Fintype C] [Fintype D] [DecidableEq C] [DecidableEq D]

/-- The cause pipeline as a program: span along `v` in the pair system, pull back through the diagonal (one more
charged stage), span along `u`, evaluate at `s₀`. -/
noncomputable def causeT (A : ℕ) (σ : L → (C → D) → (C → D)) (u v : List L) (e : L)
    (W : Submodule (ZMod 2) ((C → D) × (C → D) → ZMod 2)) (s₀ : C → D) : Timed Bool :=
  bind (spanT M A (fun l => (pre (pairStep σ l)).toLinearMap) v W) fun W' =>
  bind (charge (3 * A ^ 3 * M.field) (W'.map (pre (diag σ e)).toLinearMap)) fun U =>
  bind (spanT M A (fun l => (pre (σ l)).toLinearMap) u U) fun U' =>
    charge (A ^ 2 * M.field) (decide (s₀ ∈ Rep U'))

lemma causeT_val (A : ℕ) (σ : L → (C → D) → (C → D)) (u v : List L) (e : L)
    (W : Submodule (ZMod 2) ((C → D) × (C → D) → ZMod 2)) (s₀ : C → D) :
    (causeT M A σ u v e W s₀).val = decide (s₀ ∈ Rep (causeSpan σ u v e W)) := by
  simp only [causeT, bind_val, charge_val, spanT_val]
  rfl

lemma causeT_cost (A : ℕ) (σ : L → (C → D) → (C → D)) (u v : List L) (e : L)
    (W : Submodule (ZMod 2) ((C → D) × (C → D) → ZMod 2)) (s₀ : C → D) :
    (causeT M A σ u v e W s₀).cost = (u.length + v.length + 1) * (3 * A ^ 3 * M.field) + A ^ 2 * M.field := by
  simp only [causeT, bind_cost, charge_cost, spanT_cost, bind_val, charge_val]; ring

/-- **Cause note, Theorem 8, P side, with its running time** (in the cost model): for one-hot affine steps (unary,
XOR-form or GF(2)-affine coordinates) and a one-cell observer, the program decides actual causation; every subspace
lies in a space of dimension at most `A = (2Nd + 1)²`; the cost is `(|u| + |v| + 1) · 3 A³ field + A² field`. -/
theorem thm8_time (σ : L → (C → D) → (C → D)) (hσ : ∀ l, OneHotAffine (σ l)) (o : C) (s₀ : C → D)
    (u v : List L) (e : L) (hn : (u ++ e :: v).Nodup) :
    let A := (2 * (Fintype.card C * Fintype.card D) + 1) ^ 2
    ((causeT M A σ u v e (Submodule.span (ZMod 2) {diffInd o}) s₀).val = true ↔
        ActualCause σ (fun s => s o) s₀ (u ++ e :: v) e) ∧
      spanAlg (pairStep σ) v (Submodule.span (ZMod 2) {diffInd o}) ≤ L2 C D ^ 2 ∧
      causeSpan σ u v e (Submodule.span (ZMod 2) {diffInd o}) ≤ L1 C D ^ 2 ∧
      Module.finrank (ZMod 2) (L2 C D ^ 2 : Submodule _ _) ≤ A ∧
      Module.finrank (ZMod 2) (L1 C D ^ 2 : Submodule _ _) ≤ A ∧
      (causeT M A σ u v e (Submodule.span (ZMod 2) {diffInd o}) s₀).cost =
        (u.length + v.length + 1) * (3 * A ^ 3 * M.field) + A ^ 2 * M.field := by
  intro A
  obtain ⟨h1, h2, h3, h4, h5⟩ := thm8_P σ hσ o s₀ u v e hn
  refine ⟨?_, h2, h3, h4, le_trans h5 (Nat.pow_le_pow_left (by omega) 2), causeT_cost M A σ u v e _ s₀⟩
  rw [causeT_val, decide_eq_true_iff]; exact h1.symm

/-- **Cause note, Theorem 7, P side, with its running time**: the same for original Halpern–Pearl causation. -/
theorem thm7_time (σ : L → (C → D) → (C → D)) (hσ : ∀ l, OneHotAffine (σ l)) (o : C) (s₀ : C → D)
    (u v : List L) (e : L) (hn : (u ++ e :: v).Nodup) :
    let z := run σ Set.univ (u ++ e :: v) s₀ o
    let A := (2 * (Fintype.card C * Fintype.card D) + 1) ^ 2
    ((causeT M A σ u v e (Submodule.span (ZMod 2) {hpInd o z}) s₀).val = true ↔
        HPCause σ (fun s => s o) s₀ (u ++ e :: v) e) ∧
      spanAlg (pairStep σ) v (Submodule.span (ZMod 2) {hpInd o z}) ≤ L2 C D ^ 2 ∧
      causeSpan σ u v e (Submodule.span (ZMod 2) {hpInd o z}) ≤ L1 C D ^ 2 ∧
      (causeT M A σ u v e (Submodule.span (ZMod 2) {hpInd o z}) s₀).cost =
        (u.length + v.length + 1) * (3 * A ^ 3 * M.field) + A ^ 2 * M.field := by
  intro z A
  obtain ⟨h1, h2, h3⟩ := thm7_P σ hσ o s₀ u v e hn
  refine ⟨?_, h2, h3, causeT_cost M A σ u v e _ s₀⟩
  rw [causeT_val, decide_eq_true_iff]; exact h1.symm

end Cause

end DeletionEquivalence
