import DeletionEquivalence.Core

/-!
# Affine steps (paper, Theorem "Affine steps")

Over a field `F`, represent a set of states by a subspace `U` of `F`-valued functions:
`RepF U = {s | ∃ g ∈ U, g s ≠ 0}`. Skip-or-apply regression is exactly `U ↦ U + U ∘ f` for *every* map
(`repF_regress`), so the iterated span decides subsequence reachability exactly (`spanF_exact`); this is the paper's
remark that the span identity holds for every map.

Affinity is used only for size. With `D = ZMod p`, `p` prime, let `L = span{1, x_c}` (affine functions). Precomposition
by an affine step keeps `L`, hence keeps `L^m` (it is an algebra map). The indicator of a target that depends on at
most `w` cells is `Σ_α Π_{c ∈ W} (1 - (x_c - α_c)^{p-1})`, which lies in `L^{w(p-1)}` (`target_ind_mem`). So every
subspace the algorithm builds lies in `L^{w(p-1)}`, of dimension at most `M = binom(N + w(p-1), w(p-1)) ≤ (N + 1)^{w(p-1)}` (`affine_steps`).

Not formalized: the running time (Gaussian elimination), and the corollary for deletion-equivalence (which goes
through BUBBLE).
-/

namespace DeletionEquivalence

open Classical

section Field

variable {F : Type*} [Field F]

/-- Precomposition by `f : T → S`, as an `F`-algebra map. -/
def preF {S T : Type*} (f : T → S) : (S → F) →ₐ[F] (T → F) where
  toFun g := g ∘ f
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] lemma preF_apply {S T : Type*} (f : T → S) (g : S → F) (t : T) : preF f g t = g (f t) := rfl

/-- The set a subspace represents: where some member is nonzero. -/
def RepF {S : Type*} (U : Submodule F (S → F)) : Set S := {s | ∃ g ∈ U, g s ≠ 0}

/-- **Regression in the span representation, any field, any map.** -/
theorem repF_regress {S : Type*} (f : S → S) (U : Submodule F (S → F)) :
    RepF (U ⊔ U.map (preF f).toLinearMap) = regress f (RepF U) := by
  ext s
  simp only [RepF, regress, Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨g, hg, h1⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hg
    obtain ⟨g₂, hg₂, rfl⟩ := Submodule.mem_map.mp hz
    by_cases hys : y s = 0
    · refine Or.inr ⟨g₂, hg₂, ?_⟩
      simpa [hys] using h1
    · exact Or.inl ⟨y, hy, hys⟩
  · rintro (⟨g, hg, h⟩ | ⟨g, hg, h⟩)
    · exact ⟨g, Submodule.mem_sup_left hg, h⟩
    · exact ⟨preF f g, Submodule.mem_sup_right (Submodule.mem_map_of_mem hg), h⟩

/-- The span algorithm over `F`. -/
def spanAlgF {S L : Type*} (σ : L → S → S) (u : List L) (U : Submodule F (S → F)) : Submodule F (S → F) :=
  u.foldr (fun l U => U ⊔ U.map (preF (σ l)).toLinearMap) U

/-- **Exactness**: for a duplicate-free word, the states from which some subsequence reaches the represented target
are exactly the states the final subspace represents. Any maps. -/
theorem spanF_exact {S L : Type*} (σ : L → S → S) (u : List L) (hn : u.Nodup) (U : Submodule F (S → F)) :
    {s | Reach σ s u (RepF U)} = RepF (spanAlgF σ u U) := by
  rw [reach_eq_regress σ _ u hn]
  induction u with
  | nil => rfl
  | cons l u ih =>
    simp only [List.foldr_cons, spanAlgF] at ih ⊢
    rw [ih (List.nodup_cons.mp hn).2, repF_regress]

theorem spanF_stays {S L : Type*} (σ : L → S → S) (V : Submodule F (S → F))
    (hV : ∀ l, V.map (preF (σ l)).toLinearMap ≤ V) (u : List L) (U : Submodule F (S → F)) (hU : U ≤ V) :
    spanAlgF σ u U ≤ V := by
  induction u with
  | nil => exact hU
  | cons l u ih => exact sup_le ih ((Submodule.map_mono ih).trans (hV l))

/-- A 0/1 indicator represents its set. -/
lemma repF_span_ind {S : Type*} (P : Set S) (φ : S → F) (hφ : ∀ s, φ s = if s ∈ P then 1 else 0) :
    RepF (Submodule.span F {φ}) = P := by
  ext s
  simp only [RepF, Set.mem_ofPred_eq, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, h⟩
    by_contra hs
    apply h; simp [hφ, hs]
  · intro hs
    exact ⟨φ, ⟨1, one_smul _ _⟩, by simp [hφ, hs]⟩

end Field

/-! ## `ZMod p`, affine steps -/

section Affine

variable {C : Type*} [Fintype C] {p : ℕ} [hp : Fact p.Prime]

/-- The coordinate function `x_c`. -/
def xc (c : C) : (C → ZMod p) → ZMod p := fun s => s c

variable (C p) in
/-- `1` and the coordinate functions. -/
noncomputable def gensA : Finset ((C → ZMod p) → ZMod p) := insert 1 (Finset.univ.image xc)

variable (C p) in
/-- `L = span{1, x_c}`: the affine functions. -/
noncomputable def LA : Submodule (ZMod p) ((C → ZMod p) → ZMod p) :=
  Submodule.span (ZMod p) (gensA C p : Set _)

lemma one_mem_LA : (1 : (C → ZMod p) → ZMod p) ∈ LA C p := Submodule.subset_span (by simp [gensA])

lemma xc_mem_LA (c : C) : xc c ∈ LA C p :=
  Submodule.subset_span (by
    simp only [gensA, Finset.coe_insert, Finset.coe_image]
    exact Set.mem_insert_of_mem _ ⟨c, by simp, rfl⟩)

/-- An affine step: every output coordinate is `a₀ + Σ a_i x_i`. -/
def AffineStep (f : (C → ZMod p) → (C → ZMod p)) : Prop :=
  ∀ c, ∃ a₀ : ZMod p, ∃ a : C → ZMod p, ∀ s, f s c = a₀ + ∑ i, a i * s i

lemma map_LA_le (f : (C → ZMod p) → (C → ZMod p)) (hf : AffineStep f) :
    (LA C p).map (preF f).toLinearMap ≤ LA C p := by
  rw [LA, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨g, hg, rfl⟩
  simp only [gensA, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff] at hg
  rcases hg with rfl | ⟨c, _, rfl⟩
  · simp only [AlgHom.toLinearMap_apply, map_one]; exact one_mem_LA
  · obtain ⟨a₀, a, ha⟩ := hf c
    have : (preF f).toLinearMap (xc c) = a₀ • (1 : (C → ZMod p) → ZMod p) + ∑ i, a i • xc i := by
      funext s
      simp [xc, ha, Finset.sum_apply]
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ one_mem_LA)
      (Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (xc_mem_LA i)))

/-- Precomposition by an affine step keeps `L^m`. -/
lemma map_LA_pow_le (f : (C → ZMod p) → (C → ZMod p)) (hf : AffineStep f) (m : ℕ) :
    (LA C p ^ m).map (preF f).toLinearMap ≤ LA C p ^ m := by
  rw [Submodule.map_pow]
  have h1 := map_LA_le f hf
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, pow_succ]; exact mul_le_mul' ih h1

lemma one_le_LA : (1 : Submodule (ZMod p) ((C → ZMod p) → ZMod p)) ≤ LA C p :=
  Submodule.one_le.mpr one_mem_LA

lemma LA_pow_mono {a b : ℕ} (h : a ≤ b) : LA C p ^ a ≤ LA C p ^ b :=
  pow_le_pow_right' one_le_LA h

lemma prod_mem_LA_pow (m : ℕ) (g : C → (C → ZMod p) → ZMod p) (hg : ∀ c, g c ∈ LA C p ^ m) (W : Finset C) :
    ∏ c ∈ W, g c ∈ LA C p ^ (m * W.card) := by
  induction W using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, mul_zero, pow_zero]
    exact Submodule.one_le.mp le_rfl
  | insert a W ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, mul_add, mul_one, add_comm, pow_add]
    exact Submodule.mul_mem_mul (hg a) ih

/-- `1 - (x_c - v)^{p-1}` is the indicator `[x_c = v]` (Fermat) and lies in `L^{p-1}`. -/
lemma fermat_ind (c : C) (v : ZMod p) (s : C → ZMod p) :
    (1 - (s c - v) ^ (p - 1) : ZMod p) = if s c = v then 1 else 0 := by
  by_cases h : s c = v
  · rw [if_pos h, h, sub_self, zero_pow (by have := hp.out.two_le; omega), sub_zero]
  · rw [if_neg h, ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr h), sub_self]

lemma fermat_mem (c : C) (v : ZMod p) :
    (1 - (xc c - v • 1) ^ (p - 1) : (C → ZMod p) → ZMod p) ∈ LA C p ^ (p - 1) := by
  refine Submodule.sub_mem _ ?_ (Submodule.pow_mem_pow _ ?_ _)
  · exact Submodule.one_le.mp (one_le_pow_of_one_le' one_le_LA _)
  · exact Submodule.sub_mem _ (xc_mem_LA c) (Submodule.smul_mem _ _ one_mem_LA)

/-- `P` depends only on the cells in `W`. -/
def DependsOn (P : Set (C → ZMod p)) (W : Finset C) : Prop :=
  ∀ s t, (∀ c ∈ W, s c = t c) → (s ∈ P ↔ t ∈ P)

/-- The indicator of a target that depends on `W`: a sum over the patterns on `W` that lie in `P`. -/
noncomputable def targetInd (P : Set (C → ZMod p)) (W : Finset C) : (C → ZMod p) → ZMod p :=
  ∑ α ∈ Finset.univ.filter (fun t : C → ZMod p => t ∈ P ∧ ∀ c, c ∉ W → t c = 0),
    ∏ c ∈ W, (1 - (xc c - α c • 1) ^ (p - 1))

lemma targetInd_apply (P : Set (C → ZMod p)) (W : Finset C) (hP : DependsOn P W) (s : C → ZMod p) :
    targetInd P W s = if s ∈ P then 1 else 0 := by
  have hterm : ∀ α : C → ZMod p, (∏ c ∈ W, (1 - (xc c - α c • 1) ^ (p - 1) : (C → ZMod p) → ZMod p)) s =
      if ∀ c ∈ W, s c = α c then 1 else 0 := by
    intro α
    rw [Finset.prod_apply]
    simp only [Pi.sub_apply, Pi.pow_apply, Pi.one_apply, Pi.smul_apply, smul_eq_mul, mul_one, xc, fermat_ind]
    rw [Finset.prod_ite_zero, Finset.prod_const_one]; congr
  let α₀ : C → ZMod p := fun c => if c ∈ W then s c else 0
  have hα₀ : ∀ c ∈ W, s c = α₀ c := fun c hc => by simp [α₀, hc]
  unfold targetInd
  rw [Finset.sum_apply]
  simp only [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hfilt : (Finset.univ.filter (fun t : C → ZMod p => t ∈ P ∧ ∀ c, c ∉ W → t c = 0)).filter
      (fun α => ∀ c ∈ W, s c = α c) = if s ∈ P then {α₀} else ∅ := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hαP, hα0⟩, hαs⟩
      have hαeq : α = α₀ := funext fun c => by
        by_cases hc : c ∈ W
        · rw [← hαs c hc]; simp [α₀, hc]
        · rw [hα0 c hc]; simp [α₀, hc]
      have hsP : s ∈ P := (hP s α hαs).mpr hαP
      simp [hsP, hαeq]
    · intro h
      by_cases hsP : s ∈ P
      · rw [if_pos hsP, Finset.mem_singleton] at h
        subst h
        exact ⟨⟨(hP s α₀ hα₀).mp hsP, fun c hc => by simp [α₀, hc]⟩, hα₀⟩
      · rw [if_neg hsP] at h; simp at h
  rw [hfilt]
  by_cases hsP : s ∈ P <;> simp [hsP]

/-- The target indicator has degree at most `w(p-1)`. -/
lemma target_ind_mem (P : Set (C → ZMod p)) (W : Finset C) (w : ℕ) (hW : W.card ≤ w) :
    targetInd P W ∈ LA C p ^ (w * (p - 1)) := by
  refine Submodule.sum_mem _ (fun α _ => ?_)
  have := prod_mem_LA_pow (p - 1) (fun c => (1 - (xc c - α c • 1) ^ (p - 1))) (fun c => fermat_mem c (α c)) W
  exact LA_pow_mono (by rw [mul_comm]; exact Nat.mul_le_mul_right _ hW) this

/-- `binom(N + m, m) ≤ (N + 1)^m`. -/
lemma choose_add_le (N m : ℕ) : (N + m).choose m ≤ (N + 1) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := Nat.add_one_mul_choose_eq (N + m) m
    have hle : N + m + 1 ≤ (N + 1) * (m + 1) := by nlinarith
    have key : (N + (m + 1)).choose (m + 1) * (m + 1) ≤ (N + 1) ^ (m + 1) * (m + 1) := by
      rw [show N + (m + 1) = N + m + 1 by omega, ← h]
      calc (N + m + 1) * (N + m).choose m ≤ ((N + 1) * (m + 1)) * (N + 1) ^ m := Nat.mul_le_mul hle ih
        _ = (N + 1) ^ (m + 1) * (m + 1) := by ring
    exact Nat.le_of_mul_le_mul_right key (Nat.succ_pos m)

lemma finrank_LA_pow_le (m : ℕ) :
    Module.finrank (ZMod p) (LA C p ^ m : Submodule _ _) ≤ (Fintype.card C + 1) ^ m := by
  rw [LA, Submodule.span_pow, ← Finset.coe_pow]
  refine le_trans (finrank_span_finset_le_card _) (le_trans Finset.card_pow_le (Nat.pow_le_pow_left ?_ m))
  refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
  exact le_trans Finset.card_image_le (by simp)

open scoped Pointwise in
/-- Stars and bars for pointwise powers: `|s^n| ≤ binom(|s| + n - 1, n)` in a commutative monoid. -/
lemma card_pow_le_choose {M : Type*} [CommMonoid M] [DecidableEq M] (s : Finset M) (n : ℕ) :
    (s ^ n).card ≤ (s.card + n - 1).choose n := by
  have hsub : s ^ n ⊆ (Finset.univ : Finset (Sym s n)).image (fun t => (t.1.map Subtype.val).prod) := by
    intro a ha
    obtain ⟨f, rfl⟩ := Finset.mem_pow.mp ha
    refine Finset.mem_image.mpr ⟨⟨(List.ofFn f : Multiset s), by simp⟩, Finset.mem_univ _, ?_⟩
    simp only [Multiset.map_coe, Multiset.prod_coe, List.map_ofFn]
    rfl
  calc (s ^ n).card ≤ _ := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Sym s n)).card := Finset.card_image_le
    _ = (s.card + n - 1).choose n := by
        rw [Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_coe]

open scoped Pointwise in
/-- The paper's count: `dim L^m ≤ binom(N + m, m)`. -/
lemma finrank_LA_pow_le_choose (m : ℕ) :
    Module.finrank (ZMod p) (LA C p ^ m : Submodule _ _) ≤ (Fintype.card C + m).choose m := by
  rw [LA, Submodule.span_pow, ← Finset.coe_pow]
  have hg : (gensA C p).card ≤ Fintype.card C + 1 :=
    le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (le_trans Finset.card_image_le (by simp)))
  have h1 := finrank_span_finset_le_card (R := ZMod p) (gensA C p ^ m)
  have h2 := card_pow_le_choose (gensA C p) m
  have h3 := Nat.choose_le_choose m (show (gensA C p).card + m - 1 ≤ Fintype.card C + m by omega)
  exact le_trans h1 (le_trans h2 h3)

/-- **Theorem "Affine steps"** (paper): over `ZMod p`, `p` prime, for affine steps and a target that depends on at most
`w` cells, the span algorithm decides subsequence reachability exactly, and every subspace it builds lies in the space
`L^{w(p-1)}` of polynomials of degree `≤ w(p-1)`, of dimension at most `binom(N + w(p-1), w(p-1)) ≤ (N + 1)^{w(p-1)}`.
-/
theorem affine_steps {L : Type*} (σ : L → (C → ZMod p) → (C → ZMod p)) (hσ : ∀ l, AffineStep (σ l))
    (u : List L) (hn : u.Nodup) (P : Set (C → ZMod p)) (W : Finset C) (w : ℕ) (hW : W.card ≤ w)
    (hP : DependsOn P W) (s₀ : C → ZMod p) :
    (Reach σ s₀ u P ↔ ∃ g ∈ spanAlgF σ u (Submodule.span (ZMod p) {targetInd P W}), g s₀ ≠ 0) ∧
      spanAlgF σ u (Submodule.span (ZMod p) {targetInd P W}) ≤ LA C p ^ (w * (p - 1)) ∧
      Module.finrank (ZMod p) (LA C p ^ (w * (p - 1)) : Submodule _ _) ≤
        (Fintype.card C + w * (p - 1)).choose (w * (p - 1)) ∧
      (Fintype.card C + w * (p - 1)).choose (w * (p - 1)) ≤ (Fintype.card C + 1) ^ (w * (p - 1)) := by
  have hrep : RepF (Submodule.span (ZMod p) {targetInd P W}) = P :=
    repF_span_ind P _ (targetInd_apply P W hP)
  refine ⟨?_, ?_, finrank_LA_pow_le_choose _, choose_add_le _ _⟩
  · have := spanF_exact σ u hn (Submodule.span (ZMod p) {targetInd P W})
    rw [hrep] at this
    have h2 : s₀ ∈ {s | Reach σ s u P} ↔ s₀ ∈ RepF (spanAlgF σ u (Submodule.span (ZMod p) {targetInd P W})) := by
      rw [this]
    exact h2
  · apply spanF_stays σ _ (fun l => map_LA_pow_le (σ l) (hσ l) _) u
    exact (Submodule.span_singleton_le_iff_mem _ _).mpr (target_ind_mem P W w hW)

end Affine

end DeletionEquivalence
