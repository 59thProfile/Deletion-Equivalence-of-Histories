import DeletionEquivalence.Cause

/-!
# The span algorithm is exact (the span identity of the affine theorem; used for the P sides of the cause note's Theorems 7 and 8)

A set of states is represented by a subspace `W` of GF(2)-valued functions: `Rep W = {s | ∃ g ∈ W, g s = 1}`.
Skip-or-apply regression through a step `f` is exactly `W ↦ W ⊔ (W ∘ f)` (`rep_regress`), because over GF(2) a sum
equal to `1` has a summand equal to `1`. So subsequence reachability along a word is `Rep` of the iterated span
(`span_exact`), and if every step maps a fixed space `F` into itself by precomposition, every subspace the algorithm
builds lies in `F` (`span_stays`).

For the cause note's Theorem 8, `F` is the span of products of at most `d` one-hot indicators `[x_c = v]`, i.e. `L^d`
with `L = span{1, [x_c = v]}`. Precomposition is an algebra map, so it keeps `L^d` whenever it keeps `L`
(`map_pow_le`), and it keeps `L` exactly when each `[f(x)_c = v]` is one-hot affine; unary and XOR-form coordinates are
(`onehot_of_coords`).
-/

namespace DeletionEquivalence

open Classical

/-- Precomposition by `f : T → S`, as a GF(2)-algebra map. -/
def pre {S T : Type*} (f : T → S) : (S → ZMod 2) →ₐ[ZMod 2] (T → ZMod 2) where
  toFun g := g ∘ f
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

@[simp] lemma pre_apply {S T : Type*} (f : T → S) (g : S → ZMod 2) (t : T) : pre f g t = g (f t) := rfl

/-- The set a subspace represents. -/
def Rep {S : Type*} (W : Submodule (ZMod 2) (S → ZMod 2)) : Set S := {s | ∃ g ∈ W, g s = 1}

lemma zmod2_add_eq_one {a b : ZMod 2} (h : a + b = 1) : a = 1 ∨ b = 1 := by
  revert a b; decide

/-- Pulling a represented set back along a map is representing the pulled-back subspace. -/
lemma rep_map {S T : Type*} (f : T → S) (W : Submodule (ZMod 2) (S → ZMod 2)) :
    Rep (W.map (pre f).toLinearMap) = f ⁻¹' Rep W := by
  ext t
  simp only [Rep, Submodule.mem_map, Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, h⟩; exact ⟨g, hg, h⟩
  · rintro ⟨g, hg, h⟩; exact ⟨_, ⟨g, hg, rfl⟩, h⟩

/-- **Regression in the span representation.** -/
theorem rep_regress {S : Type*} (f : S → S) (W : Submodule (ZMod 2) (S → ZMod 2)) :
    Rep (W ⊔ W.map (pre f).toLinearMap) = regress f (Rep W) := by
  ext s
  simp only [regress, Set.mem_union, Set.mem_preimage]
  constructor
  · rintro ⟨g, hg, h1⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hg
    obtain ⟨g₂, hg₂, rfl⟩ := Submodule.mem_map.mp hz
    rcases zmod2_add_eq_one h1 with h | h
    · exact Or.inl ⟨y, hy, h⟩
    · exact Or.inr ⟨g₂, hg₂, h⟩
  · rintro (⟨g, hg, h⟩ | ⟨g, hg, h⟩)
    · exact ⟨g, Submodule.mem_sup_left hg, h⟩
    · exact ⟨pre f g, Submodule.mem_sup_right (Submodule.mem_map_of_mem hg), h⟩

/-- The subspace the span algorithm builds along a word. -/
def spanAlg {S L : Type*} (σ : L → S → S) (u : List L) (W : Submodule (ZMod 2) (S → ZMod 2)) :
    Submodule (ZMod 2) (S → ZMod 2) :=
  u.foldr (fun l W => W ⊔ W.map (pre (σ l)).toLinearMap) W

/-- **Exactness of the span algorithm**: for a duplicate-free word, the states from which some subsequence reaches the
represented target are exactly the states the final subspace represents. -/
theorem span_exact {S L : Type*} (σ : L → S → S) (u : List L) (hn : u.Nodup) (W : Submodule (ZMod 2) (S → ZMod 2)) :
    {s | Reach σ s u (Rep W)} = Rep (spanAlg σ u W) := by
  rw [reach_eq_regress σ _ u hn]
  induction u with
  | nil => rfl
  | cons l u ih =>
    simp only [List.foldr_cons, spanAlg] at ih ⊢
    rw [ih (List.nodup_cons.mp hn).2, rep_regress]

/-- **Every subspace stays in an invariant space.** -/
theorem span_stays {S L : Type*} (σ : L → S → S) (F : Submodule (ZMod 2) (S → ZMod 2))
    (hF : ∀ l, F.map (pre (σ l)).toLinearMap ≤ F) (u : List L) (W : Submodule (ZMod 2) (S → ZMod 2)) (hW : W ≤ F) :
    spanAlg σ u W ≤ F := by
  induction u with
  | nil => exact hW
  | cons l u ih => exact sup_le ih ((Submodule.map_mono ih).trans (hF l))

/-! ## Degree-bounded spaces -/

/-- `span{1} ∪ G`, the degree-≤1 space over generators `G`. -/
def Lsp {S : Type*} (G : Set (S → ZMod 2)) : Submodule (ZMod 2) (S → ZMod 2) :=
  Submodule.span (ZMod 2) (insert 1 G)

lemma map_Lsp_le {S T : Type*} (φ : (S → ZMod 2) →ₐ[ZMod 2] (T → ZMod 2)) (G : Set (S → ZMod 2))
    (G' : Set (T → ZMod 2)) (h : ∀ g ∈ G, φ g ∈ Lsp G') : (Lsp G).map φ.toLinearMap ≤ Lsp G' := by
  rw [Lsp, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨g, hg, rfl⟩
  rcases hg with rfl | hg
  · simp only [AlgHom.toLinearMap_apply, map_one]; exact Submodule.subset_span (Set.mem_insert _ _)
  · exact h g hg

/-- An algebra map that keeps the degree-≤1 space keeps the degree-≤d space. -/
lemma map_pow_le {S T : Type*} (φ : (S → ZMod 2) →ₐ[ZMod 2] (T → ZMod 2)) (G : Set (S → ZMod 2))
    (G' : Set (T → ZMod 2)) (h : ∀ g ∈ G, φ g ∈ Lsp G') (d : ℕ) :
    (Lsp G ^ d).map φ.toLinearMap ≤ Lsp G' ^ d := by
  rw [Submodule.map_pow]
  have h1 := map_Lsp_le φ G G' h
  induction d with
  | zero => simp
  | succ d ih => rw [pow_succ, pow_succ]; exact mul_le_mul' ih h1

end DeletionEquivalence
