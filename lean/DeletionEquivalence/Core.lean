import Mathlib

/-!
# Histories, kept sets, runs, deletion-equivalence and subsequence reachability

Paper, Section 2 ("Model"). A step is any deterministic map on states; labels carry steps. A history is a list of
labels. `run σ K h s` applies, in order, the steps of the labels of `h` that lie in the kept set `K`.
-/

namespace DeletionEquivalence

open Classical

variable {S L O : Type*}

/-- `run σ K h s`: apply the steps of the labels of `h` that are in `K`, in order, from `s`. -/
noncomputable def run (σ : L → S → S) (K : Set L) : List L → S → S
  | [], s => s
  | l :: h, s => run σ K h (if l ∈ K then σ l s else s)

@[simp] lemma run_nil (σ : L → S → S) (K : Set L) (s : S) : run σ K [] s = s := rfl

@[simp] lemma run_empty (σ : L → S → S) (h : List L) (s : S) : run σ ∅ h s = s := by
  induction h generalizing s with
  | nil => rfl
  | cons l h ih => simp only [run, Set.mem_empty_iff_false, ite_false, ih]

@[simp] lemma run_cons (σ : L → S → S) (K : Set L) (l : L) (h : List L) (s : S) :
    run σ K (l :: h) s = run σ K h (if l ∈ K then σ l s else s) := rfl

lemma run_append (σ : L → S → S) (K : Set L) (a b : List L) (s : S) :
    run σ K (a ++ b) s = run σ K b (run σ K a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons l a ih => simp [ih]

/-- A run only depends on which labels of the history are kept. -/
lemma run_congr (σ : L → S → S) {K K' : Set L} (h : List L) (hK : ∀ l ∈ h, (l ∈ K ↔ l ∈ K')) (s : S) :
    run σ K h s = run σ K' h s := by
  induction h generalizing s with
  | nil => rfl
  | cons l h ih =>
    simp only [run_cons]
    rw [show (l ∈ K) = (l ∈ K') from propext (hK l (by simp))]
    exact ih (fun l' hl' => hK l' (by simp [hl'])) _

/-- Deletion-equivalence of two histories under an observer (paper, Definition "Observers, deletion-equivalence"). -/
def DelEq (σ : L → S → S) (obs : S → O) (s₀ : S) (h₁ h₂ : List L) : Prop :=
  ∀ K : Set L, obs (run σ K h₁ s₀) = obs (run σ K h₂ s₀)

/-- Subsequence reachability: some kept set drives `u` from `s` into `P`. -/
def Reach (σ : L → S → S) (s : S) (u : List L) (P : Set S) : Prop :=
  ∃ K : Set L, run σ K u s ∈ P

/-- One regression step: `ψ_σ(P) = P ∪ σ⁻¹(P)` (skip or apply). -/
def regress (f : S → S) (P : Set S) : Set S := P ∪ f ⁻¹' P

/-- Reachability splits on the first label (skip it or apply it), for duplicate-free label lists. -/
theorem reach_cons (σ : L → S → S) (s : S) (l : L) (u : List L) (P : Set S) (hl : l ∉ u) :
    Reach σ s (l :: u) P ↔ Reach σ s u P ∨ Reach σ (σ l s) u P := by
  constructor
  · rintro ⟨K, hK⟩
    by_cases h : l ∈ K
    · exact Or.inr ⟨K, by simpa [h] using hK⟩
    · exact Or.inl ⟨K, by simpa [h] using hK⟩
  · rintro (⟨K, hK⟩ | ⟨K, hK⟩)
    · refine ⟨K \ {l}, ?_⟩
      simp only [run_cons, Set.mem_sdiff, Set.mem_singleton_iff, not_true_eq_false, and_false, ite_false]
      rwa [run_congr σ u (K := K \ {l}) (K' := K) (fun l' hl' => by
        simp only [Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun h => h.1, fun h => ⟨h, fun e => hl (e ▸ hl')⟩⟩)]
    · refine ⟨insert l K, ?_⟩
      simp only [run_cons, Set.mem_insert_iff, true_or, ite_true]
      rwa [run_congr σ u (K := insert l K) (K' := K) (fun l' hl' => by
        simp only [Set.mem_insert_iff]
        exact ⟨fun h => h.resolve_left (fun e => hl (e ▸ hl')), Or.inr⟩)]

@[simp] lemma reach_nil (σ : L → S → S) (s : S) (P : Set S) : Reach σ s [] P ↔ s ∈ P :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨∅, h⟩⟩

/-- **Regression exactness.** For a duplicate-free sequence `u`, the set of states from which some subsequence of
`u` reaches `P` is obtained by regressing `P` backwards along `u` (skip or apply at every label). This is the
correctness core of the paper's polynomial algorithm (Theorem "Polynomial algorithm") and of the affine and
actual-cause algorithms, which only change how the regressed sets are represented. -/
theorem reach_iff_mem_regress (σ : L → S → S) (P : Set S) :
    ∀ u : List L, u.Nodup → ∀ s, Reach σ s u P ↔ s ∈ u.foldr (fun l Q => regress (σ l) Q) P
  | [], _, s => by simp
  | l :: u, hn, s => by
    have hl : l ∉ u := (List.nodup_cons.mp hn).1
    have ih := reach_iff_mem_regress σ P u (List.nodup_cons.mp hn).2
    rw [reach_cons σ s l u P hl, ih, ih]
    simp only [List.foldr_cons, regress, Set.mem_union, Set.mem_preimage]

theorem reach_eq_regress (σ : L → S → S) (P : Set S) (u : List L) (hn : u.Nodup) :
    {s | Reach σ s u P} = u.foldr (fun l Q => regress (σ l) Q) P := by
  ext s; exact reach_iff_mem_regress σ P u hn s

/-- The bad-swap set `B(y, z)`: states where applying `y` then `z` differs from `z` then `y`. -/
def badSwap (f g : S → S) : Set S := {s | g (f s) ≠ f (g s)}

/-- **One-swap lemma** (paper, Lemma "One-swap lemma"), whole-state observation, any deterministic steps:
`u y z v ≡_del u z y v` iff no subsequence of `u` reaches the bad-swap set `B(y, z)`. -/
theorem one_swap (σ : L → S → S) (s₀ : S) (u v : List L) (y z : L)
    (hn : (u ++ y :: z :: v).Nodup) :
    DelEq σ id s₀ (u ++ y :: z :: v) (u ++ z :: y :: v) ↔ ¬ Reach σ s₀ u (badSwap (σ y) (σ z)) := by
  have hyz : y ≠ z := by
    intro e; subst e
    have := (List.nodup_append.mp hn).2.1
    simp at this
  have hyu : y ∉ u := by
    intro h; have := List.disjoint_of_nodup_append hn h; simp at this
  have hzu : z ∉ u := by
    intro h; have := List.disjoint_of_nodup_append hn h; simp at this
  constructor
  · rintro hdel ⟨K, hK⟩
    -- keep exactly K on u, keep y and z, delete all of v
    let K' : Set L := {l | l ∈ u ∧ l ∈ K} ∪ {y, z}
    have hu : run σ K' u s₀ = run σ K u s₀ :=
      run_congr σ u (fun l hl => by
        simp only [K', Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (⟨_, h⟩ | rfl | rfl)
          · exact h
          · exact absurd hl hyu
          · exact absurd hl hzu
        · exact fun h => Or.inl ⟨hl, h⟩) s₀
    have hv : ∀ t, run σ K' v t = t := by
      intro t
      have hvy : y ∉ v := by
        intro h
        have := (List.nodup_append.mp hn).2.1
        simp_all
      have hvz : z ∉ v := by
        intro h
        have := (List.nodup_append.mp hn).2.1
        simp_all
      have hvu : ∀ l ∈ v, l ∉ u := fun l hl hlu =>
        List.disjoint_of_nodup_append hn hlu (by simp [hl])
      rw [run_congr σ v (K' := ∅) (fun l hl => by
        simp only [K', Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_or, not_and]
        exact ⟨fun h => absurd h (hvu l hl), fun e => hvy (e ▸ hl), fun e => hvz (e ▸ hl)⟩)]
      exact run_empty σ v t
    have := hdel K'
    simp only [id, run_append, run_cons, hu, hv] at this
    have hy : y ∈ K' := by simp [K']
    have hz : z ∈ K' := by simp [K']
    simp only [hy, hz, ite_true] at this
    exact hK this
  · intro hnr K
    simp only [id, run_append, run_cons]
    have hs : run σ K u s₀ ∉ badSwap (σ y) (σ z) := fun h => hnr ⟨K, h⟩
    simp only [badSwap, Set.mem_ofPred_eq, not_not] at hs
    by_cases hy : y ∈ K <;> by_cases hz : z ∈ K <;> simp [hy, hz, hs]

end DeletionEquivalence
