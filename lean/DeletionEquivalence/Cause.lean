import DeletionEquivalence.Core

/-!
# Actual cause by deletion and the lockstep pair system

Notes, `CAUSE-NOTE.md` §1. For a history `u e v`, step `e` is an *actual cause* of the observation if some deletion
contingency makes the observation depend on keeping `e`. Both runs delete the same labels of `u` and `v`, so the
question is reachability of the "outputs differ" set in the product system, from the pair `(σ_e s, s)` for some state
`s` reached by a deletion of `u`. This is the reduction every algorithm and every hardness proof in the note uses.
-/

namespace DeletionEquivalence

open Classical

variable {S L O : Type*}

/-- `AC(H, e, obs)`: some kept set `K` makes the observation differ between keeping and deleting `e`. -/
def ActualCause (σ : L → S → S) (obs : S → O) (s₀ : S) (H : List L) (e : L) : Prop :=
  ∃ K : Set L, obs (run σ (insert e K) H s₀) ≠ obs (run σ (K \ {e}) H s₀)

/-- The lockstep product of the steps: the same step on both copies. -/
def pairStep (σ : L → S → S) : L → S × S → S × S := fun l p => (σ l p.1, σ l p.2)

lemma run_pair (σ : L → S → S) (K : Set L) (h : List L) (p : S × S) :
    run (pairStep σ) K h p = (run σ K h p.1, run σ K h p.2) := by
  induction h generalizing p with
  | nil => rfl
  | cons l h ih =>
    simp only [run_cons, ih]
    by_cases hl : l ∈ K <;> simp [hl, pairStep]

/-- The set where the two copies are observed differently. -/
def Diff (obs : S → O) : Set (S × S) := {p | obs p.1 ≠ obs p.2}

/-- **Lockstep reduction** (`CAUSE-NOTE.md` §1, "The lockstep product"): for a duplicate-free history `u e v`,
`e` is an actual cause iff some deletion of `u` reaches a state `s` from which the pair system reaches `Diff`
along `v`, starting at `(σ_e s, s)`. -/
theorem actualCause_iff_pair (σ : L → S → S) (obs : S → O) (s₀ : S) (u v : List L) (e : L)
    (hn : (u ++ e :: v).Nodup) :
    ActualCause σ obs s₀ (u ++ e :: v) e ↔
      ∃ K : Set L, Reach (pairStep σ) (σ e (run σ K u s₀), run σ K u s₀) v (Diff obs) := by
  have heu : e ∉ u := fun h => by
    have := List.disjoint_of_nodup_append hn h; simp at this
  have hev : e ∉ v := fun h => by
    have := (List.nodup_append.mp hn).2.1; simp_all
  -- on `u` and `v`, the kept sets `insert e K`, `K \ {e}` and `K` agree
  have cu : ∀ K : Set L, ∀ s, run σ (insert e K) u s = run σ K u s ∧ run σ (K \ {e}) u s = run σ K u s :=
    fun K s => ⟨run_congr σ u (fun l hl => by
        simp only [Set.mem_insert_iff]; exact ⟨fun h => h.resolve_left (fun h' => heu (h' ▸ hl)), Or.inr⟩) s,
      run_congr σ u (fun l hl => by
        simp only [Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun h => h.1, fun h => ⟨h, fun h' => heu (h' ▸ hl)⟩⟩) s⟩
  have cv : ∀ K : Set L, ∀ s, run σ (insert e K) v s = run σ K v s ∧ run σ (K \ {e}) v s = run σ K v s :=
    fun K s => ⟨run_congr σ v (fun l hl => by
        simp only [Set.mem_insert_iff]; exact ⟨fun h => h.resolve_left (fun h' => hev (h' ▸ hl)), Or.inr⟩) s,
      run_congr σ v (fun l hl => by
        simp only [Set.mem_sdiff, Set.mem_singleton_iff]
        exact ⟨fun h => h.1, fun h => ⟨h, fun h' => hev (h' ▸ hl)⟩⟩) s⟩
  have key : ∀ K : Set L,
      run σ (insert e K) (u ++ e :: v) s₀ = run σ K v (σ e (run σ K u s₀)) ∧
      run σ (K \ {e}) (u ++ e :: v) s₀ = run σ K v (run σ K u s₀) := by
    intro K
    simp only [run_append, run_cons, Set.mem_insert_iff, true_or, ite_true, Set.mem_sdiff,
      Set.mem_singleton_iff, not_true_eq_false, and_false, ite_false]
    rw [(cu K s₀).1, (cu K s₀).2, (cv K _).1, (cv K _).2]
    exact ⟨rfl, rfl⟩
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨K, K, ?_⟩
    rw [run_pair]; rw [(key K).1, (key K).2] at hK; exact hK
  · rintro ⟨K, K', hK'⟩
    rw [run_pair] at hK'
    -- splice: `K` on `u`, `K'` on `v`
    let M : Set L := {l | (l ∈ u ∧ l ∈ K) ∨ (l ∈ v ∧ l ∈ K')}
    have hMu : ∀ s, run σ M u s = run σ K u s := fun s => run_congr σ u (fun l hl => by
      simp only [M, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨_, h⟩ | ⟨hv, _⟩)
        · exact h
        · exact absurd hv (fun hv' => List.disjoint_of_nodup_append hn hl (by simp [hv']))
      · exact fun h => Or.inl ⟨hl, h⟩) s
    have hMv : ∀ s, run σ M v s = run σ K' v s := fun s => run_congr σ v (fun l hl => by
      simp only [M, Set.mem_ofPred_eq]
      constructor
      · rintro (⟨hu, _⟩ | ⟨_, h⟩)
        · exact absurd hl (fun hv' => List.disjoint_of_nodup_append hn hu (by simp [hv']))
        · exact h
      · exact fun h => Or.inr ⟨hl, h⟩) s
    refine ⟨M, ?_⟩
    rw [(key M).1, (key M).2, hMu, hMv, hMv]
    exact hK'

/-- Original Halpern–Pearl cause (`CAUSE-NOTE.md` §4, Theorem 7): some contingency keeps the actual outcome `o*`
(the outcome with nothing deleted) when `e` is kept, and changes it when `e` is also deleted. -/
def HPCause (σ : L → S → S) (obs : S → O) (s₀ : S) (H : List L) (e : L) : Prop :=
  ∃ K : Set L, obs (run σ (insert e K) H s₀) = obs (run σ Set.univ H s₀) ∧
    obs (run σ (K \ {e}) H s₀) ≠ obs (run σ Set.univ H s₀)

/-- An original-HP cause is an actual cause. -/
lemma HPCause.actualCause {σ : L → S → S} {obs : S → O} {s₀ : S} {H : List L} {e : L}
    (hp : HPCause σ obs s₀ H e) : ActualCause σ obs s₀ H e := by
  obtain ⟨K, h1, h2⟩ := hp
  exact ⟨K, fun h => h2 (h ▸ h1)⟩

end DeletionEquivalence
