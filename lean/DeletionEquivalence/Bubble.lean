import DeletionEquivalence.Core

/-!
# The bubble lift (paper, Theorem "Bubble lift")

For any deterministic steps on any state set, whole-state observation and distinct labels, BUBBLE accepts `(H₁, H₂)`
iff `H₁ ≡_del H₂`. BUBBLE takes the last label `y` of `H₂`, writes `H₁ = u y b₁ ⋯ b_r`, asks for every `t` whether
some subsequence of `u b₁ ⋯ b_{t-1}` reaches `B(y, b_t)`, rejects if any does, and otherwise recurses on
`(u b₁ ⋯ b_r, H₂ without y)`. We give BUBBLE as an inductive predicate and prove it equals deletion-equivalence.
(The query-count bound of the paper is not formalized here.)
-/

namespace DeletionEquivalence

open Classical

variable {S L : Type*}

/-- One adjacent swap does not change a run when the state before the pair is not in `B(y, z)`. -/
lemma run_swap_of_not_bad (σ : L → S → S) (K : Set L) (u v : List L) (y z : L) (s : S)
    (h : run σ K u s ∉ badSwap (σ y) (σ z)) :
    run σ K (u ++ y :: z :: v) s = run σ K (u ++ z :: y :: v) s := by
  simp only [badSwap, Set.mem_ofPred_eq, not_not] at h
  simp only [run_append, run_cons]
  by_cases hy : y ∈ K <;> by_cases hz : z ∈ K <;> simp [hy, hz, h]

/-- The queries of BUBBLE for `y` against the labels `bs` that follow it, after the prefix `u`. -/
def Queries (σ : L → S → S) (s₀ : S) (u : List L) (y : L) (bs : List L) : Prop :=
  ∀ t (ht : t < bs.length), ¬ Reach σ s₀ (u ++ bs.take t) (badSwap (σ y) (σ bs[t]))

/-- If no query fires on `pre`, `y` can be moved past `pre` without changing any run. -/
lemma run_move (σ : L → S → S) (s₀ : S) (y : L) :
    ∀ (pre u post : List L), Queries σ s₀ u y pre →
      ∀ K : Set L, run σ K (u ++ y :: (pre ++ post)) s₀ = run σ K (u ++ pre ++ y :: post) s₀
  | [], u, post, _, K => by simp
  | b :: pre, u, post, hq, K => by
    have h0 : ¬ Reach σ s₀ u (badSwap (σ y) (σ b)) := by
      have := hq 0 (by simp); simpa using this
    have hq' : Queries σ s₀ (u ++ [b]) y pre := by
      intro t ht
      have := hq (t + 1) (by simp; omega)
      simpa [List.take_succ_cons, List.append_assoc] using this
    have h1 : run σ K (u ++ y :: b :: (pre ++ post)) s₀ = run σ K (u ++ b :: y :: (pre ++ post)) s₀ :=
      run_swap_of_not_bad σ K u _ y b s₀ (fun hm => h0 ⟨K, hm⟩)
    have h2 := run_move σ s₀ y pre (u ++ [b]) post hq' K
    simp only [List.cons_append, h1]
    simpa [List.append_assoc] using h2

/-- **Bubble step.** With `H₁ = u y bs` duplicate-free and `H₂ = H₂' y` with `y ∉ H₂'`:
`H₁ ≡_del H₂` iff no query fires and `u bs ≡_del H₂'`. -/
theorem bubble_step (σ : L → S → S) (s₀ : S) (u bs H₂' : List L) (y : L)
    (hn : (u ++ y :: bs).Nodup) (hy : y ∉ H₂') :
    DelEq σ id s₀ (u ++ y :: bs) (H₂' ++ [y]) ↔
      Queries σ s₀ u y bs ∧ DelEq σ id s₀ (u ++ bs) H₂' := by
  have hyu : y ∉ u := fun h => by
    have := List.disjoint_of_nodup_append hn h; simp at this
  have hyb : y ∉ bs := fun h => by
    have := (List.nodup_append.mp hn).2.1; simp_all
  -- deleting y from both sides
  have hdrop : ∀ K : Set L, run σ (K \ {y}) (u ++ y :: bs) s₀ = run σ K (u ++ bs) s₀ := by
    intro K
    simp only [run_append, run_cons, Set.mem_sdiff, Set.mem_singleton_iff, not_true_eq_false, and_false,
      ite_false]
    rw [run_congr σ u (K' := K) (fun l hl => by
      simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, fun e => hyu (e ▸ hl)⟩⟩),
      run_congr σ bs (K' := K) (fun l hl => by
      simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, fun e => hyb (e ▸ hl)⟩⟩)]
  have hdrop2 : ∀ K : Set L, run σ (K \ {y}) (H₂' ++ [y]) s₀ = run σ K H₂' s₀ := by
    intro K
    simp only [run_append, run_cons, run_nil, Set.mem_sdiff, Set.mem_singleton_iff, not_true_eq_false,
      and_false, ite_false]
    exact run_congr σ H₂' (fun l hl => by
      simp only [Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun h => h.1, fun h => ⟨h, fun e => hy (e ▸ hl)⟩⟩) s₀
  constructor
  · intro hdel
    have hrest : DelEq σ id s₀ (u ++ bs) H₂' := fun K => by
      have := hdel (K \ {y}); simpa [hdrop, hdrop2] using this
    refine ⟨?_, hrest⟩
    -- the first query that fires gives a separating kept set
    by_contra hq
    simp only [Queries, not_forall, not_not] at hq
    have hex : ∃ t, ∃ ht : t < bs.length, Reach σ s₀ (u ++ bs.take t) (badSwap (σ y) (σ bs[t])) := by
      obtain ⟨t, ht, h⟩ := hq; exact ⟨t, ht, h⟩
    let t := Nat.find hex
    obtain ⟨ht, K', hK'⟩ := Nat.find_spec hex
    have hmin : Queries σ s₀ u y (bs.take t) := by
      intro j hj
      have hjt : j < t := by simp at hj; omega
      have hjb : j < bs.length := by have := ht; omega
      have := Nat.find_min hex hjt
      simp only [not_exists] at this
      have h' := this hjb
      simpa [List.take_take, Nat.min_eq_left hjt.le, List.getElem_take] using h'
    set b := bs[t] with hb
    set pre := bs.take t
    set post := bs.drop (t + 1)
    have hbs : bs = pre ++ b :: post := by
      simp only [pre, post, b]; rw [← List.drop_eq_getElem_cons ht, List.take_append_drop]
    have hn3 : (u ++ y :: (pre ++ b :: post)).Nodup := hbs ▸ hn
    simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons, ne_eq,
      List.mem_cons] at hn3
    -- the label facts we need
    have hyb' : y ≠ b := by grind
    have hbu : b ∉ u := by grind
    have hbpre : b ∉ pre := by grind
    have hbpost : b ∉ post := by grind
    have hypre : y ∉ pre := by grind
    have hypost : y ∉ post := by grind
    have hpostu : ∀ l ∈ post, l ∉ u := by grind
    have hpostpre : ∀ l ∈ post, l ∉ pre := by grind
    -- kept set: K' on the prefix, b and y kept, post deleted
    let K : Set L := {l | l ∈ u ++ pre ∧ l ∈ K'} ∪ {y, b}
    have hpre : run σ K (u ++ pre) s₀ = run σ K' (u ++ pre) s₀ := by
      apply run_congr; intro l hl
      simp only [K, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      have hl' : l ∈ u ∨ l ∈ pre := List.mem_append.mp hl
      constructor
      · rintro (⟨_, h⟩ | rfl | rfl)
        · exact h
        · exfalso; rcases hl' with h | h
          · exact hyu h
          · exact hypre h
        · exfalso; rcases hl' with h | h
          · exact hbu h
          · exact hbpre h
      · exact fun h => Or.inl ⟨hl, h⟩
    have hpost : ∀ s', run σ K post s' = s' := by
      intro s'
      rw [run_congr σ post (K' := ∅) (fun l hl => by
        simp only [K, Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_or, not_and]
        refine ⟨fun hl' => ?_, fun e => ?_, fun e => ?_⟩
        · rcases List.mem_append.mp hl' with h | h
          · exact absurd h (hpostu l hl)
          · exact absurd h (hpostpre l hl)
        · exact hypost (e ▸ hl)
        · exact hbpost (e ▸ hl))]
      exact run_empty σ post s'
    have hyK : y ∈ K := by simp [K]
    have hbK : b ∈ K := by simp [K]
    -- run of H₁ through the move lemma
    have e1 : run σ K (u ++ y :: bs) s₀ = σ b (σ y (run σ K' (u ++ pre) s₀)) := by
      rw [hbs, run_move σ s₀ y pre u (b :: post) hmin K, run_append, hpre]
      simp only [run_cons, hyK, hbK, ite_true, hpost]
    -- run of H₂ through the equivalence of the rest
    have e2 : run σ K (H₂' ++ [y]) s₀ = σ y (σ b (run σ K' (u ++ pre) s₀)) := by
      have h3 : run σ K (u ++ bs) s₀ = run σ K H₂' s₀ := hrest K
      rw [run_append, ← h3, hbs, ← List.append_assoc, run_append, hpre]
      simp only [run_cons, run_nil, hyK, hbK, ite_true, hpost]
    have := hdel K
    simp only [id, e1, e2] at this
    exact hK' (by simpa [badSwap] using this)
  · rintro ⟨hq, hrest⟩ K
    have hm := run_move σ s₀ y bs u [] hq K
    simp only [List.append_nil] at hm
    show run σ K (u ++ y :: bs) s₀ = run σ K (H₂' ++ [y]) s₀
    rw [hm, run_append, run_append (a := H₂')]
    have h3 : run σ K (u ++ bs) s₀ = run σ K H₂' s₀ := hrest K
    rw [h3]

/-- BUBBLE, as a recursive predicate on `H₁` and the reverse of `H₂`: take the last label `y` of `H₂`, split
`H₁ = u y bs` at `y`, require that no query fires, and recurse on `(u bs, H₂ without y)`. -/
def BubbleRev (σ : L → S → S) (s₀ : S) : List L → List L → Prop
  | H₁, [] => H₁ = []
  | H₁, y :: r =>
      y ∈ H₁ ∧ Queries σ s₀ (H₁.takeWhile (· ≠ y)) y (H₁.dropWhile (· ≠ y)).tail ∧
        BubbleRev σ s₀ (H₁.takeWhile (· ≠ y) ++ (H₁.dropWhile (· ≠ y)).tail) r

/-- BUBBLE accepts `(H₁, H₂)`. -/
def Bubble (σ : L → S → S) (s₀ : S) (H₁ H₂ : List L) : Prop := BubbleRev σ s₀ H₁ H₂.reverse

lemma split_at_mem [DecidableEq L] (H : List L) (y : L) (hy : y ∈ H) :
    H = H.takeWhile (· ≠ y) ++ y :: (H.dropWhile (· ≠ y)).tail := by
  induction H with
  | nil => simp at hy
  | cons a H ih =>
    by_cases hay : a = y
    · subst hay; simp
    · have hy' : y ∈ H := by simpa [Ne.symm hay] using hy
      have e := ih hy'
      simp only [List.takeWhile_cons, List.dropWhile_cons, ne_eq, hay, not_false_eq_true, decide_true,
        ite_true, List.cons_append]
      exact congrArg (a :: ·) e

/-- **Bubble lift.** For duplicate-free `H₁` and any reordering `H₂` of it, BUBBLE accepts iff `H₁ ≡_del H₂`
(whole-state observation, any deterministic steps on any state set). -/
theorem bubble_iff (σ : L → S → S) (s₀ : S) :
    ∀ (H₂ H₁ : List L), H₁.Nodup → H₁.Perm H₂ → (Bubble σ s₀ H₁ H₂ ↔ DelEq σ id s₀ H₁ H₂) := by
  intro H₂
  induction H₂ using List.reverseRecOn with
  | nil =>
    intro H₁ _ hp
    have h1 : H₁ = [] := List.Perm.eq_nil hp
    subst h1
    exact ⟨fun _ _ => rfl, fun _ => rfl⟩
  | append_singleton H₂' y ih =>
    intro H₁ hn hp
    have hyH₁ : y ∈ H₁ := hp.symm.subset (by simp)
    have hb : Bubble σ s₀ H₁ (H₂' ++ [y]) ↔
        Queries σ s₀ (H₁.takeWhile (· ≠ y)) y (H₁.dropWhile (· ≠ y)).tail ∧
          Bubble σ s₀ (H₁.takeWhile (· ≠ y) ++ (H₁.dropWhile (· ≠ y)).tail) H₂' := by
      simp only [Bubble, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.singleton_append, BubbleRev, hyH₁, true_and]
    rw [hb]
    set u := H₁.takeWhile (· ≠ y)
    set bs := (H₁.dropWhile (· ≠ y)).tail
    have hsplit : H₁ = u ++ y :: bs := split_at_mem H₁ y hyH₁
    have hn2 : (H₂' ++ [y]).Nodup := hp.nodup_iff.mp hn
    have hy : y ∉ H₂' := by
      intro h; have := List.disjoint_of_nodup_append hn2 h; simp at this
    rw [hsplit] at hn hp ⊢
    have hp' : (u ++ bs).Perm H₂' := by
      have h1 : (u ++ y :: bs).Perm (u ++ bs ++ [y]) := by
        rw [List.append_assoc]
        exact List.Perm.append_left u (List.perm_middle.trans (List.perm_append_comm (l₁ := [y]) (l₂ := bs)))
      exact List.perm_append_right_iff [y] |>.mp (h1.symm.trans hp)
    have hn' : (u ++ bs).Nodup := by
      have h1 : (u ++ y :: bs).Perm (y :: (u ++ bs)) := List.perm_middle
      exact (List.nodup_cons.mp (h1.nodup_iff.mp hn)).2
    rw [bubble_step σ s₀ u bs H₂' y hn hy, ih (u ++ bs) hn' hp']

end DeletionEquivalence
