import DeletionEquivalence.AndWitness

/-!
# Corollary 31 (paper, "Boolean three-cell steps"): correctness of the concrete chain

The chain: `t₀ := 1`; `V_i := 1`; `c_j := c_j ∨ ℓ` for each literal `ℓ` of clause `C_j`; `A_j : t_{j+1} := t_j ∧ c_j`;
`Y : w := w ∨ t_m`; `Z : w := 0`; `H₂` swaps `Y` and `Z`. All cells start at `0`, every step is Boolean and has
footprint `≤ 3`. This file proves, for every CNF whose variables are below `n`:

* `chain3_reach_iff`: some subsequence of the prefix reaches `t_m = 1` iff the CNF is satisfiable;
* `chain3_delEq_iff`: the two histories are deletion-equivalent (whole-state observation) iff it is unsatisfiable.

It also proves `one_swap_end`, the one-swap lemma with nothing after the pair, needing only that `y` and `z` do not occur
in `u` (no duplicate-freeness of `u`). That the problem is coNP-complete is not formalized.
-/

namespace DeletionEquivalence.Chain3

open Classical DeletionEquivalence DeletionEquivalence.AndWitness

/-- **One-swap lemma, swapped pair last**, any deterministic steps, `y, z ∉ u`. -/
theorem one_swap_end {S L : Type*} (σ : L → S → S) (s₀ : S) (u : List L) (y z : L) (hyu : y ∉ u) (hzu : z ∉ u) :
    DelEq σ id s₀ (u ++ [y, z]) (u ++ [z, y]) ↔ ¬ Reach σ s₀ u (badSwap (σ y) (σ z)) := by
  constructor
  · rintro hdel ⟨K, hK⟩
    have hu : run σ (K ∪ {y, z}) u s₀ = run σ K u s₀ :=
      run_congr σ u (fun l hl => by
        simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro (h | rfl | rfl)
          · exact h
          · exact absurd hl hyu
          · exact absurd hl hzu
        · exact Or.inl) s₀
    have := hdel (K ∪ {y, z})
    simp only [id, run_append, run_cons, run_nil, hu, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, true_or, or_true, if_true] at this
    exact hK this
  · intro hnr K
    simp only [id, run_append, run_cons, run_nil]
    by_cases hy : y ∈ K
    · by_cases hz : z ∈ K
      · simp only [hy, hz, if_true]
        by_contra hne
        exact hnr ⟨K, hne⟩
      · simp [hz]
    · simp [hy]

/-- Cells: variables `V i`, clause cells `c j`, token cells `t j`, and `w`. -/
inductive Cell
  | V (i : ℕ) | c (j : ℕ) | t (j : ℕ) | w

/-- Labels. -/
inductive Lbl
  | T0 | X (i : ℕ) | L (j idx : ℕ) | A (j : ℕ) | Y | Z

variable (φ : CNF)

/-- The `idx`-th literal of clause `j`. -/
def lit (j idx : ℕ) : ℕ × Bool := (φ.getD j []).getD idx (0, true)

/-- The steps (Boolean, footprint `≤ 3`). -/
noncomputable def step : Lbl → (Cell → Bool) → (Cell → Bool)
  | .T0, s => Function.update s (.t 0) true
  | .X i, s => Function.update s (.V i) true
  | .L j idx, s => Function.update s (.c j) (s (.c j) || decide (s (.V (lit φ j idx).1) = (lit φ j idx).2))
  | .A j, s => Function.update s (.t (j + 1)) (s (.t j) && s (.c j))
  | .Y, s => Function.update s .w (s .w || s (.t φ.length))
  | .Z, s => Function.update s .w false

/-- All cells start at `0`. -/
def init : Cell → Bool := fun _ => false

/-- The literal steps, clause by clause. -/
def lits : List Lbl := (List.range φ.length).flatMap (fun j => (List.range (φ.getD j []).length).map (.L j))

/-- The token steps `A_0, …, A_{m-1}`. -/
def ands (m : ℕ) : List Lbl := (List.range m).map .A

/-- The prefix `u`. -/
def pre (n : ℕ) : List Lbl := .T0 :: (List.range n).map .X ++ lits φ ++ ands φ.length

/-- The one cell a label writes. -/
def writes : Lbl → Cell
  | .T0 => .t 0
  | .X i => .V i
  | .L j _ => .c j
  | .A j => .t (j + 1)
  | .Y => .w
  | .Z => .w

lemma step_frame (l : Lbl) (c : Cell) (hc : c ≠ writes l) (s : Cell → Bool) : step φ l s c = s c := by
  cases l <;> simp only [writes] at hc <;> simp [step, Function.update_apply, hc]

lemma run_frame (K : Set Lbl) (L : List Lbl) (c : Cell) (hc : ∀ l ∈ L, c ≠ writes l) (s : Cell → Bool) :
    run (step φ) K L s c = s c := by
  induction L generalizing s with
  | nil => rfl
  | cons l L ih =>
    simp only [run_cons]
    rw [ih (fun l' hl' => hc l' (by simp [hl']))]
    split_ifs
    · exact step_frame φ l c (hc l (by simp)) s
    · rfl

variable (K : Set Lbl)

lemma xs_V (L : List ℕ) (s : Cell → Bool) (i : ℕ) :
    run (step φ) K (L.map .X) s (.V i) = (s (.V i) || decide (i ∈ L ∧ Lbl.X i ∈ K)) := by
  induction L generalizing s with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, run_cons, ih]
    by_cases hai : a = i
    · subst hai
      by_cases ha : Lbl.X a ∈ K <;> simp [ha, step]
    · by_cases ha : Lbl.X a ∈ K <;> simp [ha, step, Function.update_apply, Ne.symm hai, hai]

/-- The literal steps raise `c j` exactly when some kept literal of clause `j` is true. -/
lemma lits_c (L : List Lbl) (hL : ∀ l ∈ L, ∃ j idx, l = .L j idx) (s : Cell → Bool) (j : ℕ) :
    run (step φ) K L s (.c j) = (s (.c j) || decide (∃ idx, Lbl.L j idx ∈ L ∧ Lbl.L j idx ∈ K ∧
      s (.V (lit φ j idx).1) = (lit φ j idx).2)) := by
  induction L generalizing s with
  | nil => simp
  | cons l L ih =>
    obtain ⟨j', idx', rfl⟩ := hL l (by simp)
    simp only [run_cons]
    rw [ih (fun l' hl' => hL l' (by simp [hl']))]
    have hV : ∀ s' : Cell → Bool, ∀ i, (if Lbl.L j' idx' ∈ K then step φ (.L j' idx') s' else s') (.V i) = s' (.V i) := by
      intro s' i; split_ifs <;> simp [step, Function.update_apply]
    simp only [hV]
    by_cases hk : Lbl.L j' idx' ∈ K
    · by_cases hj : j' = j
      · subst hj
        simp only [hk, if_true, step, Function.update_self]
        rw [Bool.eq_iff_iff]
        simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons, Lbl.L.injEq, true_and]
        constructor
        · rintro ((h | h) | ⟨idx, h1, h2, h3⟩)
          · exact Or.inl h
          · exact Or.inr ⟨idx', Or.inl rfl, hk, h⟩
          · exact Or.inr ⟨idx, Or.inr h1, h2, h3⟩
        · rintro (h | ⟨idx, (rfl | h1), h2, h3⟩)
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr h3)
          · exact Or.inr ⟨idx, h1, h2, h3⟩
      · simp only [hk, if_true, step, Function.update_apply, Cell.c.injEq, Ne.symm hj, if_false]
        congr 1
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, List.mem_cons, Lbl.L.injEq]
        constructor
        · rintro ⟨idx, h1, h2, h3⟩; exact ⟨idx, Or.inr h1, h2, h3⟩
        · rintro ⟨idx, (⟨e, _⟩ | h1), h2, h3⟩
          · exact absurd e.symm hj
          · exact ⟨idx, h1, h2, h3⟩
    · simp only [hk, if_false]
      congr 1
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, List.mem_cons, Lbl.L.injEq]
      constructor
      · rintro ⟨idx, h1, h2, h3⟩; exact ⟨idx, Or.inr h1, h2, h3⟩
      · rintro ⟨idx, (⟨rfl, rfl⟩ | h1), h2, h3⟩
        · exact absurd h2 hk
        · exact ⟨idx, h1, h2, h3⟩

lemma mem_lits (j idx : ℕ) : Lbl.L j idx ∈ lits φ ↔ j < φ.length ∧ idx < (φ.getD j []).length := by
  simp only [lits, List.mem_flatMap, List.mem_range, List.mem_map, Lbl.L.injEq]
  constructor
  · rintro ⟨j', hj', idx', hidx', rfl, rfl⟩; exact ⟨hj', hidx'⟩
  · rintro ⟨hj, hidx⟩; exact ⟨j, hj, idx, hidx, rfl, rfl⟩

lemma lits_shape : ∀ l ∈ lits φ, ∃ j idx, l = .L j idx := by
  intro l hl
  simp only [lits, List.mem_flatMap, List.mem_map] at hl
  obtain ⟨j, _, idx, _, rfl⟩ := hl
  exact ⟨j, idx, rfl⟩

/-- The token chain: `t_m = t_0 ∧ ⋀_{j<m} (A_j kept ∧ c_j)`, from a state whose later tokens are `0`. -/
lemma ands_t (s : Cell → Bool) (hs : ∀ j, s (.t (j + 1)) = false) (m : ℕ) :
    run (step φ) K (ands m) s (.t m) =
      (s (.t 0) && decide (∀ j < m, Lbl.A j ∈ K ∧ s (.c j) = true)) := by
  induction m with
  | zero => simp [ands]
  | succ m ih =>
    have hsplit : ands (m + 1) = ands m ++ [.A m] := by simp [ands, List.range_succ]
    rw [hsplit, run_append]
    simp only [run_cons, run_nil]
    have hc : run (step φ) K (ands m) s (.c m) = s (.c m) :=
      run_frame φ K _ _ (fun l hl => by
        simp only [ands, List.mem_map] at hl; obtain ⟨j, _, rfl⟩ := hl; simp [writes]) s
    have hlater : run (step φ) K (ands m) s (.t (m + 1)) = s (.t (m + 1)) :=
      run_frame φ K _ _ (fun l hl => by
        simp only [ands, List.mem_map, List.mem_range] at hl; obtain ⟨j, hj, rfl⟩ := hl
        simp only [writes, ne_eq, Cell.t.injEq]; omega) s
    by_cases hk : Lbl.A m ∈ K
    · simp only [hk, if_true, step, Function.update_self, ih, hc]
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨h0, h1⟩, h2⟩
        refine ⟨h0, fun j hj => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact h1 j hj
        · exact ⟨hk, h2⟩
      · rintro ⟨h0, h1⟩
        exact ⟨⟨h0, fun j hj => h1 j (by omega)⟩, (h1 m (by omega)).2⟩
    · simp only [hk, if_false, hlater, hs]
      symm
      rw [Bool.and_eq_false_iff]
      right
      simp only [decide_eq_false_iff_not, not_forall]
      exact ⟨m, by omega, fun h => hk h.1⟩

/-! ### The stages from `init` -/

variable (n : ℕ)

/-- After `t₀ := 1` and the variable steps. -/
noncomputable def s1 : Cell → Bool := run (step φ) K ((List.range n).map .X) (step' K)
where step' (K : Set Lbl) : Cell → Bool := if Lbl.T0 ∈ K then step φ .T0 init else init

/-- After the literal steps. -/
noncomputable def s2 : Cell → Bool := run (step φ) K (lits φ) (s1 φ K n)

lemma s1_V (i : ℕ) : s1 φ K n (.V i) = decide (i < n ∧ Lbl.X i ∈ K) := by
  unfold s1 s1.step'
  rw [xs_V]
  split_ifs <;> simp [step, init, Function.update_apply]

lemma s1_c (j : ℕ) : s1 φ K n (.c j) = false := by
  unfold s1 s1.step'
  rw [run_frame φ K _ _ (fun l hl => by simp only [List.mem_map] at hl; obtain ⟨i, _, rfl⟩ := hl; simp [writes])]
  split_ifs <;> simp [step, init, Function.update_apply]

lemma s1_t (j : ℕ) : s1 φ K n (.t j) = decide (j = 0 ∧ Lbl.T0 ∈ K) := by
  unfold s1 s1.step'
  rw [run_frame φ K _ _ (fun l hl => by simp only [List.mem_map] at hl; obtain ⟨i, _, rfl⟩ := hl; simp [writes])]
  by_cases hT : Lbl.T0 ∈ K
  · simp only [hT, if_true, step, Function.update_apply, Cell.t.injEq, init]
    by_cases hj : j = 0 <;> simp [hj, hT]
  · simp [hT, init]

lemma s2_V (i : ℕ) : s2 φ K n (.V i) = s1 φ K n (.V i) :=
  run_frame φ K _ _ (fun l hl => by obtain ⟨j, idx, rfl⟩ := lits_shape φ l hl; simp [writes]) _

lemma s2_t (j : ℕ) : s2 φ K n (.t j) = s1 φ K n (.t j) :=
  run_frame φ K _ _ (fun l hl => by obtain ⟨j', idx, rfl⟩ := lits_shape φ l hl; simp [writes]) _

lemma s2_c (j : ℕ) : s2 φ K n (.c j) = decide (∃ idx, (j < φ.length ∧ idx < (φ.getD j []).length) ∧
    Lbl.L j idx ∈ K ∧ decide ((lit φ j idx).1 < n ∧ Lbl.X (lit φ j idx).1 ∈ K) = (lit φ j idx).2) := by
  unfold s2
  rw [lits_c φ K _ (lits_shape φ), s1_c]
  simp only [Bool.false_or, mem_lits, s1_V]

lemma final_t : run (step φ) K (pre φ n) init (.t φ.length) =
    (decide (Lbl.T0 ∈ K) && decide (∀ j < φ.length, Lbl.A j ∈ K ∧ s2 φ K n (.c j) = true)) := by
  have : run (step φ) K (pre φ n) init = run (step φ) K (ands φ.length) (s2 φ K n) := by
    simp only [pre, List.cons_append, run_cons, run_append, s2, s1, s1.step']
  rw [this, ands_t φ K _ (fun j => by rw [s2_t, s1_t]; simp)]
  rw [s2_t, s1_t]
  simp

/-- **Corollary 31, the reachability criterion**: some subsequence of the prefix reaches `t_m = 1` iff `φ` is
satisfiable. -/
theorem chain3_reach_iff (hn : ∀ cl ∈ φ, ∀ l ∈ cl, l.1 < n) :
    Reach (step φ) init (pre φ n) {s | s (.t φ.length) = true} ↔ Sat φ := by
  constructor
  · rintro ⟨K, hK⟩
    simp only [Set.mem_ofPred_eq, final_t, Bool.and_eq_true, decide_eq_true_eq] at hK
    obtain ⟨_, hall⟩ := hK
    refine ⟨fun i => decide (i < n ∧ Lbl.X i ∈ K), fun cl hcl => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcl
    have := (hall j hj).2
    rw [s2_c] at this
    simp only [decide_eq_true_eq] at this
    obtain ⟨idx, ⟨_, hidx⟩, _, hv⟩ := this
    have hget : φ.getD j [] = φ[j] := by simp [List.getD_eq_getElem?_getD, hj]
    rw [hget] at hidx
    refine ⟨φ[j][idx], List.getElem_mem hidx, ?_⟩
    have hl : lit φ j idx = φ[j][idx] := by
      unfold lit; rw [hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
    rw [← hl]; exact hv
  · rintro ⟨asg, hasg⟩
    obtain ⟨K, hK⟩ : ∃ K : Set Lbl, ∀ l, l ∈ K ↔ ∀ i, l = .X i → asg i = true := ⟨{l | ∀ i, l = .X i → asg i = true}, fun _ => Iff.rfl⟩
    have hT0 : Lbl.T0 ∈ K := (hK _).2 (fun i e => by cases e)
    have hA : ∀ j, Lbl.A j ∈ K := fun j => (hK _).2 (fun i e => by cases e)
    have hL : ∀ j idx, Lbl.L j idx ∈ K := fun j idx => (hK _).2 (fun i e => by cases e)
    refine ⟨K, ?_⟩
    show run (step φ) K (pre φ n) init (.t φ.length) = true
    rw [final_t]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hT0, fun j hj => ⟨hA j, ?_⟩⟩
    rw [s2_c]
    simp only [decide_eq_true_eq]
    have hmem : φ[j] ∈ φ := List.getElem_mem hj
    obtain ⟨l, hl, hlt⟩ := hasg _ hmem
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hl
    have hget : φ.getD j [] = φ[j] := by simp [List.getD_eq_getElem?_getD, hj]
    have hlit : lit φ j idx = φ[j][idx] := by
      unfold lit; rw [hget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
    refine ⟨idx, ⟨hj, by rw [hget]; exact hidx⟩, hL j idx, ?_⟩
    rw [hlit]
    have hlt' : φ[j][idx].1 < n := hn _ hmem _ hl
    cases h2 : φ[j][idx].2
    · rw [h2] at hlt
      simp only [decide_eq_false_iff_not, not_and]
      intro _ hX
      have := (hK _).1 hX _ rfl
      rw [hlt] at this; exact Bool.noConfusion this
    · rw [h2] at hlt
      have hX : Lbl.X φ[j][idx].1 ∈ K := (hK _).2 (fun i e => by cases e; exact hlt)
      simp [hlt', hX]

lemma badSwap_YZ : badSwap (step φ .Y) (step φ .Z) = {s | s (.t φ.length) = true} := by
  ext s
  simp only [badSwap, step, Set.mem_ofPred_eq, Function.update_idem, Function.update_self]
  have ht : Function.update s Cell.w false (.t φ.length) = s (.t φ.length) := Function.update_of_ne (by simp) _ _
  rw [ht]
  constructor
  · intro h
    by_contra hst
    apply h
    simp only [Bool.not_eq_true] at hst
    simp [hst]
  · intro hst e
    have := congrFun e .w
    simp [hst] at this

/-- **Corollary 31, correctness of the chain**: `u Y Z ≡_del u Z Y` iff `φ` is unsatisfiable. -/
theorem chain3_delEq_iff (hn : ∀ cl ∈ φ, ∀ l ∈ cl, l.1 < n) :
    DelEq (step φ) id init (pre φ n ++ [.Y, .Z]) (pre φ n ++ [.Z, .Y]) ↔ ¬ Sat φ := by
  rw [one_swap_end _ _ _ _ _ (by simp [pre, lits, ands]) (by simp [pre, lits, ands]), badSwap_YZ,
    chain3_reach_iff φ n hn]

end DeletionEquivalence.Chain3
