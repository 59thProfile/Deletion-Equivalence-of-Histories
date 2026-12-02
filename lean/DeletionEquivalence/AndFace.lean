import DeletionEquivalence.Core

/-!
# Theorem 35 (paper, "AND-face criterion"): correctness of the reduction

Let `ω` be a word of steps (labels `Lω`, maps `σω`) on a cell set `C'`, and suppose
`P_ω = {s : Reach(s, ω, [a = v])}` has an AND face at `(x, p, q, p', q')`: `x ∈ P_ω` and the three corners
`x^p, x^q, x^{pq}` are not. The paper's Theorem 29 construction with each gate replaced by a fresh copy `ω_j` of `ω`
on a fresh copy of `C'` (labels `G j l`, deletable independently) gives, for every nonempty CNF whose variables are
below `n`:

* `andFace_delEq_iff`: `u Y Z ≡_del u Z Y` (whole-state observation) iff the CNF is unsatisfiable;
* `andFace_reach_iff`: some subsequence of `u` reaches `a_{m-1} = v` iff the CNF is satisfiable.

The helper steps are the one-cell sets and two-cell conditional sets of the paper's class `H`, as in Theorem 29.
This is the correctness of the reduction; its polynomial size is by inspection, and complexity classes are not
formalized. The word `ω` must have distinct labels (`ω.Nodup`), so that each copy's labels are deleted
independently, as `P_ω`'s subsequence semantics assumes.
-/

namespace DeletionEquivalence.AndFace

open Classical DeletionEquivalence

/-- A literal is a variable and a sign; a CNF is a list of clauses. -/
abbrev CNF := List (List (ℕ × Bool))

/-- Satisfiability. -/
def Sat (φ : CNF) : Prop := ∃ asg : ℕ → Bool, ∀ cl ∈ φ, ∃ l ∈ cl, asg l.1 = l.2

variable {D : Type*} {C' Lω : Type*}

/-- An AND face of `P_ω = {s : Reach(s, ω, [a = v])}` (paper, Definition "AND face"). -/
structure Face (σω : Lω → (C' → D) → (C' → D)) (ω : List Lω) where
  x : C' → D
  p : C'
  q : C'
  p' : D
  q' : D
  a : C'
  v : D
  hpq : p ≠ q
  hp' : p' ≠ x p
  hq' : q' ≠ x q
  inP : Reach σω x ω {s | s a = v}
  notP : ¬ Reach σω (Function.update x p p') ω {s | s a = v} ∧ ¬ Reach σω (Function.update x q q') ω {s | s a = v} ∧
    ¬ Reach σω (Function.update (Function.update x p p') q q') ω {s | s a = v}

/-- Cells: variables `V i`, the clause copies `S j t` of `C'`, and `w`. -/
inductive Cell (C' : Type*)
  | V (i : ℕ) | S (j : ℕ) (t : C') | w

/-- Labels: `X i` sets variable `i`; `lit j idx` is the literal step of the `idx`-th literal of clause `j`; `T j`
the token step; `G j l` the copy of `ω`'s label `l` for clause `j`; `Y`, `Z` the swapped pair. -/
inductive Lbl (Lω : Type*)
  | X (i : ℕ) | lit (j idx : ℕ) | T (j : ℕ) | G (j : ℕ) (l : Lω) | Y | Z

section defs

variable {σω : Lω → (C' → D) → (C' → D)} {ω : List Lω} (W : Face σω ω) (z₀ z₁ : D) (φ : CNF)

/-- The `idx`-th literal of clause `j`. -/
def lit (j idx : ℕ) : ℕ × Bool := (φ.getD j []).getD idx (0, true)

/-- A gate's input corner: `p` on or off, `q` on or off. -/
noncomputable def corner (bp bq : Bool) : C' → D := fun t =>
  if t = W.p then (if bp then W.x W.p else W.p') else if t = W.q then (if bq then W.x W.q else W.q') else W.x t

/-- The steps. -/
noncomputable def step : (Lbl Lω) → (Cell C' → D) → (Cell C' → D)
  | .X i, s => Function.update s (.V i) z₁
  | .lit j idx, s =>
      if decide (s (.V (lit φ j idx).1) = z₁) = (lit φ j idx).2 then Function.update s (.S j W.p) (W.x W.p) else s
  | .T 0, s => Function.update s (.S 0 W.q) (W.x W.q)
  | .T (j + 1), s => if s (.S j W.a) = W.v then Function.update s (.S (j + 1) W.q) (W.x W.q) else s
  | .G j l, s => fun c => match c with
      | .S j' t => if j' = j then σω l (fun t' => s (.S j t')) t else s (.S j' t)
      | c => s c
  | .Y, s => if s (.S (φ.length - 1) W.a) = W.v then Function.update s .w z₁ else s
  | .Z, s => Function.update s .w z₀

/-- The start state: variables `0`, each clause copy at the corner with both inputs off, `w = 0`. -/
noncomputable def init : Cell C' → D
  | .V _ => z₀
  | .S _ t => corner W false false t
  | .w => z₀

/-- Item 1: the variable steps. -/
def xs (n : ℕ) : List (Lbl Lω) := (List.range n).map .X

/-- Item 2: the literal steps. -/
def lits : List (Lbl Lω) := (List.range φ.length).flatMap (fun j => (List.range (φ.getD j []).length).map (.lit j))

variable (ω) in
/-- Item 3: token and copy of `ω` for each clause. -/
def chain (m : ℕ) : List (Lbl Lω) := (List.range m).flatMap (fun j => .T j :: ω.map (.G j))

variable (ω) in
/-- The prefix `u` (items 1 to 3). -/
def pre (n : ℕ) : List (Lbl Lω) := xs n ++ lits φ ++ chain ω φ.length

end defs

section proofs

variable {σω : Lω → (C' → D) → (C' → D)} {ω : List Lω} (W : Face σω ω) (z₀ z₁ : D) (φ : CNF)

lemma corner_tt : corner W true true = W.x := by
  funext t; unfold corner
  by_cases h1 : t = W.p
  · subst h1; simp [Function.update_apply, W.hpq, Ne.symm W.hpq]
  · by_cases h2 : t = W.q
    · subst h2; simp [h1, Function.update_apply, W.hpq, Ne.symm W.hpq]
    · simp [h1, h2, Function.update_apply]

lemma corner_ft : corner W false true = Function.update W.x W.p W.p' := by
  funext t; unfold corner
  by_cases h1 : t = W.p
  · subst h1; simp [Function.update_apply, W.hpq, Ne.symm W.hpq]
  · by_cases h2 : t = W.q
    · subst h2; simp [h1, Function.update_apply, W.hpq, Ne.symm W.hpq]
    · simp [h1, h2, Function.update_apply]

lemma corner_tf : corner W true false = Function.update W.x W.q W.q' := by
  funext t; unfold corner
  by_cases h1 : t = W.p
  · subst h1; simp [Function.update_apply, W.hpq, Ne.symm W.hpq]
  · by_cases h2 : t = W.q
    · subst h2; simp [h1, Function.update_apply, W.hpq, Ne.symm W.hpq]
    · simp [h1, h2, Function.update_apply]

lemma corner_ff : corner W false false = Function.update (Function.update W.x W.p W.p') W.q W.q' := by
  funext t; unfold corner
  by_cases h1 : t = W.p
  · subst h1; simp [Function.update_apply, W.hpq, Ne.symm W.hpq]
  · by_cases h2 : t = W.q
    · subst h2; simp [h1, Function.update_apply, W.hpq, Ne.symm W.hpq]
    · simp [h1, h2, Function.update_apply]

/-- Setting input `q` of a corner turns it on. -/
lemma corner_set_q (bp bq : Bool) :
    Function.update (corner W bp bq) W.q (W.x W.q) = corner W bp true := by
  funext t; unfold corner
  by_cases h2 : t = W.q
  · subst h2; simp [W.hpq.symm]
  · simp [Function.update_apply, h2]

/-- The cells a label writes. -/
def Writes : (Lbl Lω) → Cell C' → Prop
  | .X i, c => c = .V i
  | .lit j _, c => c = .S j W.p
  | .T j, c => c = .S j W.q
  | .G j _, c => ∃ t, c = .S j t
  | .Y, c => c = .w
  | .Z, c => c = .w

lemma step_frame (l : (Lbl Lω)) (c : Cell C') (hc : ¬ Writes W l c) (s : Cell C' → D) :
    step W z₀ z₁ φ l s c = s c := by
  cases l with
  | X i => simp only [Writes] at hc; simp [step, Function.update_apply, hc]
  | lit j idx => simp only [Writes] at hc; simp only [step]; split_ifs <;> simp [Function.update_apply, hc]
  | T j =>
    simp only [Writes] at hc
    cases j with
    | zero => simp [step, Function.update_apply, hc]
    | succ j => simp only [step]; split_ifs <;> simp [Function.update_apply, hc]
  | G j l =>
    simp only [Writes, not_exists] at hc
    cases c with
    | S j' t => simp only [step]; rw [if_neg (fun e => hc t (by rw [e]))]
    | V i => rfl
    | w => rfl
  | Y => simp only [Writes] at hc; simp only [step]; split_ifs <;> simp [Function.update_apply, hc]
  | Z => simp only [Writes] at hc; simp [step, Function.update_apply, hc]

lemma run_frame (K : Set (Lbl Lω)) (L : List (Lbl Lω)) (c : Cell C') (hc : ∀ l ∈ L, ¬ Writes W l c) (s : Cell C' → D) :
    run (step W z₀ z₁ φ) K L s c = s c := by
  induction L generalizing s with
  | nil => rfl
  | cons l L ih =>
    simp only [run_cons]
    rw [ih (fun l' hl' => hc l' (by simp [hl']))]
    split_ifs
    · exact step_frame W z₀ z₁ φ l c (hc l (by simp)) s
    · rfl

/-! ### Item 1: the variable steps -/

lemma xs_V (K : Set (Lbl Lω)) (n i : ℕ) (s : Cell C' → D) :
    run (step W z₀ z₁ φ) K (xs n) s (.V i) = if i < n ∧ Lbl.X i ∈ K then z₁ else s (.V i) := by
  induction n generalizing s with
  | zero => simp [xs]
  | succ n ih =>
    rw [xs, List.range_succ, List.map_append, run_append]
    simp only [List.map_cons, List.map_nil, run_cons, run_nil]
    rw [← xs]
    by_cases hX : Lbl.X n ∈ K
    · rw [if_pos hX]
      by_cases hin : i = n
      · subst hin; simp [step, hX]
      · rw [step_frame W z₀ z₁ φ _ _ (by simp [Writes, hin]), ih]
        have : i < n ↔ i < n + 1 := by omega
        simp only [this]
    · rw [if_neg hX, ih]
      by_cases hin : i = n
      · subst hin; simp [hX]
      · have : i < n ↔ i < n + 1 := by omega
        simp only [this]

lemma xs_other (K : Set (Lbl Lω)) (n : ℕ) (c : Cell C') (hc : ∀ i, c ≠ .V i) (s : Cell C' → D) :
    run (step W z₀ z₁ φ) K (xs n) s c = s c :=
  run_frame W z₀ z₁ φ K _ c (fun l hl => by
    simp only [xs, List.mem_map] at hl; obtain ⟨i, -, rfl⟩ := hl; exact hc i) s

/-! ### Item 2: the literal steps -/

/-- Literal `idx` of clause `j` is true in state `s`. -/
def litTrue (s : Cell C' → D) (j idx : ℕ) : Prop := decide (s (.V (lit φ j idx).1) = z₁) = (lit φ j idx).2

lemma lits_run (K : Set (Lbl Lω)) (L : List (Lbl Lω)) (hL : ∀ l ∈ L, ∃ j idx, l = .lit j idx) (s : Cell C' → D) (j : ℕ)
    (t : C') :
    run (step W z₀ z₁ φ) K L s (.S j t) =
      if t = W.p ∧ ∃ idx, Lbl.lit j idx ∈ L ∧ Lbl.lit j idx ∈ K ∧ litTrue z₁ φ s j idx then W.x W.p
      else s (.S j t) := by
  induction L generalizing s with
  | nil => simp
  | cons l L ih =>
    obtain ⟨j₀, idx₀, rfl⟩ := hL l (by simp)
    simp only [run_cons]
    rw [ih (fun l hl => hL l (by simp [hl]))]
    set s' := if Lbl.lit j₀ idx₀ ∈ K then step W z₀ z₁ φ (.lit j₀ idx₀) s else s with hs'
    have hV : ∀ i, s' (.V i) = s (.V i) := by
      intro i; rw [hs']; split_ifs
      · exact step_frame W z₀ z₁ φ _ _ (by simp [Writes]) s
      · rfl
    have hT : ∀ j idx, litTrue z₁ φ s' j idx ↔ litTrue z₁ φ s j idx := by
      intro j idx; simp only [litTrue, hV]
    simp only [hT]
    have hS : s' (.S j t) = if t = W.p ∧ j = j₀ ∧ Lbl.lit j₀ idx₀ ∈ K ∧ litTrue z₁ φ s j₀ idx₀ then W.x W.p
        else s (.S j t) := by
      rw [hs']
      by_cases hK : Lbl.lit j₀ idx₀ ∈ K
      · simp only [hK, if_true]
        by_cases hl : litTrue z₁ φ s j₀ idx₀
        · have hstep : step W z₀ z₁ φ (.lit j₀ idx₀) s = Function.update s (.S j₀ W.p) (W.x W.p) := by
            simp only [step]; exact if_pos hl
          rw [hstep, Function.update_apply]
          by_cases htp : t = W.p <;> by_cases hj : j = j₀ <;> simp [htp, hj, hK, hl]
        · have hstep : step W z₀ z₁ φ (.lit j₀ idx₀) s = s := by
            simp only [step]; exact if_neg hl
          rw [hstep]; simp [hl]
      · simp [hK]
    rw [hS]
    by_cases htp : t = W.p
    · simp only [htp, true_and, List.mem_cons, Lbl.lit.injEq]
      by_cases hA : ∃ idx, Lbl.lit j idx ∈ L ∧ Lbl.lit j idx ∈ K ∧ litTrue z₁ φ s j idx
      · rw [if_pos hA, if_pos]
        obtain ⟨idx, h1, h2, h3⟩ := hA; exact ⟨idx, Or.inr h1, h2, h3⟩
      · rw [if_neg hA]
        by_cases hB : j = j₀ ∧ Lbl.lit j₀ idx₀ ∈ K ∧ litTrue z₁ φ s j₀ idx₀
        · rw [if_pos hB, if_pos]
          obtain ⟨rfl, h2, h3⟩ := hB; exact ⟨idx₀, Or.inl ⟨rfl, rfl⟩, h2, h3⟩
        · rw [if_neg hB, if_neg]
          rintro ⟨idx, (⟨rfl, rfl⟩ | h1), h2, h3⟩
          · exact hB ⟨rfl, h2, h3⟩
          · exact hA ⟨idx, h1, h2, h3⟩
    · simp [htp]

lemma lits_shape : ∀ l ∈ (lits φ : List (Lbl Lω)), ∃ j idx, l = Lbl.lit j idx := by
  intro l hl
  simp only [lits, List.mem_flatMap, List.mem_map] at hl
  obtain ⟨j, -, idx, -, rfl⟩ := hl; exact ⟨j, idx, rfl⟩

lemma mem_lits (j idx : ℕ) : (Lbl.lit j idx : Lbl Lω) ∈ (lits φ : List (Lbl Lω)) ↔ j < φ.length ∧ idx < (φ.getD j []).length := by
  simp only [lits, List.mem_flatMap, List.mem_range, List.mem_map, Lbl.lit.injEq]
  constructor
  · rintro ⟨j', hj', idx', hidx', rfl, rfl⟩; exact ⟨hj', hidx'⟩
  · rintro ⟨hj, hidx⟩; exact ⟨j, hj, idx, hidx, rfl, rfl⟩

/-! ### The state after items 1 and 2 -/

/-- The state before the chain. -/
noncomputable def s₂ (n : ℕ) (K : Set (Lbl Lω)) : Cell C' → D :=
  run (step W z₀ z₁ φ) K (xs n ++ lits φ) (init W z₀)

/-- The assignment a kept set defines. -/
noncomputable def asgOf (n : ℕ) (K : Set (Lbl Lω)) (i : ℕ) : Bool := decide (i < n ∧ Lbl.X i ∈ K)

/-- Input `p` of clause `j` is on: some kept literal step of clause `j` has a true literal. -/
def pOn (n : ℕ) (K : Set (Lbl Lω)) (j : ℕ) : Prop :=
  ∃ idx, idx < (φ.getD j []).length ∧ Lbl.lit j idx ∈ K ∧ asgOf n K (lit φ j idx).1 = (lit φ j idx).2

lemma s₂_S (hz : z₀ ≠ z₁) (n : ℕ) (K : Set (Lbl Lω)) (j : ℕ) (hj : j < φ.length) (t : C') :
    s₂ W z₀ z₁ φ n K (.S j t) = corner W (decide (pOn φ n K j)) false t := by
  unfold s₂; rw [run_append, lits_run W z₀ z₁ φ K _ (lits_shape φ),
    xs_other W z₀ z₁ φ K n _ (fun i => by simp)]
  have hT : ∀ idx, litTrue z₁ φ (run (step W z₀ z₁ φ) K (xs n) (init W z₀)) j idx ↔
      asgOf n K (lit φ j idx).1 = (lit φ j idx).2 := by
    intro idx
    simp only [litTrue, xs_V, asgOf, init]
    by_cases h : (lit φ j idx).1 < n ∧ Lbl.X (lit φ j idx).1 ∈ K
    · simp [h]
    · simp [h, hz]
  simp only [hT, mem_lits, hj, true_and]
  unfold corner init corner
  by_cases htp : t = W.p
  · subst htp
    by_cases hp : pOn φ n K j
    · rw [if_pos ⟨rfl, by obtain ⟨idx, h1, h2, h3⟩ := hp; exact ⟨idx, h1, h2, h3⟩⟩]; simp [hp]
    · rw [if_neg (fun ⟨_, idx, h1, h2, h3⟩ => hp ⟨idx, h1, h2, h3⟩)]; simp [hp]
  · simp [htp]

/-! ### Item 3: the chain -/

lemma run_chain_succ (K : Set (Lbl Lω)) (j : ℕ) (s : Cell C' → D) :
    run (step W z₀ z₁ φ) K (chain ω (j + 1)) s =
      run (step W z₀ z₁ φ) K (.T j :: ω.map (.G j)) (run (step W z₀ z₁ φ) K (chain ω j) s) := by
  rw [chain, List.range_succ, List.flatMap_append, run_append]; simp [chain]

lemma chain_frame (K : Set (Lbl Lω)) (j j' : ℕ) (hj : j ≤ j') (t : C') (s : Cell C' → D) :
    run (step W z₀ z₁ φ) K (chain ω j) s (.S j' t) = s (.S j' t) :=
  run_frame W z₀ z₁ φ K _ _ (fun l hl => by
    simp only [chain, List.mem_flatMap, List.mem_range, List.mem_cons, List.mem_map] at hl
    obtain ⟨j'', hj'', rfl | ⟨l', _, rfl⟩⟩ := hl <;> simp [Writes] <;> omega) s

/-- The state before chain step `j`. -/
noncomputable def P (n : ℕ) (K : Set (Lbl Lω)) (j : ℕ) : Cell C' → D :=
  run (step W z₀ z₁ φ) K (chain ω j) (s₂ W z₀ z₁ φ n K)

/-- The value of `a_j` once the copy `ω_j` has run. -/
noncomputable def A (n : ℕ) (K : Set (Lbl Lω)) (j : ℕ) : D := P W z₀ z₁ φ n K (j + 1) (.S j W.a)

lemma P_S (hz : z₀ ≠ z₁) (n : ℕ) (K : Set (Lbl Lω)) (j : ℕ) (hj : j < φ.length) (t : C') :
    P W z₀ z₁ φ n K j (.S j t) = corner W (decide (pOn φ n K j)) false t := by
  rw [P, chain_frame W z₀ z₁ φ K j j le_rfl, s₂_S W z₀ z₁ φ hz n K j hj]

lemma P_succ (n : ℕ) (K : Set (Lbl Lω)) (j : ℕ) :
    P W z₀ z₁ φ n K (j + 1) = run (step W z₀ z₁ φ) K (.T j :: ω.map (.G j)) (P W z₀ z₁ φ n K j) :=
  run_chain_succ W z₀ z₁ φ K j _

/-- The kept labels of copy `j`, as labels of `ω`. -/
def keptIn (K : Set (Lbl Lω)) (j : ℕ) : Set Lω := {l | Lbl.G j l ∈ K}

/-- Running copy `ω_j` acts on the slice `S j ·` as `ω` with the kept set `keptIn K j`. -/
lemma block_slice (K : Set (Lbl Lω)) (j : ℕ) (L : List Lω) (s : Cell C' → D) (t : C') :
    run (step W z₀ z₁ φ) K (L.map (.G j)) s (.S j t) = run σω (keptIn K j) L (fun t' => s (.S j t')) t := by
  induction L generalizing s with
  | nil => rfl
  | cons l L ih =>
    simp only [List.map_cons, run_cons]
    rw [ih]
    refine congrFun (congrArg (run σω (keptIn K j) L) ?_) t
    funext t'
    by_cases hl : Lbl.G j l ∈ K
    · have hl' : l ∈ keptIn K j := hl
      rw [if_pos hl, if_pos hl']
      simp [step]
    · have hl' : l ∉ keptIn K j := hl
      rw [if_neg hl, if_neg hl']

/-- Copy `j` succeeds from `x`. -/
def good (K : Set (Lbl Lω)) (j : ℕ) : Prop := run σω (keptIn K j) ω W.x W.a = W.v

/-- The copy of clause `j`: if the token step leaves the slice at corner `(pOn, qOn)`, then `a_j = v` iff both
inputs are on and the kept labels of the copy reach `a = v` from `x`. -/
lemma A_gate (n : ℕ) (K : Set (Lbl Lω)) (j : ℕ) (qOn : Prop) [Decidable qOn]
    (hT : ∀ t, (if Lbl.T j ∈ K then step W z₀ z₁ φ (.T j) (P W z₀ z₁ φ n K j) else P W z₀ z₁ φ n K j)
      (.S j t) = corner W (decide (pOn φ n K j)) (decide qOn) t) :
    A W z₀ z₁ φ n K j = W.v ↔ pOn φ n K j ∧ qOn ∧ good W K j := by
  unfold A
  rw [P_succ]
  simp only [run_cons]
  rw [block_slice]
  have hfun : (fun t' => (if Lbl.T j ∈ K then step W z₀ z₁ φ (.T j) (P W z₀ z₁ φ n K j)
      else P W z₀ z₁ φ n K j) (.S j t')) = corner W (decide (pOn φ n K j)) (decide qOn) := funext hT
  rw [hfun]
  have hno : ∀ y, ¬ Reach σω y ω {s | s W.a = W.v} → ¬ run σω (keptIn K j) ω y W.a = W.v :=
    fun y hy h => hy ⟨_, h⟩
  by_cases hp : pOn φ n K j <;> by_cases hq : qOn
  · simp only [hp, hq, decide_true, corner_tt, good, true_and]
  · simp only [hq, decide_false, hp, decide_true, corner_tf, false_and, and_false, iff_false]
    exact hno _ W.notP.2.1
  · simp only [hp, decide_false, hq, decide_true, corner_ft, false_and, iff_false]
    exact hno _ W.notP.1
  · simp only [hp, hq, decide_false, corner_ff, false_and, iff_false]
    exact hno _ W.notP.2.2

lemma afterT_zero (hz : z₀ ≠ z₁) (n : ℕ) (K : Set (Lbl Lω)) (hj : 0 < φ.length) (t : C') :
    (if Lbl.T 0 ∈ K then step W z₀ z₁ φ (.T 0) (P W z₀ z₁ φ n K 0) else P W z₀ z₁ φ n K 0) (.S 0 t) =
      corner W (decide (pOn φ n K 0)) (decide (Lbl.T 0 ∈ K)) t := by
  by_cases hTK : Lbl.T 0 ∈ K
  · rw [if_pos hTK, show decide (Lbl.T 0 ∈ K) = true by simp [hTK], ← corner_set_q W _ false]
    simp only [step]
    by_cases ht : t = W.q
    · subst ht; simp
    · simp [Function.update_apply, ht, P_S W z₀ z₁ φ hz n K 0 hj]
  · rw [if_neg hTK, show decide (Lbl.T 0 ∈ K) = false by simp [hTK], P_S W z₀ z₁ φ hz n K 0 hj]

lemma afterT_succ (hz : z₀ ≠ z₁) (n : ℕ) (K : Set (Lbl Lω)) (j : ℕ) (hj : j + 1 < φ.length) (t : C') :
    (if Lbl.T (j + 1) ∈ K then step W z₀ z₁ φ (.T (j + 1)) (P W z₀ z₁ φ n K (j + 1))
      else P W z₀ z₁ φ n K (j + 1)) (.S (j + 1) t) =
      corner W (decide (pOn φ n K (j + 1))) (decide (Lbl.T (j + 1) ∈ K ∧ A W z₀ z₁ φ n K j = W.v)) t := by
  have hprev : P W z₀ z₁ φ n K (j + 1) (.S j W.a) = A W z₀ z₁ φ n K j := rfl
  by_cases hTK : Lbl.T (j + 1) ∈ K
  · rw [if_pos hTK]
    simp only [step]
    rw [hprev]
    by_cases hA : A W z₀ z₁ φ n K j = W.v
    · rw [if_pos hA, show decide (Lbl.T (j + 1) ∈ K ∧ A W z₀ z₁ φ n K j = W.v) = true by simp [hTK, hA],
        ← corner_set_q W _ false]
      by_cases ht : t = W.q
      · subst ht; simp
      · simp [Function.update_apply, ht, P_S W z₀ z₁ φ hz n K (j + 1) hj]
    · rw [if_neg hA, show decide (Lbl.T (j + 1) ∈ K ∧ A W z₀ z₁ φ n K j = W.v) = false by simp [hA],
        P_S W z₀ z₁ φ hz n K (j + 1) hj]
  · rw [if_neg hTK, show decide (Lbl.T (j + 1) ∈ K ∧ A W z₀ z₁ φ n K j = W.v) = false by simp [hTK],
      P_S W z₀ z₁ φ hz n K (j + 1) hj]

/-- `a_j = v` iff every token up to `j` is kept, every clause up to `j` has its input `p` on, and every copy up to
`j` succeeds from `x`. -/
lemma A_iff_all (hz : z₀ ≠ z₁) (n : ℕ) (K : Set (Lbl Lω)) (j : ℕ) (hj : j < φ.length) :
    A W z₀ z₁ φ n K j = W.v ↔ ∀ j' ≤ j, Lbl.T j' ∈ K ∧ pOn φ n K j' ∧ good W K j' := by
  induction j with
  | zero =>
    rw [A_gate W z₀ z₁ φ n K 0 _ (afterT_zero W z₀ z₁ φ hz n K hj)]
    constructor
    · rintro ⟨h1, h2, h3⟩ j' hj'; obtain rfl : j' = 0 := by omega
      exact ⟨h2, h1, h3⟩
    · intro h; obtain ⟨h2, h1, h3⟩ := h 0 le_rfl; exact ⟨h1, h2, h3⟩
  | succ j ih =>
    rw [A_gate W z₀ z₁ φ n K (j + 1) _ (afterT_succ W z₀ z₁ φ hz n K j hj), ih (by omega)]
    constructor
    · rintro ⟨h1, ⟨h2, h4⟩, h3⟩ j' hj'
      rcases Nat.lt_or_ge j' (j + 1) with hlt | hge
      · exact h4 j' (by omega)
      · obtain rfl : j' = j + 1 := by omega
        exact ⟨h2, h1, h3⟩
    · intro h
      obtain ⟨h2, h1, h3⟩ := h (j + 1) le_rfl
      exact ⟨h1, ⟨h2, fun j' hj' => h j' (by omega)⟩, h3⟩

lemma run_pre_a (hφ : φ ≠ []) (n : ℕ) (K : Set (Lbl Lω)) :
    run (step W z₀ z₁ φ) K (pre ω φ n) (init W z₀) (.S (φ.length - 1) W.a) =
      A W z₀ z₁ φ n K (φ.length - 1) := by
  have hm : φ.length - 1 + 1 = φ.length := by
    have := List.length_pos_of_ne_nil hφ; omega
  have hc : chain ω (φ.length - 1 + 1) = chain ω φ.length := by rw [hm]
  unfold A P s₂ pre
  rw [hc, run_append]

/-- **Reachability form of the reduction**: some kept set of the prefix makes `a_{m-1} = v` iff `φ` is
satisfiable. -/
theorem andFace_reach_iff (hz : z₀ ≠ z₁) (hφ : φ ≠ []) (n : ℕ) (hn : ∀ cl ∈ φ, ∀ l ∈ cl, l.1 < n) :
    (∃ K : Set (Lbl Lω), run (step W z₀ z₁ φ) K (pre ω φ n) (init W z₀) (.S (φ.length - 1) W.a) = W.v) ↔
      Sat φ := by
  have hm : 0 < φ.length := List.length_pos_of_ne_nil hφ
  simp only [run_pre_a W z₀ z₁ φ hφ n]
  simp only [A_iff_all W z₀ z₁ φ hz n _ _ (by omega : φ.length - 1 < φ.length)]
  constructor
  · rintro ⟨K, hK⟩
    refine ⟨asgOf n K, fun cl hcl => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hcl
    obtain ⟨-, ⟨idx, hidx, -, htrue⟩, -⟩ := hK j (by omega)
    have hget : φ.getD j [] = φ[j] := List.getD_eq_getElem _ _ hj
    rw [hget] at hidx
    refine ⟨φ[j][idx], List.getElem_mem hidx, ?_⟩
    have hl : lit φ j idx = φ[j][idx] := by simp only [lit, hget]; exact List.getD_eq_getElem _ _ hidx
    rw [hl] at htrue; exact htrue
  · rintro ⟨asg, hsat⟩
    obtain ⟨K', hK'⟩ := W.inP
    let K : Set (Lbl Lω) := {l | match l with | .X i => asg i = true | .G _ l' => l' ∈ K' | _ => True}
    refine ⟨K, fun j hj => ⟨trivial, ?_, ?_⟩⟩
    · have hj' : j < φ.length := by omega
      have hget : φ.getD j [] = φ[j] := List.getD_eq_getElem _ _ hj'
      obtain ⟨l, hl, hlt⟩ := hsat φ[j] (List.getElem_mem hj')
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hl
      refine ⟨idx, by rw [hget]; exact hidx, trivial, ?_⟩
      have hlit : lit φ j idx = φ[j][idx] := by simp only [lit, hget]; exact List.getD_eq_getElem _ _ hidx
      rw [hlit]
      have hv : φ[j][idx].1 < n := hn _ (List.getElem_mem hj') _ hl
      simp only [asgOf, hv, true_and, K, Set.mem_ofPred_eq]
      rw [← hlt]; cases asg φ[j][idx].1 <;> simp
    · have hk : keptIn K j = K' := by ext l; rfl
      simp only [good, hk]; exact hK'

lemma badSwap_YZ (hz : z₀ ≠ z₁) (s : Cell C' → D) :
    s ∈ badSwap (step W z₀ z₁ φ .Y) (step W z₀ z₁ φ .Z) ↔ s (.S (φ.length - 1) W.a) = W.v := by
  simp only [badSwap, Set.mem_ofPred_eq, step]
  by_cases h : s (.S (φ.length - 1) W.a) = W.v
  · have h' : (Function.update s Cell.w z₀) (.S (φ.length - 1) W.a) = W.v := by simp [Function.update_apply, h]
    rw [if_pos h]; simp only [h', if_true]
    simp only [Function.update_idem, ne_eq, h, iff_true]
    intro e; have := congrFun e .w; simp at this; exact hz this
  · have h' : ¬ (Function.update s Cell.w z₀) (.S (φ.length - 1) W.a) = W.v := by
      simp [Function.update_apply, h]
    rw [if_neg h]; simp only [h', if_false]; simp [h]

lemma pre_YZ_nodup (hω : ω.Nodup) (n : ℕ) : (pre ω φ n ++ [Lbl.Y, Lbl.Z]).Nodup := by
  have h1 : (xs n : List (Lbl Lω)).Nodup := List.Nodup.map (fun a b e => by cases e; rfl) List.nodup_range
  have h2 : (lits φ : List (Lbl Lω)).Nodup := by
    unfold lits
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => List.Nodup.map (fun a b e => by cases e; rfl) List.nodup_range, ?_⟩
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro j j' _ _ hne
    rw [Function.onFun, List.disjoint_left]
    intro l hl hl'
    simp only [List.mem_map] at hl hl'
    obtain ⟨_, _, rfl⟩ := hl; obtain ⟨_, _, e⟩ := hl'
    cases e; exact hne rfl
  have h3 : (chain ω φ.length).Nodup := by
    unfold chain
    rw [List.nodup_flatMap]
    refine ⟨fun j _ => ?_, ?_⟩
    · rw [List.nodup_cons]
      refine ⟨fun h => ?_, List.Nodup.map (fun a b e => by cases e; rfl) hω⟩
      simp only [List.mem_map] at h; obtain ⟨_, _, e⟩ := h; cases e
    · refine List.Pairwise.imp_of_mem ?_ List.nodup_range
      intro j j' _ _ hne
      rw [Function.onFun, List.disjoint_left]
      intro l hl hl'
      simp only [List.mem_cons, List.mem_map] at hl hl'
      rcases hl with rfl | ⟨_, _, rfl⟩ <;> rcases hl' with e | ⟨_, _, e⟩ <;> cases e <;> exact hne rfl
  have hpre : (pre ω φ n).Nodup := by
    unfold pre
    rw [List.nodup_append, List.nodup_append]
    refine ⟨⟨h1, h2, ?_⟩, h3, ?_⟩
    · intro a ha b hb e; subst e
      simp only [xs, List.mem_map] at ha; obtain ⟨_, _, rfl⟩ := ha
      obtain ⟨_, _, e⟩ := lits_shape φ _ hb; cases e
    · intro a ha b hb e; subst e
      simp only [chain, List.mem_flatMap, List.mem_cons, List.mem_map] at hb
      obtain ⟨_, _, rfl | ⟨_, _, rfl⟩⟩ := hb <;>
      · rcases List.mem_append.mp ha with ha | ha
        · simp only [xs, List.mem_map] at ha; obtain ⟨_, _, e⟩ := ha; cases e
        · obtain ⟨_, _, e⟩ := lits_shape φ _ ha; cases e
  rw [List.nodup_append]
  refine ⟨hpre, by simp, ?_⟩
  intro a ha b hb e; subst e
  simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hb
  unfold pre at ha
  rcases List.mem_append.mp ha with ha | ha
  · rcases List.mem_append.mp ha with ha | ha
    · simp only [xs, List.mem_map] at ha; obtain ⟨_, _, rfl⟩ := ha; rcases hb with e | e <;> cases e
    · obtain ⟨_, _, rfl⟩ := lits_shape φ _ ha; rcases hb with e | e <;> cases e
  · simp only [chain, List.mem_flatMap, List.mem_cons, List.mem_map] at ha
    obtain ⟨_, _, rfl | ⟨_, _, rfl⟩⟩ := ha <;> rcases hb with e | e <;> cases e

/-- **Theorem 35, reduction correctness** (paper, Theorem "AND-face criterion"): for every word `ω` with distinct
labels whose reach set `P_ω` has an AND face, every domain with two distinct values, and every nonempty CNF whose
variables are below `n`, `u Y Z` and `u Z Y` are deletion-equivalent under whole-state observation iff the CNF is
unsatisfiable. -/
theorem andFace_delEq_iff (hω : ω.Nodup) (hz : z₀ ≠ z₁) (hφ : φ ≠ []) (n : ℕ)
    (hn : ∀ cl ∈ φ, ∀ l ∈ cl, l.1 < n) :
    DelEq (step W z₀ z₁ φ) id (init W z₀) (pre ω φ n ++ [.Y, .Z]) (pre ω φ n ++ [.Z, .Y]) ↔ ¬ Sat φ := by
  have := one_swap (step W z₀ z₁ φ) (init W z₀) (pre ω φ n) [] .Y .Z (pre_YZ_nodup (ω := ω) φ hω n)
  rw [this, ← andFace_reach_iff W z₀ z₁ φ hz hφ n hn]
  simp only [Reach, badSwap_YZ W z₀ z₁ φ hz]

end proofs

end DeletionEquivalence.AndFace
