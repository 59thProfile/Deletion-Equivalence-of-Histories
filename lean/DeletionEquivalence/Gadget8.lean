import DeletionEquivalence.Cause

/-!
# Theorem 8 of the cause note, hardness side: the gadget history

`CAUSE-NOTE.md` §3, "Proof, NP side". Fix a coordinate `G` (control output) of a two-cell map, with an arbitrary
other coordinate `k` (carrier output), and values `a b c c'` and a relabelling `h` with
`h(G(a,c)) ≠ h(G(b,c))` and `h(G(a,c')) = h(G(b,c'))` (conditional passing). For every CNF the history below makes
step `e` an actual cause of the observed cell `T_m` iff the CNF is satisfiable. Every step is a unary two-cell copy,
a one-cell set, or the map `(G, k)` itself.
-/

namespace DeletionEquivalence.Gadget8

open Classical DeletionEquivalence

/-- Cells: variables `x i`, clause tokens `T i` (`T 0` is set by `e`), and per literal gadget `(i, j)` the temps. -/
inductive Cell
  | x (v : ℕ) | T (i : ℕ) | X (i j : ℕ) | Y (i j : ℕ) | W (i j : ℕ) | W' (i j : ℕ)
  deriving DecidableEq

/-- Labels (distinct by construction). -/
inductive Lbl
  | setx (v : ℕ) | e | cpX (i j : ℕ) | cpY (i j : ℕ) | g1 (i j : ℕ) | cpW (i j : ℕ) | cpW' (i j : ℕ) | g2 (i j : ℕ)
  deriving DecidableEq

variable {D : Type*} (G k : D → D → D) (a b c c' : D) (h : D → D)

/-- A literal is a variable and a sign; a CNF is a list of clauses. -/
abbrev CNF := List (List (ℕ × Bool))

/-- Copy into `X` of gadget `(i, ·)`: clause `0` reads `T 0 ∈ {a, b}`, later clauses read `G(a,c)` or `G(b,c)`. -/
noncomputable def phi (i : ℕ) (t : D) : D :=
  if i = 0 then (if t = b then b else a) else (if t = G b c then b else a)

/-- Copy into `W'`. -/
noncomputable def phi' (t : D) : D := if t = h (G b c) then b else a

/-- Copy of literal `l`'s variable into `Y`: `c` if the literal is true (`x = b` means the variable is true). -/
noncomputable def psi (l : ℕ × Bool) (t : D) : D := if decide (t = b) = l.2 then c else c'

/-- The literal of gadget `(i, j)`. -/
def lit (φ : CNF) (i j : ℕ) : ℕ × Bool := (φ.getD i []).getD j (0, true)

/-- The steps. -/
noncomputable def step (φ : CNF) : Lbl → (Cell → D) → (Cell → D)
  | .setx v, s => Function.update s (.x v) b
  | .e, s => Function.update s (.T 0) b
  | .cpX i j, s => Function.update s (.X i j) (phi G a b c i (s (.T i)))
  | .cpY i j, s => Function.update s (.Y i j) (psi b c c' (lit φ i j) (s (.x (lit φ i j).1)))
  | .g1 i j, s => Function.update (Function.update s (.Y i j) (G (s (.X i j)) (s (.Y i j))))
      (.X i j) (k (s (.X i j)) (s (.Y i j)))
  | .cpW i j, s => Function.update s (.W i j) (h (s (.Y i j)))
  | .cpW' i j, s => Function.update s (.W' i j) (phi' G a b c h (s (.W i j)))
  | .g2 i j, s => Function.update (Function.update s (.T (i + 1)) (G (s (.W' i j)) (s (.T (i + 1)))))
      (.W' i j) (k (s (.W' i j)) (s (.T (i + 1))))

/-- The start state. -/
def init : Cell → D
  | .x _ => a | .T 0 => a | .T (_ + 1) => c | .X _ _ => a | .Y _ _ => c' | .W _ _ => a | .W' _ _ => a

/-- One literal gadget. -/
def gad (i j : ℕ) : List Lbl := [.cpX i j, .cpY i j, .g1 i j, .cpW i j, .cpW' i j, .g2 i j]

/-- The block of clause `i`. -/
def blk (φ : CNF) (i : ℕ) : List Lbl := (List.range (φ.getD i []).length).flatMap (gad i)

/-- The history: set the variables, then `e`, then the clause blocks. -/
def hist (φ : CNF) (n : ℕ) : List Lbl :=
  (List.range n).map .setx ++ .e :: (List.range φ.length).flatMap (blk φ)

/-- The observer reads the last token. -/
def obs (φ : CNF) (s : Cell → D) : D := s (.T φ.length)

/-- Satisfiability. -/
def Sat (φ : CNF) : Prop := ∃ asg : ℕ → Bool, ∀ cl ∈ φ, ∃ l ∈ cl, asg l.1 = l.2

/-! ## One gadget in closed form -/

section gadget
variable (φ : CNF)

/-- The value of `T (i+1)` after gadget `(i, j)`, from a state whose gadget temps are still initial. -/
lemma gad_T (K : Set Lbl) (i j : ℕ) (s : Cell → D)
    (hX : s (.X i j) = a) (hY : s (.Y i j) = c') (hW : s (.W i j) = a) (hW' : s (.W' i j) = a) :
    run (step G k a b c c' h φ) K (gad i j) s (.T (i + 1)) =
      let X := if Lbl.cpX i j ∈ K then phi G a b c i (s (.T i)) else a
      let Y₀ := if Lbl.cpY i j ∈ K then psi b c c' (lit φ i j) (s (.x (lit φ i j).1)) else c'
      let Y := if Lbl.g1 i j ∈ K then G X Y₀ else Y₀
      let W := if Lbl.cpW i j ∈ K then h Y else a
      let W' := if Lbl.cpW' i j ∈ K then phi' G a b c h W else a
      if Lbl.g2 i j ∈ K then G W' (s (.T (i + 1))) else s (.T (i + 1)) := by
  simp only [gad, run_cons, run_nil]
  by_cases h1 : Lbl.cpX i j ∈ K <;> by_cases h2 : Lbl.cpY i j ∈ K <;> by_cases h3 : Lbl.g1 i j ∈ K <;>
    by_cases h4 : Lbl.cpW i j ∈ K <;> by_cases h5 : Lbl.cpW' i j ∈ K <;> by_cases h6 : Lbl.g2 i j ∈ K <;>
    simp [h1, h2, h3, h4, h5, h6, step, Function.update_apply, hX, hY, hW, hW']

/-- The cells a label writes. -/
def writes : Lbl → List Cell
  | .setx v => [.x v] | .e => [.T 0] | .cpX i j => [.X i j] | .cpY i j => [.Y i j]
  | .g1 i j => [.Y i j, .X i j] | .cpW i j => [.W i j] | .cpW' i j => [.W' i j] | .g2 i j => [.T (i + 1), .W' i j]

lemma step_frame (l : Lbl) (cl : Cell) (hc : cl ∉ writes l) (s : Cell → D) :
    step G k a b c c' h φ l s cl = s cl := by
  cases l <;> simp only [writes, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil] at hc <;>
    simp only [step, Function.update_apply] <;> grind

lemma run_frame (K : Set Lbl) (L : List Lbl) (cl : Cell) (hc : ∀ l ∈ L, cl ∉ writes l) (s : Cell → D) :
    run (step G k a b c c' h φ) K L s cl = s cl := by
  induction L generalizing s with
  | nil => rfl
  | cons l L ih =>
    simp only [run_cons]
    rw [ih (fun l' hl' => hc l' (by simp [hl']))]
    split_ifs
    · exact step_frame G k a b c c' h φ l cl (hc l (by simp)) s
    · rfl

lemma run_flatMap_succ (K : Set Lbl) (f : ℕ → List Lbl) (j : ℕ) (s : Cell → D) :
    run (step G k a b c c' h φ) K ((List.range (j + 1)).flatMap f) s =
      run (step G k a b c c' h φ) K (f j) (run (step G k a b c c' h φ) K ((List.range j).flatMap f) s) := by
  rw [List.range_succ, List.flatMap_append, run_append]; simp

/-- The state before block `i`. -/
noncomputable def S (n : ℕ) (K : Set Lbl) (i : ℕ) : Cell → D :=
  run (step G k a b c c' h φ) K ((List.range n).map .setx ++ .e :: (List.range i).flatMap (blk φ)) (init a c c')

lemma S_succ (n : ℕ) (K : Set Lbl) (i : ℕ) :
    S G k a b c c' h φ n K (i + 1) = run (step G k a b c c' h φ) K (blk φ i) (S G k a b c c' h φ n K i) := by
  simp only [S, run_append, run_cons]
  rw [run_flatMap_succ]

lemma mem_blk {l : Lbl} {i : ℕ} : l ∈ blk φ i → ∃ j, l ∈ gad i j := by
  intro hl; simp only [blk, List.mem_flatMap] at hl; obtain ⟨j, -, hj⟩ := hl; exact ⟨j, hj⟩

lemma mem_blks {l : Lbl} {i : ℕ} : l ∈ (List.range i).flatMap (blk φ) → ∃ i' < i, ∃ j, l ∈ gad i' j := by
  intro hl; simp only [List.mem_flatMap, List.mem_range] at hl
  obtain ⟨i', hi', hl'⟩ := hl; obtain ⟨j, hj⟩ := mem_blk φ hl'; exact ⟨i', hi', j, hj⟩

lemma prefix_x (n : ℕ) (K : Set Lbl) (v : ℕ) :
    run (step G k a b c c' h φ) K ((List.range n).map .setx) (init a c c') (.x v) =
      if Lbl.setx v ∈ K ∧ v < n then b else a := by
  induction n with
  | zero => simp [init]
  | succ n ih =>
    rw [List.range_succ, List.map_append, run_append]
    simp only [List.map_cons, List.map_nil, run_cons, run_nil]
    split_ifs with h1 h2 h2
    · by_cases hv : v = n
      · subst hv; simp [step]
      · simp only [step, Function.update_apply, Cell.x.injEq, hv, ite_false]; rw [ih]
        simp only [h2.1, true_and]; rw [if_pos (by omega)]
    · by_cases hv : v = n
      · subst hv; exact absurd ⟨h1, by omega⟩ h2
      · simp only [step, Function.update_apply, Cell.x.injEq, hv, ite_false]; rw [ih]
        rw [if_neg (by rintro ⟨h3, h4⟩; exact h2 ⟨h3, by omega⟩)]
    · rw [ih, if_pos ⟨h2.1, by have := h2.2; by_contra hc; exact h1 (by
        have : v = n := by omega
        exact this ▸ h2.1)⟩]
    · rw [ih, if_neg (by rintro ⟨h3, h4⟩; exact h2 ⟨h3, by omega⟩)]

lemma prefix_other (n : ℕ) (K : Set Lbl) (cl : Cell) (hcl : ∀ v, cl ≠ .x v) :
    run (step G k a b c c' h φ) K ((List.range n).map .setx) (init a c c') cl = init a c c' cl :=
  run_frame G k a b c c' h φ K _ cl (fun l hl => by
    simp only [List.mem_map] at hl; obtain ⟨v, -, rfl⟩ := hl; simp [writes, hcl v]) _

lemma S_x (n : ℕ) (K : Set Lbl) (i v : ℕ) :
    S G k a b c c' h φ n K i (.x v) = if Lbl.setx v ∈ K ∧ v < n then b else a := by
  simp only [S, run_append, run_cons]
  rw [run_frame G k a b c c' h φ K _ _ (fun l hl => by
    obtain ⟨i', -, j, hj⟩ := mem_blks φ hl; simp [gad] at hj; rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [writes])]
  by_cases he : Lbl.e ∈ K
  · rw [if_pos he, step_frame G k a b c c' h φ _ _ (by simp [writes])]; exact prefix_x G k a b c c' h φ n K v
  · rw [if_neg he]; exact prefix_x G k a b c c' h φ n K v

lemma S_T0 (n : ℕ) (K : Set Lbl) :
    S G k a b c c' h φ n K 0 (.T 0) = if Lbl.e ∈ K then b else a := by
  simp only [S, run_append, run_cons, List.range_zero, List.flatMap_nil, run_nil]
  split_ifs
  · simp [step]
  · rw [prefix_other G k a b c c' h φ n K _ (by simp)]; rfl

/-- Cells of later clauses are still initial before block `i`. -/
lemma S_fresh (n : ℕ) (K : Set Lbl) (i i' j : ℕ) (hi : i ≤ i') :
    S G k a b c c' h φ n K i (.X i' j) = a ∧ S G k a b c c' h φ n K i (.Y i' j) = c' ∧
    S G k a b c c' h φ n K i (.W i' j) = a ∧ S G k a b c c' h φ n K i (.W' i' j) = a ∧
    S G k a b c c' h φ n K i (.T (i' + 1)) = c := by
  have key : ∀ cl : Cell, (∀ v, cl ≠ .x v) → cl ≠ .T 0 →
      (∀ i'' < i, ∀ j', ∀ l ∈ gad i'' j', cl ∉ writes l) → S G k a b c c' h φ n K i cl = init a c c' cl := by
    intro cl hx hT hg
    simp only [S, run_append, run_cons]
    rw [run_frame G k a b c c' h φ K _ _ (fun l hl => by
      obtain ⟨i'', hi'', j', hj⟩ := mem_blks φ hl; exact hg i'' hi'' j' l hj)]
    by_cases he : Lbl.e ∈ K
    · rw [if_pos he, step_frame G k a b c c' h φ _ _ (by simp [writes, hT])]
      exact prefix_other G k a b c c' h φ n K cl hx
    · rw [if_neg he]; exact prefix_other G k a b c c' h φ n K cl hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [key _ (by simp) (by simp) (by
    intro i'' hi'' j' l hl; simp only [gad, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl
    rcases hl with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [writes] <;> omega)] <;> rfl

/-- The closed form of one gadget's output on `T (i+1)`, from the token `t = T i`, the literal copy `ψ` and the
current `u = T (i+1)`. -/
noncomputable def gout (K : Set Lbl) (i j : ℕ) (t ψ u : D) : D :=
  let X := if Lbl.cpX i j ∈ K then phi G a b c i t else a
  let Y₀ := if Lbl.cpY i j ∈ K then ψ else c'
  let Y := if Lbl.g1 i j ∈ K then G X Y₀ else Y₀
  let W := if Lbl.cpW i j ∈ K then h Y else a
  let W' := if Lbl.cpW' i j ∈ K then phi' G a b c h W else a
  if Lbl.g2 i j ∈ K then G W' u else u

lemma gad_T' (K : Set Lbl) (i j : ℕ) (s : Cell → D)
    (hX : s (.X i j) = a) (hY : s (.Y i j) = c') (hW : s (.W i j) = a) (hW' : s (.W' i j) = a) :
    run (step G k a b c c' h φ) K (gad i j) s (.T (i + 1)) =
      gout G a b c c' h K i j (s (.T i)) (psi b c c' (lit φ i j) (s (.x (lit φ i j).1))) (s (.T (i + 1))) := by
  rw [gad_T G k a b c c' h φ K i j s hX hY hW hW']; rfl

lemma phi_ab (i : ℕ) (t : D) : phi G a b c i t = a ∨ phi G a b c i t = b := by
  unfold phi; split_ifs <;> simp

lemma psi_cc (l : ℕ × Bool) (t : D) : psi b c c' l t = c ∨ psi b c c' l t = c' := by
  unfold psi; split_ifs <;> simp

/-- A gadget changes the difference on `T (i+1)` only through a kept literal copy that delivers `c`, and only if the
incoming tokens differ. Uses only `h(G(a,c')) = h(G(b,c'))`. -/
lemma gout_hard (hmerge : h (G a c') = h (G b c')) (K : Set Lbl) (i j : ℕ) (t₁ t₂ ψ u₁ u₂ : D)
    (hψ : ψ = c ∨ ψ = c') (hne : gout G a b c c' h K i j t₁ ψ u₁ ≠ gout G a b c c' h K i j t₂ ψ u₂) :
    u₁ ≠ u₂ ∨ (Lbl.cpY i j ∈ K ∧ ψ = c ∧ t₁ ≠ t₂) := by
  by_contra H
  push_neg at H
  obtain ⟨hu, H⟩ := H
  subst hu
  apply hne
  by_cases ht : t₁ = t₂
  · rw [ht]
  have hY0 : (if Lbl.cpY i j ∈ K then ψ else c') = c' := by
    split_ifs with hy
    · rcases hψ with hψ | hψ
      · exact absurd (H hy hψ) ht
      · exact hψ
    · rfl
  unfold gout; simp only
  rw [hY0]
  have hx₁ : (if Lbl.cpX i j ∈ K then phi G a b c i t₁ else a) = a ∨
      (if Lbl.cpX i j ∈ K then phi G a b c i t₁ else a) = b := by
    split_ifs; exacts [phi_ab G a b c i t₁, Or.inl rfl]
  have hx₂ : (if Lbl.cpX i j ∈ K then phi G a b c i t₂ else a) = a ∨
      (if Lbl.cpX i j ∈ K then phi G a b c i t₂ else a) = b := by
    split_ifs; exacts [phi_ab G a b c i t₂, Or.inl rfl]
  generalize (if Lbl.cpX i j ∈ K then phi G a b c i t₁ else a) = X₁ at *
  generalize (if Lbl.cpX i j ∈ K then phi G a b c i t₂ else a) = X₂ at *
  have hm : h (G X₁ c') = h (G X₂ c') := by
    rcases hx₁ with rfl | rfl <;> rcases hx₂ with rfl | rfl <;> simp [hmerge]
  split_ifs <;> simp [hm]

lemma gout_none (K : Set Lbl) (i j : ℕ) (t ψ u : D) (h6 : Lbl.g2 i j ∉ K) : gout G a b c c' h K i j t ψ u = u := by
  simp [gout, h6]

lemma gout_sat (hpass : h (G a c) ≠ h (G b c)) (K : Set Lbl) (i j : ℕ) (t ψ : D) (hall : ∀ l ∈ gad i j, l ∈ K)
    (hψ : ψ = c) :
    gout G a b c c' h K i j t ψ c = G (phi G a b c i t) c := by
  have hab : G a c ≠ G b c := fun e => hpass (by rw [e])
  have h1 := hall (.cpX i j) (by simp [gad]); have h2 := hall (.cpY i j) (by simp [gad])
  have h3 := hall (.g1 i j) (by simp [gad]); have h4 := hall (.cpW i j) (by simp [gad])
  have h5 := hall (.cpW' i j) (by simp [gad]); have h6 := hall (.g2 i j) (by simp [gad])
  simp only [gout, h1, h2, h3, h4, h5, h6, ite_true, hψ]
  rcases phi_ab G a b c i t with e | e <;> rw [e] <;> simp [phi', hpass, Ne.symm hpass]

lemma inblk_frame (K : Set Lbl) (i j : ℕ) (s : Cell → D) (cl : Cell)
    (hcl : ∀ j' < j, cl ≠ .X i j' ∧ cl ≠ .Y i j' ∧ cl ≠ .W i j' ∧ cl ≠ .W' i j') (hT : cl ≠ .T (i + 1)) :
    run (step G k a b c c' h φ) K ((List.range j).flatMap (gad i)) s cl = s cl :=
  run_frame G k a b c c' h φ K _ cl (fun l hl => by
    simp only [List.mem_flatMap, List.mem_range] at hl
    obtain ⟨j', hj', hl⟩ := hl
    obtain ⟨h1, h2, h3, h4⟩ := hcl j' hj'
    simp only [gad, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl
    rcases hl with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [writes, h1, h2, h3, h4, hT]) s

/-- Fresh gadget temps of clause `i`. -/
def Fresh (i : ℕ) (s : Cell → D) : Prop := ∀ j, s (.X i j) = a ∧ s (.Y i j) = c' ∧ s (.W i j) = a ∧ s (.W' i j) = a

/-- **Block lemma, hard direction.** If block `i` leaves `T (i+1)` different in two runs that agree on the variables
and start the block with equal `T (i+1)`, then some gadget kept a literal copy delivering `c`, and the incoming tokens
`T i` differed. -/
lemma blk_hard (hmerge : h (G a c') = h (G b c')) (K : Set Lbl) (i : ℕ) (s₁ s₂ : Cell → D)
    (hx : ∀ v, s₁ (.x v) = s₂ (.x v)) (hf₁ : Fresh a c' i s₁) (hf₂ : Fresh a c' i s₂)
    (hu : s₁ (.T (i + 1)) = s₂ (.T (i + 1)))
    (hne : run (step G k a b c c' h φ) K (blk φ i) s₁ (.T (i + 1)) ≠
      run (step G k a b c c' h φ) K (blk φ i) s₂ (.T (i + 1))) :
    (∃ j < (φ.getD i []).length, Lbl.cpY i j ∈ K ∧ psi b c c' (lit φ i j) (s₁ (.x (lit φ i j).1)) = c) ∧
      s₁ (.T i) ≠ s₂ (.T i) := by
  unfold blk at hne
  generalize (φ.getD i []).length = len at *
  induction len with
  | zero => simp at hne; exact absurd hu hne
  | succ J ih =>
    rw [run_flatMap_succ, run_flatMap_succ] at hne
    have fr : ∀ (s : Cell → D), Fresh a c' i s → ∀ cl, (∀ j' < J, cl ≠ .X i j' ∧ cl ≠ .Y i j' ∧ cl ≠ .W i j' ∧
        cl ≠ .W' i j') → cl ≠ .T (i + 1) →
        run (step G k a b c c' h φ) K ((List.range J).flatMap (gad i)) s cl = s cl :=
      fun s _ cl h1 h2 => inblk_frame G k a b c c' h φ K i J s cl h1 h2
    have own : ∀ j' < J, Cell.X i J ≠ .X i j' ∧ Cell.X i J ≠ .Y i j' ∧ Cell.X i J ≠ .W i j' ∧ Cell.X i J ≠ .W' i j' :=
      fun j' hj' => by simp; omega
    have ownY : ∀ j' < J, Cell.Y i J ≠ .X i j' ∧ Cell.Y i J ≠ .Y i j' ∧ Cell.Y i J ≠ .W i j' ∧ Cell.Y i J ≠ .W' i j' :=
      fun j' hj' => by simp; omega
    have ownW : ∀ j' < J, Cell.W i J ≠ .X i j' ∧ Cell.W i J ≠ .Y i j' ∧ Cell.W i J ≠ .W i j' ∧ Cell.W i J ≠ .W' i j' :=
      fun j' hj' => by simp; omega
    have ownW' : ∀ j' < J, Cell.W' i J ≠ .X i j' ∧ Cell.W' i J ≠ .Y i j' ∧ Cell.W' i J ≠ .W i j' ∧
        Cell.W' i J ≠ .W' i j' := fun j' hj' => by simp; omega
    have tT : ∀ j' < J, Cell.T i ≠ .X i j' ∧ Cell.T i ≠ .Y i j' ∧ Cell.T i ≠ .W i j' ∧ Cell.T i ≠ .W' i j' :=
      fun j' _ => by simp
    have tx : ∀ v, ∀ j' < J, Cell.x v ≠ .X i j' ∧ Cell.x v ≠ .Y i j' ∧ Cell.x v ≠ .W i j' ∧ Cell.x v ≠ .W' i j' :=
      fun v j' _ => by simp
    rw [gad_T' G k a b c c' h φ K i J _ (by rw [fr s₁ hf₁ _ (own) (by simp)]; exact (hf₁ J).1)
        (by rw [fr s₁ hf₁ _ ownY (by simp)]; exact (hf₁ J).2.1) (by rw [fr s₁ hf₁ _ ownW (by simp)]; exact (hf₁ J).2.2.1)
        (by rw [fr s₁ hf₁ _ ownW' (by simp)]; exact (hf₁ J).2.2.2),
      gad_T' G k a b c c' h φ K i J _ (by rw [fr s₂ hf₂ _ (own) (by simp)]; exact (hf₂ J).1)
        (by rw [fr s₂ hf₂ _ ownY (by simp)]; exact (hf₂ J).2.1) (by rw [fr s₂ hf₂ _ ownW (by simp)]; exact (hf₂ J).2.2.1)
        (by rw [fr s₂ hf₂ _ ownW' (by simp)]; exact (hf₂ J).2.2.2)] at hne
    rw [fr s₁ hf₁ _ tT (by simp), fr s₂ hf₂ _ tT (by simp), fr s₁ hf₁ _ (tx _) (by simp),
      fr s₂ hf₂ _ (tx _) (by simp), ← hx] at hne
    rcases gout_hard G a b c c' h hmerge K i J _ _ _ _ _ (psi_cc b c c' _ _) hne with h1 | ⟨h1, h2, h3⟩
    · obtain ⟨⟨j, hj, hj'⟩, ht⟩ := ih h1
      exact ⟨⟨j, by omega, hj'⟩, ht⟩
    · exact ⟨⟨J, by omega, h1, h2⟩, h3⟩

/-- **Block lemma, easy direction.** If block `i` keeps exactly gadget `J` (all six steps, and no other second gate),
and its literal copy delivers `c`, the block writes `G(φ_i(T i), c)` into `T (i+1)`. -/
lemma blk_sat (hpass : h (G a c) ≠ h (G b c)) (K : Set Lbl) (i J : ℕ) (hJ : J < (φ.getD i []).length)
    (hall : ∀ l ∈ gad i J, l ∈ K) (hnone : ∀ j, j ≠ J → Lbl.g2 i j ∉ K) (s : Cell → D) (hf : Fresh a c' i s)
    (hu : s (.T (i + 1)) = c) (hψ : psi b c c' (lit φ i J) (s (.x (lit φ i J).1)) = c) :
    run (step G k a b c c' h φ) K (blk φ i) s (.T (i + 1)) = G (phi G a b c i (s (.T i))) c := by
  unfold blk
  suffices H : ∀ j, run (step G k a b c c' h φ) K ((List.range j).flatMap (gad i)) s (.T (i + 1)) =
      if j ≤ J then c else G (phi G a b c i (s (.T i))) c by
    rw [H, if_neg (by omega)]
  intro j
  induction j with
  | zero => simp [hu]
  | succ j ih =>
    rw [run_flatMap_succ]
    have fr : ∀ cl, (∀ j' < j, cl ≠ .X i j' ∧ cl ≠ .Y i j' ∧ cl ≠ .W i j' ∧ cl ≠ .W' i j') → cl ≠ .T (i + 1) →
        run (step G k a b c c' h φ) K ((List.range j).flatMap (gad i)) s cl = s cl :=
      fun cl h1 h2 => inblk_frame G k a b c c' h φ K i j s cl h1 h2
    rw [gad_T' G k a b c c' h φ K i j _ (by rw [fr _ (fun j' hj' => by simp; omega) (by simp)]; exact (hf j).1)
        (by rw [fr _ (fun j' hj' => by simp; omega) (by simp)]; exact (hf j).2.1)
        (by rw [fr _ (fun j' hj' => by simp; omega) (by simp)]; exact (hf j).2.2.1)
        (by rw [fr _ (fun j' hj' => by simp; omega) (by simp)]; exact (hf j).2.2.2),
      fr _ (fun j' _ => by simp) (by simp), fr _ (fun j' _ => by simp) (by simp), ih]
    by_cases hjJ : j = J
    · subst hjJ
      rw [if_pos le_rfl, if_neg (by omega)]
      exact gout_sat G a b c c' h hpass K i j _ _ hall hψ
    · rw [gout_none G a b c c' h K i j _ _ _ (hnone j hjJ)]
      by_cases hj : j ≤ J
      · rw [if_pos hj, if_pos (by omega)]
      · rw [if_neg hj, if_neg (by omega)]

end gadget

/-- **Theorem 8 of the cause note, hardness: gadget correctness.** For any coordinate `G` that passes
conditionally (`h(G(a,c)) ≠ h(G(b,c))`, `h(G(a,c')) = h(G(b,c'))`), any other coordinate `k`, and any CNF whose
variables are below `n`, step `e` is an actual cause of the observed token in the gadget history iff the CNF is
satisfiable. -/
theorem actualCause_iff_sat {D : Type*} (G k : D → D → D) (a b c c' : D) (h : D → D)
    (hpass : h (G a c) ≠ h (G b c)) (hmerge : h (G a c') = h (G b c')) (φ : CNF) (n : ℕ)
    (hn : ∀ cl ∈ φ, ∀ l ∈ cl, l.1 < n) :
    ActualCause (step G k a b c c' h φ) (obs φ) (init a c c') (hist φ n) .e ↔ Sat φ := by
  have hab : a ≠ b := fun e => hpass (by rw [e])
  have hGab : G a c ≠ G b c := fun e => hpass (by rw [e])
  have hcc : c ≠ c' := fun e => hpass (by rw [e]; exact hmerge)
  have hrun : ∀ K : Set Lbl, run (step G k a b c c' h φ) K (hist φ n) (init a c c') =
      S G k a b c c' h φ n K φ.length := fun K => rfl
  have blk_ne_e : ∀ i, ∀ l ∈ blk φ i, l ≠ .e := by
    intro i l hl; obtain ⟨j, hj⟩ := mem_blk φ hl
    simp only [gad, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  -- both runs agree with `K` on block labels
  have congr1 : ∀ (K : Set Lbl) i s, run (step G k a b c c' h φ) (insert .e K) (blk φ i) s =
      run (step G k a b c c' h φ) K (blk φ i) s := fun K i s => run_congr _ _ (fun l hl => by
        simp [blk_ne_e i l hl]) s
  have congr2 : ∀ (K : Set Lbl) i s, run (step G k a b c c' h φ) (K \ {.e}) (blk φ i) s =
      run (step G k a b c c' h φ) K (blk φ i) s := fun K i s => run_congr _ _ (fun l hl => by
        simp [blk_ne_e i l hl]) s
  have fresh : ∀ K i, Fresh a c' i (S G k a b c c' h φ n K i) := fun K i j =>
    let H := S_fresh G k a b c c' h φ n K i i j le_rfl; ⟨H.1, H.2.1, H.2.2.1, H.2.2.2.1⟩
  have psi_iff : ∀ (l : ℕ × Bool) (t : D), t = a ∨ t = b → (psi b c c' l t = c ↔ decide (t = b) = l.2) := by
    intro l t _; unfold psi; split_ifs with h1 <;> simp [h1, Ne.symm hcc]
  constructor
  · -- AC ⇒ SAT
    rintro ⟨K, hK⟩
    simp only [obs, hrun] at hK
    let asg : ℕ → Bool := fun v => decide (Lbl.setx v ∈ K ∧ v < n)
    have hxv : ∀ K' : Set Lbl, (∀ v, Lbl.setx v ∈ K' ↔ Lbl.setx v ∈ K) → ∀ i v,
        S G k a b c c' h φ n K' i (.x v) = if asg v then b else a := by
      intro K' hK' i v; rw [S_x]; simp [asg, hK']
    have hx1 := hxv (insert .e K) (fun v => by simp)
    have hx2 := hxv (K \ {.e}) (fun v => by simp)
    have key : ∀ i ≤ φ.length, S G k a b c c' h φ n (insert .e K) i (.T i) ≠
        S G k a b c c' h φ n (K \ {.e}) i (.T i) →
        ∀ i' < i, ∃ l ∈ φ.getD i' [], asg l.1 = l.2 := by
      intro i
      induction i with
      | zero => intro _ _ i' hi'; omega
      | succ i ih =>
        intro hi hne i' hi'
        rw [S_succ, S_succ, congr1, congr2] at hne
        obtain ⟨⟨j, hj, -, hψ⟩, ht⟩ := blk_hard G k a b c c' h φ hmerge K i _ _
          (fun v => by rw [hx1, hx2]) (fresh _ i) (fresh _ i)
          (by rw [(S_fresh G k a b c c' h φ n _ i i 0 le_rfl).2.2.2.2,
                  (S_fresh G k a b c c' h φ n _ i i 0 le_rfl).2.2.2.2]) hne
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | rfl
        · exact ih (by omega) ht i' hlt
        · refine ⟨lit φ i' j, ?_, ?_⟩
          · simp only [lit]; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
          · rw [hx1] at hψ
            rw [psi_iff _ _ (by split_ifs <;> simp)] at hψ
            rw [← hψ]; by_cases hv : asg (lit φ i' j).1 <;> simp [hv, hab]
    refine ⟨asg, fun cl hcl => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcl
    have := key φ.length le_rfl hK i hi
    rwa [List.getD_eq_getElem _ _ hi] at this
  · -- SAT ⇒ AC
    rintro ⟨asg, hsat⟩
    have hJ : ∀ i, ∃ J, i < φ.length → J < (φ.getD i []).length ∧ asg (lit φ i J).1 = (lit φ i J).2 := by
      intro i
      by_cases hi : i < φ.length
      · obtain ⟨l, hl, hla⟩ := hsat _ (List.getElem_mem hi)
        obtain ⟨J, hJ, rfl⟩ := List.getElem_of_mem hl
        refine ⟨J, fun _ => ⟨by rw [List.getD_eq_getElem _ _ hi]; exact hJ, ?_⟩⟩
        simp only [lit]; rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hJ]; exact hla
      · exact ⟨0, fun h' => absurd h' hi⟩
    choose J hJ using hJ
    let K : Set Lbl := {l | (∃ v, l = .setx v ∧ asg v = true) ∨ (∃ i, l ∈ gad i (J i))}
    refine ⟨K, ?_⟩
    simp only [obs, hrun]
    have hsetK : ∀ v, Lbl.setx v ∈ K ↔ asg v = true := by
      intro v; constructor
      · rintro (⟨v', hv', h1⟩ | ⟨i', h1⟩)
        · obtain rfl := Lbl.setx.inj hv'; exact h1
        · simp [gad] at h1
      · exact fun h1 => Or.inl ⟨v, rfl, h1⟩
    have hxv : ∀ K' : Set Lbl, (∀ v, Lbl.setx v ∈ K' ↔ Lbl.setx v ∈ K) → ∀ i v, v < n →
        S G k a b c c' h φ n K' i (.x v) = if asg v then b else a := by
      intro K' hK' i v hv; rw [S_x, hK', hsetK]; simp [hv]
    let tb : ℕ → D := fun i => if i = 0 then b else G b c
    let ta : ℕ → D := fun i => if i = 0 then a else G a c
    have inv : ∀ i ≤ φ.length, S G k a b c c' h φ n (insert .e K) i (.T i) = tb i ∧
        S G k a b c c' h φ n (K \ {.e}) i (.T i) = ta i := by
      intro i
      induction i with
      | zero => intro _; simp [S_T0, tb, ta]
      | succ i ih =>
        intro hi
        obtain ⟨ih1, ih2⟩ := ih (by omega)
        obtain ⟨hJlt, hJsat⟩ := hJ i (by omega)
        have hall : ∀ l ∈ gad i (J i), l ∈ K := fun l hl => Or.inr ⟨i, hl⟩
        have hnone : ∀ j, j ≠ J i → Lbl.g2 i j ∉ K := by
          intro j hj hm
          rcases hm with ⟨v, hv, -⟩ | ⟨i', hi'⟩
          · exact Lbl.noConfusion hv
          · simp [gad] at hi'; exact hj (hi'.2 ▸ hi'.1 ▸ rfl)
        have hiφ : i < φ.length := by omega
        have hgd : φ.getD i [] = φ[i] := List.getD_eq_getElem _ _ hiφ
        have hJ' : J i < φ[i].length := hgd ▸ hJlt
        have hlit : lit φ i (J i) = φ[i][J i] := by
          simp only [lit, hgd]; exact List.getD_eq_getElem _ _ hJ'
        have hlitn : (lit φ i (J i)).1 < n := by
          rw [hlit]; exact hn _ (List.getElem_mem _) _ (List.getElem_mem _)
        have hψ : ∀ K' : Set Lbl, (∀ v, Lbl.setx v ∈ K' ↔ Lbl.setx v ∈ K) →
            psi b c c' (lit φ i (J i)) (S G k a b c c' h φ n K' i (.x (lit φ i (J i)).1)) = c := by
          intro K' hK'
          rw [hxv K' hK' i _ hlitn, psi_iff _ _ (by split_ifs <;> simp)]
          rw [← hJsat]; by_cases hv : asg (lit φ i (J i)).1 <;> simp [hv, hab]
        rw [S_succ, S_succ, congr1, congr2,
          blk_sat G k a b c c' h φ hpass K i (J i) hJlt hall hnone _ (fresh _ i)
            (S_fresh G k a b c c' h φ n _ i i 0 le_rfl).2.2.2.2 (hψ _ (fun v => by simp)),
          blk_sat G k a b c c' h φ hpass K i (J i) hJlt hall hnone _ (fresh _ i)
            (S_fresh G k a b c c' h φ n _ i i 0 le_rfl).2.2.2.2 (hψ _ (fun v => by simp)), ih1, ih2]
        simp only [tb, ta, phi]
        by_cases hi0 : i = 0
        · simp [hi0, hab, Ne.symm hab]
        · simp [hi0, hGab]
    obtain ⟨h1, h2⟩ := inv φ.length le_rfl
    rw [h1, h2]
    simp only [tb, ta]
    split_ifs
    · exact Ne.symm hab
    · exact Ne.symm hGab

end DeletionEquivalence.Gadget8
