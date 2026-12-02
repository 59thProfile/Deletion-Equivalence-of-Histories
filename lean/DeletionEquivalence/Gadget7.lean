import DeletionEquivalence.Cause

/-!
# Theorem 7 of the cause note, hardness side: original Halpern–Pearl causes

`CAUSE-NOTE.md` §4, Theorem 7. Every non-affine Boolean coordinate of two inputs has the form
`G(p, q) = r ⊕ ((p ⊕ α) ∧ (q ⊕ β))` (`nonaffine_form`): with control `q` active (`q = ¬β`) it passes the carrier `p`,
with `q` inactive it outputs `r`. The gadget history below makes the run that keeps `e` blind to the gadgets: its
outcome is `r` for every CNF with nonempty clauses. For every such CNF, `e` is an original-HP cause of the observed
token iff the CNF is satisfiable. Every step is a one-cell set, a copy or negated copy, or the map `(G, k)` with an
arbitrary other coordinate `k`.
-/

namespace DeletionEquivalence.Gadget7

open Classical DeletionEquivalence

/-- **Normal form of non-affine Boolean coordinates.** A Boolean function of two inputs that is not affine over GF(2)
is `r ⊕ ((p ⊕ α) ∧ (q ⊕ β))` for some `r, α, β`. -/
theorem nonaffine_form (g : Bool → Bool → Bool)
    (hg : ¬ ∃ c₀ c₁ c₂ : Bool, ∀ p q, g p q = (c₀ ^^ (c₁ && p) ^^ (c₂ && q))) :
    ∃ r α β : Bool, ∀ p q, g p q = (r ^^ ((p ^^ α) && (q ^^ β))) := by
  revert hg
  have key : ∀ g₀₀ g₀₁ g₁₀ g₁₁ : Bool,
      (¬ ∃ c₀ c₁ c₂ : Bool, ∀ p q : Bool, (if p then (if q then g₁₁ else g₁₀) else (if q then g₀₁ else g₀₀)) =
        (c₀ ^^ (c₁ && p) ^^ (c₂ && q))) →
      ∃ r α β : Bool, ∀ p q : Bool, (if p then (if q then g₁₁ else g₁₀) else (if q then g₀₁ else g₀₀)) =
        (r ^^ ((p ^^ α) && (q ^^ β))) := by decide
  intro hg
  have hgf : ∀ p q, g p q = (if p then (if q then g true true else g true false) else
      (if q then g false true else g false false)) := by
    intro p q; cases p <;> cases q <;> rfl
  obtain ⟨r, α, β, h⟩ := key (g false false) (g false true) (g true false) (g true true)
    (fun ⟨c₀, c₁, c₂, h⟩ => hg ⟨c₀, c₁, c₂, fun p q => (hgf p q).trans (h p q)⟩)
  exact ⟨r, α, β, fun p q => (hgf p q).trans (h p q)⟩

/-- Cells and labels, as in the Theorem 8 gadget with one temp `Z` after the first gate. -/
inductive Cell
  | x (v : ℕ) | T (i : ℕ) | X (i j : ℕ) | Y (i j : ℕ) | Z (i j : ℕ)
  deriving DecidableEq

inductive Lbl
  | setx (v : ℕ) | e | cpX (i j : ℕ) | cpY (i j : ℕ) | g1 (i j : ℕ) | cpZ (i j : ℕ) | g2 (i j : ℕ)
  deriving DecidableEq

/-- The map: control output `G`, any carrier output `k`. -/
structure Par where
  r : Bool
  α : Bool
  β : Bool
  k : Bool → Bool → Bool

variable (P : Par)

def Par.G (p q : Bool) : Bool := P.r ^^ ((p ^^ P.α) && (q ^^ P.β))

abbrev CNF := List (List (ℕ × Bool))

def lit (φ : CNF) (i j : ℕ) : ℕ × Bool := (φ.getD i []).getD j (0, true)

/-- Negation bit of the `X` copy: makes `X = α` in the kept run (`T 0 = 1`, later tokens `r`). -/
def Par.kap (i : ℕ) : Bool := if i = 0 then !P.α else P.r ^^ P.α

/-- Literal copy: active control `¬β` iff the literal is true. -/
def Par.psi (l : ℕ × Bool) (t : Bool) : Bool := if t = l.2 then !P.β else P.β

noncomputable def Par.step (φ : CNF) : Lbl → (Cell → Bool) → (Cell → Bool)
  | .setx v, s => Function.update s (.x v) true
  | .e, s => Function.update s (.T 0) true
  | .cpX i j, s => Function.update s (.X i j) (s (.T i) ^^ P.kap i)
  | .cpY i j, s => Function.update s (.Y i j) (P.psi (lit φ i j) (s (.x (lit φ i j).1)))
  | .g1 i j, s => Function.update (Function.update s (.Y i j) (P.G (s (.X i j)) (s (.Y i j))))
      (.X i j) (P.k (s (.X i j)) (s (.Y i j)))
  | .cpZ i j, s => Function.update s (.Z i j) (s (.Y i j) ^^ P.r ^^ P.α)
  | .g2 i j, s => Function.update (Function.update s (.T (i + 1)) (P.G (s (.Z i j)) (s (.T (i + 1)))))
      (.Z i j) (P.k (s (.Z i j)) (s (.T (i + 1))))

def Par.init : Cell → Bool
  | .x _ => false | .T 0 => false | .T (_ + 1) => !P.β | .X _ _ => false | .Y _ _ => P.β | .Z _ _ => false

def gad (i j : ℕ) : List Lbl := [.cpX i j, .cpY i j, .g1 i j, .cpZ i j, .g2 i j]

def blk (φ : CNF) (i : ℕ) : List Lbl := (List.range (φ.getD i []).length).flatMap (gad i)

def hist (φ : CNF) (n : ℕ) : List Lbl :=
  (List.range n).map .setx ++ .e :: (List.range φ.length).flatMap (blk φ)

def obs (φ : CNF) (s : Cell → Bool) : Bool := s (.T φ.length)

def Sat (φ : CNF) : Prop := ∃ asg : ℕ → Bool, ∀ cl ∈ φ, ∃ l ∈ cl, asg l.1 = l.2

section gadget
variable (φ : CNF)

/-- Closed form of one gadget's output on `T (i+1)`. -/
noncomputable def Par.gout (K : Set Lbl) (i j : ℕ) (t ψ u : Bool) : Bool :=
  let X := if Lbl.cpX i j ∈ K then t ^^ P.kap i else false
  let Y₀ := if Lbl.cpY i j ∈ K then ψ else P.β
  let Y := if Lbl.g1 i j ∈ K then P.G X Y₀ else Y₀
  let Z := if Lbl.cpZ i j ∈ K then Y ^^ P.r ^^ P.α else false
  if Lbl.g2 i j ∈ K then P.G Z u else u

lemma gad_T (K : Set Lbl) (i j : ℕ) (s : Cell → Bool)
    (hX : s (.X i j) = false) (hY : s (.Y i j) = P.β) (hZ : s (.Z i j) = false) :
    run (P.step φ) K (gad i j) s (.T (i + 1)) =
      P.gout K i j (s (.T i)) (P.psi (lit φ i j) (s (.x (lit φ i j).1))) (s (.T (i + 1))) := by
  simp only [gad, run_cons, run_nil, Par.gout]
  by_cases h1 : Lbl.cpX i j ∈ K <;> by_cases h2 : Lbl.cpY i j ∈ K <;> by_cases h3 : Lbl.g1 i j ∈ K <;>
    by_cases h4 : Lbl.cpZ i j ∈ K <;> by_cases h5 : Lbl.g2 i j ∈ K <;>
    simp [h1, h2, h3, h4, h5, Par.step, Function.update_apply, hX, hY, hZ]

def writes : Lbl → List Cell
  | .setx v => [.x v] | .e => [.T 0] | .cpX i j => [.X i j] | .cpY i j => [.Y i j]
  | .g1 i j => [.Y i j, .X i j] | .cpZ i j => [.Z i j] | .g2 i j => [.T (i + 1), .Z i j]

lemma step_frame (l : Lbl) (cl : Cell) (hc : cl ∉ writes l) (s : Cell → Bool) : P.step φ l s cl = s cl := by
  cases l <;> simp only [writes, List.mem_cons, List.mem_singleton, not_or, List.not_mem_nil] at hc <;>
    simp only [Par.step, Function.update_apply] <;> grind

lemma run_frame (K : Set Lbl) (L : List Lbl) (cl : Cell) (hc : ∀ l ∈ L, cl ∉ writes l) (s : Cell → Bool) :
    run (P.step φ) K L s cl = s cl := by
  induction L generalizing s with
  | nil => rfl
  | cons l L ih =>
    simp only [run_cons]
    rw [ih (fun l' hl' => hc l' (by simp [hl']))]
    split_ifs
    · exact step_frame P φ l cl (hc l (by simp)) s
    · rfl

lemma run_flatMap_succ (K : Set Lbl) (f : ℕ → List Lbl) (j : ℕ) (s : Cell → Bool) :
    run (P.step φ) K ((List.range (j + 1)).flatMap f) s =
      run (P.step φ) K (f j) (run (P.step φ) K ((List.range j).flatMap f) s) := by
  rw [List.range_succ, List.flatMap_append, run_append]; simp

noncomputable def S (n : ℕ) (K : Set Lbl) (i : ℕ) : Cell → Bool :=
  run (P.step φ) K ((List.range n).map .setx ++ .e :: (List.range i).flatMap (blk φ)) P.init

lemma S_succ (n : ℕ) (K : Set Lbl) (i : ℕ) : S P φ n K (i + 1) = run (P.step φ) K (blk φ i) (S P φ n K i) := by
  simp only [S, run_append, run_cons]; rw [run_flatMap_succ]

lemma mem_blk {l : Lbl} {i : ℕ} : l ∈ blk φ i → ∃ j, l ∈ gad i j := by
  intro hl; simp only [blk, List.mem_flatMap] at hl; obtain ⟨j, -, hj⟩ := hl; exact ⟨j, hj⟩

lemma mem_blks {l : Lbl} {i : ℕ} : l ∈ (List.range i).flatMap (blk φ) → ∃ i' < i, ∃ j, l ∈ gad i' j := by
  intro hl; simp only [List.mem_flatMap, List.mem_range] at hl
  obtain ⟨i', hi', hl'⟩ := hl; obtain ⟨j, hj⟩ := mem_blk φ hl'; exact ⟨i', hi', j, hj⟩

lemma prefix_x (n : ℕ) (K : Set Lbl) (v : ℕ) :
    run (P.step φ) K ((List.range n).map .setx) P.init (.x v) = decide (Lbl.setx v ∈ K ∧ v < n) := by
  induction n with
  | zero => simp [Par.init]
  | succ n ih =>
    rw [List.range_succ, List.map_append, run_append]
    simp only [List.map_cons, List.map_nil, run_cons, run_nil]
    by_cases hv : v = n
    · subst hv
      split_ifs with h1
      · simp [Par.step, h1]
      · rw [ih]; simp [h1]
    · have : (v < n + 1 ↔ v < n) := by omega
      split_ifs
      · simp only [Par.step, Function.update_apply, Cell.x.injEq, hv, ite_false]; rw [ih]; simp [this]
      · rw [ih]; simp [this]

lemma prefix_other (n : ℕ) (K : Set Lbl) (cl : Cell) (hcl : ∀ v, cl ≠ .x v) :
    run (P.step φ) K ((List.range n).map .setx) P.init cl = P.init cl :=
  run_frame P φ K _ cl (fun l hl => by
    simp only [List.mem_map] at hl; obtain ⟨v, -, rfl⟩ := hl; simp [writes, hcl v]) _

lemma S_x (n : ℕ) (K : Set Lbl) (i v : ℕ) : S P φ n K i (.x v) = decide (Lbl.setx v ∈ K ∧ v < n) := by
  simp only [S, run_append, run_cons]
  rw [run_frame P φ K _ _ (fun l hl => by
    obtain ⟨i', -, j, hj⟩ := mem_blks φ hl; simp [gad] at hj; rcases hj with rfl|rfl|rfl|rfl|rfl <;> simp [writes])]
  by_cases he : Lbl.e ∈ K
  · rw [if_pos he, step_frame P φ _ _ (by simp [writes])]; exact prefix_x P φ n K v
  · rw [if_neg he]; exact prefix_x P φ n K v

lemma S_T0 (n : ℕ) (K : Set Lbl) : S P φ n K 0 (.T 0) = decide (Lbl.e ∈ K) := by
  simp only [S, run_append, run_cons, List.range_zero, List.flatMap_nil, run_nil]
  by_cases he : Lbl.e ∈ K
  · simp [he, Par.step]
  · rw [if_neg he, prefix_other P φ n K _ (by simp)]; simp [he, Par.init]

/-- Fresh gadget temps of clause `i`. -/
def Fresh (i : ℕ) (s : Cell → Bool) : Prop := ∀ j, s (.X i j) = false ∧ s (.Y i j) = P.β ∧ s (.Z i j) = false

lemma S_fresh (n : ℕ) (K : Set Lbl) (i : ℕ) : Fresh P i (S P φ n K i) ∧ S P φ n K i (.T (i + 1)) = !P.β := by
  have key : ∀ cl : Cell, (∀ v, cl ≠ .x v) → cl ≠ .T 0 →
      (∀ i'' < i, ∀ j', ∀ l ∈ gad i'' j', cl ∉ writes l) → S P φ n K i cl = P.init cl := by
    intro cl hx hT hg
    simp only [S, run_append, run_cons]
    rw [run_frame P φ K _ _ (fun l hl => by
      obtain ⟨i'', hi'', j', hj⟩ := mem_blks φ hl; exact hg i'' hi'' j' l hj)]
    by_cases he : Lbl.e ∈ K
    · rw [if_pos he, step_frame P φ _ _ (by simp [writes, hT])]; exact prefix_other P φ n K cl hx
    · rw [if_neg he]; exact prefix_other P φ n K cl hx
  have gw : ∀ cl : Cell, (∀ i'' < i, ∀ j', cl ≠ .X i'' j' ∧ cl ≠ .Y i'' j' ∧ cl ≠ .Z i'' j' ∧ cl ≠ .T (i'' + 1)) →
      ∀ i'' < i, ∀ j', ∀ l ∈ gad i'' j', cl ∉ writes l := by
    intro cl hcl i'' hi'' j' l hl
    obtain ⟨h1, h2, h3, h4⟩ := hcl i'' hi'' j'
    simp only [gad, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl
    rcases hl with rfl|rfl|rfl|rfl|rfl <;> simp [writes, h1, h2, h3, h4]
  refine ⟨fun j => ⟨?_, ?_, ?_⟩, ?_⟩ <;>
    rw [key _ (by simp) (by simp) (gw _ (fun i'' hi'' j' => by simp; omega))] <;> rfl

lemma inblk_frame (K : Set Lbl) (i j : ℕ) (s : Cell → Bool) (cl : Cell)
    (hcl : ∀ j' < j, cl ≠ .X i j' ∧ cl ≠ .Y i j' ∧ cl ≠ .Z i j') (hT : cl ≠ .T (i + 1)) :
    run (P.step φ) K ((List.range j).flatMap (gad i)) s cl = s cl :=
  run_frame P φ K _ cl (fun l hl => by
    simp only [List.mem_flatMap, List.mem_range] at hl
    obtain ⟨j', hj', hl⟩ := hl
    obtain ⟨h1, h2, h3⟩ := hcl j' hj'
    simp only [gad, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hl
    rcases hl with rfl|rfl|rfl|rfl|rfl <;> simp [writes, h1, h2, h3, hT]) s

/-- With the control inactive (`β`), the gate outputs `r` whatever the carrier. -/
lemma G_inactive (p : Bool) : P.G p P.β = P.r := by simp [Par.G]

lemma psi_vals (l : ℕ × Bool) (t : Bool) : P.psi l t = !P.β ∨ P.psi l t = P.β := by
  unfold Par.psi; split_ifs <;> simp

lemma gout_hard (K : Set Lbl) (i j : ℕ) (t₁ t₂ ψ u₁ u₂ : Bool) (hψ : ψ = !P.β ∨ ψ = P.β)
    (hne : P.gout K i j t₁ ψ u₁ ≠ P.gout K i j t₂ ψ u₂) :
    u₁ ≠ u₂ ∨ (Lbl.cpY i j ∈ K ∧ ψ = !P.β ∧ t₁ ≠ t₂) := by
  by_contra H
  push_neg at H
  obtain ⟨hu, H⟩ := H
  subst hu
  apply hne
  by_cases ht : t₁ = t₂
  · rw [ht]
  have hY0 : (if Lbl.cpY i j ∈ K then ψ else P.β) = P.β := by
    split_ifs with hy
    · rcases hψ with hψ | hψ
      · exact absurd (H hy hψ) ht
      · exact hψ
    · rfl
  simp only [Par.gout, hY0, G_inactive]

lemma gout_none (K : Set Lbl) (i j : ℕ) (t ψ u : Bool) (h5 : Lbl.g2 i j ∉ K) : P.gout K i j t ψ u = u := by
  simp [Par.gout, h5]

lemma all_in (K : Set Lbl) (i j : ℕ) (hall : ∀ l ∈ gad i j, l ∈ K) :
    Lbl.cpX i j ∈ K ∧ Lbl.cpY i j ∈ K ∧ Lbl.g1 i j ∈ K ∧ Lbl.cpZ i j ∈ K ∧ Lbl.g2 i j ∈ K :=
  ⟨hall _ (by simp [gad]), hall _ (by simp [gad]), hall _ (by simp [gad]), hall _ (by simp [gad]),
    hall _ (by simp [gad])⟩

/-- A fully kept gadget whose literal copy is active passes the token: `T (i+1) := r ⊕ t ⊕ κ_i ⊕ α`. -/
lemma gout_sat (K : Set Lbl) (i j : ℕ) (t : Bool) (hall : ∀ l ∈ gad i j, l ∈ K) :
    P.gout K i j t (!P.β) (!P.β) = (P.r ^^ (t ^^ P.kap i ^^ P.α)) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := all_in K i j hall
  simp only [Par.gout, h1, h2, h3, h4, h5, ite_true, Par.G]
  cases t <;> cases P.r <;> cases P.α <;> cases P.β <;> cases P.kap i <;> decide

/-- A fully kept gadget whose `X` copy delivers `α` outputs `r`, whatever its literal and the current token. -/
lemma gout_full (K : Set Lbl) (i j : ℕ) (t ψ u : Bool) (hall : ∀ l ∈ gad i j, l ∈ K) (ht : (t ^^ P.kap i) = P.α) :
    P.gout K i j t ψ u = P.r := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := all_in K i j hall
  simp only [Par.gout, h1, h2, h3, h4, h5, ite_true, ht, Par.G]
  cases P.r <;> cases P.α <;> cases P.β <;> cases ψ <;> cases u <;> decide

lemma blk_hard (K : Set Lbl) (i : ℕ) (s₁ s₂ : Cell → Bool)
    (hx : ∀ v, s₁ (.x v) = s₂ (.x v)) (hf₁ : Fresh P i s₁) (hf₂ : Fresh P i s₂)
    (hu : s₁ (.T (i + 1)) = s₂ (.T (i + 1)))
    (hne : run (P.step φ) K (blk φ i) s₁ (.T (i + 1)) ≠ run (P.step φ) K (blk φ i) s₂ (.T (i + 1))) :
    (∃ j < (φ.getD i []).length, Lbl.cpY i j ∈ K ∧ P.psi (lit φ i j) (s₁ (.x (lit φ i j).1)) = !P.β) ∧
      s₁ (.T i) ≠ s₂ (.T i) := by
  unfold blk at hne
  generalize (φ.getD i []).length = len at *
  induction len with
  | zero => simp at hne; exact absurd hu hne
  | succ J ih =>
    rw [run_flatMap_succ, run_flatMap_succ] at hne
    have fr : ∀ (s : Cell → Bool) cl, (∀ j' < J, cl ≠ .X i j' ∧ cl ≠ .Y i j' ∧ cl ≠ .Z i j') →
        cl ≠ .T (i + 1) → run (P.step φ) K ((List.range J).flatMap (gad i)) s cl = s cl :=
      fun s cl h1 h2 => inblk_frame P φ K i J s cl h1 h2
    have oX : ∀ j' < J, Cell.X i J ≠ .X i j' ∧ Cell.X i J ≠ .Y i j' ∧ Cell.X i J ≠ .Z i j' :=
      fun j' hj' => by simp; omega
    have oY : ∀ j' < J, Cell.Y i J ≠ .X i j' ∧ Cell.Y i J ≠ .Y i j' ∧ Cell.Y i J ≠ .Z i j' :=
      fun j' hj' => by simp; omega
    have oZ : ∀ j' < J, Cell.Z i J ≠ .X i j' ∧ Cell.Z i J ≠ .Y i j' ∧ Cell.Z i J ≠ .Z i j' :=
      fun j' hj' => by simp; omega
    have tT : ∀ j' < J, Cell.T i ≠ .X i j' ∧ Cell.T i ≠ .Y i j' ∧ Cell.T i ≠ .Z i j' := fun j' _ => by simp
    have tx : ∀ v, ∀ j' < J, Cell.x v ≠ .X i j' ∧ Cell.x v ≠ .Y i j' ∧ Cell.x v ≠ .Z i j' := fun v j' _ => by simp
    rw [gad_T P φ K i J _ (by rw [fr s₁ _ oX (by simp)]; exact (hf₁ J).1)
        (by rw [fr s₁ _ oY (by simp)]; exact (hf₁ J).2.1) (by rw [fr s₁ _ oZ (by simp)]; exact (hf₁ J).2.2),
      gad_T P φ K i J _ (by rw [fr s₂ _ oX (by simp)]; exact (hf₂ J).1)
        (by rw [fr s₂ _ oY (by simp)]; exact (hf₂ J).2.1) (by rw [fr s₂ _ oZ (by simp)]; exact (hf₂ J).2.2)] at hne
    rw [fr s₁ _ tT (by simp), fr s₂ _ tT (by simp), fr s₁ _ (tx _) (by simp), fr s₂ _ (tx _) (by simp), ← hx] at hne
    rcases gout_hard P K i J _ _ _ _ _ (psi_vals P _ _) hne with h1 | ⟨h1, h2, h3⟩
    · obtain ⟨⟨j, hj, hj'⟩, ht⟩ := ih h1
      exact ⟨⟨j, by omega, hj'⟩, ht⟩
    · exact ⟨⟨J, by omega, h1, h2⟩, h3⟩

/-- A block that keeps exactly one gadget, with an active literal copy, writes `r ⊕ t ⊕ κ_i ⊕ α`. -/
lemma blk_sat (K : Set Lbl) (i J : ℕ) (hJ : J < (φ.getD i []).length)
    (hall : ∀ l ∈ gad i J, l ∈ K) (hnone : ∀ j, j ≠ J → Lbl.g2 i j ∉ K) (s : Cell → Bool) (hf : Fresh P i s)
    (hu : s (.T (i + 1)) = !P.β) (hψ : P.psi (lit φ i J) (s (.x (lit φ i J).1)) = !P.β) :
    run (P.step φ) K (blk φ i) s (.T (i + 1)) = (P.r ^^ (s (.T i) ^^ P.kap i ^^ P.α)) := by
  unfold blk
  suffices H : ∀ j, run (P.step φ) K ((List.range j).flatMap (gad i)) s (.T (i + 1)) =
      if j ≤ J then !P.β else (P.r ^^ (s (.T i) ^^ P.kap i ^^ P.α)) by
    rw [H, if_neg (by omega)]
  intro j
  induction j with
  | zero => simp [hu]
  | succ j ih =>
    rw [run_flatMap_succ]
    have fr : ∀ cl, (∀ j' < j, cl ≠ .X i j' ∧ cl ≠ .Y i j' ∧ cl ≠ .Z i j') → cl ≠ .T (i + 1) →
        run (P.step φ) K ((List.range j).flatMap (gad i)) s cl = s cl :=
      fun cl h1 h2 => inblk_frame P φ K i j s cl h1 h2
    rw [gad_T P φ K i j _ (by rw [fr _ (fun j' hj' => by simp; omega) (by simp)]; exact (hf j).1)
        (by rw [fr _ (fun j' hj' => by simp; omega) (by simp)]; exact (hf j).2.1)
        (by rw [fr _ (fun j' hj' => by simp; omega) (by simp)]; exact (hf j).2.2),
      fr _ (fun j' _ => by simp) (by simp), fr _ (fun j' _ => by simp) (by simp), ih]
    by_cases hjJ : j = J
    · subst hjJ
      rw [if_pos le_rfl, if_neg (by omega), hψ]
      exact gout_sat P K i j _ hall
    · rw [gout_none P K i j _ _ _ (hnone j hjJ)]
      by_cases hj : j ≤ J
      · rw [if_pos hj, if_pos (by omega)]
      · rw [if_neg hj, if_neg (by omega)]

/-- With every step kept and a token for which the `X` copy delivers `α`, a nonempty block writes `r`. -/
lemma blk_full (i : ℕ) (hlen : 0 < (φ.getD i []).length) (s : Cell → Bool) (hf : Fresh P i s)
    (ht : (s (.T i) ^^ P.kap i) = P.α) :
    run (P.step φ) Set.univ (blk φ i) s (.T (i + 1)) = P.r := by
  unfold blk
  suffices H : ∀ j, 0 < j → run (P.step φ) Set.univ ((List.range j).flatMap (gad i)) s (.T (i + 1)) = P.r from
    H _ hlen
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    rw [run_flatMap_succ]
    have fr : ∀ cl, (∀ j' < j, cl ≠ .X i j' ∧ cl ≠ .Y i j' ∧ cl ≠ .Z i j') → cl ≠ .T (i + 1) →
        run (P.step φ) Set.univ ((List.range j).flatMap (gad i)) s cl = s cl :=
      fun cl h1 h2 => inblk_frame P φ Set.univ i j s cl h1 h2
    rw [gad_T P φ Set.univ i j _ (by rw [fr _ (fun j' hj' => by simp; omega) (by simp)]; exact (hf j).1)
        (by rw [fr _ (fun j' hj' => by simp; omega) (by simp)]; exact (hf j).2.1)
        (by rw [fr _ (fun j' hj' => by simp; omega) (by simp)]; exact (hf j).2.2),
      fr _ (fun j' _ => by simp) (by simp)]
    exact gout_full P Set.univ i j _ _ _ (fun l _ => Set.mem_univ l) ht

end gadget

/-- **Theorem 7 of the cause note, hardness: gadget correctness.** For the coordinate
`G(p,q) = r ⊕ ((p ⊕ α) ∧ (q ⊕ β))` (every non-affine Boolean coordinate, by `nonaffine_form`), any other coordinate
`k`, and any CNF with nonempty clauses over variables below `n`, step `e` is an original Halpern–Pearl cause of the
observed token iff the CNF is satisfiable. -/
theorem hpCause_iff_sat (P : Par) (φ : CNF) (n : ℕ) (hn : ∀ cl ∈ φ, ∀ l ∈ cl, l.1 < n)
    (hne : ∀ cl ∈ φ, cl ≠ []) :
    HPCause (P.step φ) (obs φ) P.init (hist φ n) .e ↔ Sat φ := by
  have hrun : ∀ K : Set Lbl, run (P.step φ) K (hist φ n) P.init = S P φ n K φ.length := fun K => rfl
  have blk_ne_e : ∀ i, ∀ l ∈ blk φ i, l ≠ .e := by
    intro i l hl; obtain ⟨j, hj⟩ := mem_blk φ hl
    simp only [gad, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl|rfl <;> simp
  have congr1 : ∀ (K : Set Lbl) i s, run (P.step φ) (insert .e K) (blk φ i) s = run (P.step φ) K (blk φ i) s :=
    fun K i s => run_congr _ _ (fun l hl => by simp [blk_ne_e i l hl]) s
  have congr2 : ∀ (K : Set Lbl) i s, run (P.step φ) (K \ {.e}) (blk φ i) s = run (P.step φ) K (blk φ i) s :=
    fun K i s => run_congr _ _ (fun l hl => by simp [blk_ne_e i l hl]) s
  have psi_iff : ∀ (l : ℕ × Bool) (t : Bool), P.psi l t = !P.β ↔ t = l.2 := by
    intro l t; unfold Par.psi; split_ifs with h1 <;> simp [h1]
  -- the actual outcome
  have hlen : ∀ i < φ.length, 0 < (φ.getD i []).length := by
    intro i hi; rw [List.getD_eq_getElem _ _ hi]
    exact List.length_pos_iff.mpr (hne _ (List.getElem_mem hi))
  have full : ∀ i ≤ φ.length, S P φ n Set.univ i (.T i) = if i = 0 then true else P.r := by
    intro i
    induction i with
    | zero => intro _; simp [S_T0]
    | succ i ih =>
      intro hi
      rw [S_succ, blk_full P φ i (hlen i (by omega)) _ (S_fresh P φ n _ i).1 (by
        rw [ih (by omega)]; unfold Par.kap; split_ifs <;> simp)]
      simp
  have ostar : obs φ (run (P.step φ) Set.univ (hist φ n) P.init) = if φ.length = 0 then true else P.r := by
    simp only [obs, hrun]; exact full _ le_rfl
  constructor
  · -- HP ⇒ AC ⇒ SAT
    intro hp
    obtain ⟨K, hK⟩ := hp.actualCause
    simp only [obs, hrun] at hK
    let asg : ℕ → Bool := fun v => decide (Lbl.setx v ∈ K ∧ v < n)
    have hx1 : ∀ i v, S P φ n (insert .e K) i (.x v) = asg v := fun i v => by rw [S_x]; simp [asg]
    have hx2 : ∀ i v, S P φ n (K \ {.e}) i (.x v) = asg v := fun i v => by rw [S_x]; simp [asg]
    have key : ∀ i ≤ φ.length, S P φ n (insert .e K) i (.T i) ≠ S P φ n (K \ {.e}) i (.T i) →
        ∀ i' < i, ∃ l ∈ φ.getD i' [], asg l.1 = l.2 := by
      intro i
      induction i with
      | zero => intro _ _ i' hi'; omega
      | succ i ih =>
        intro hi hne' i' hi'
        rw [S_succ, S_succ, congr1, congr2] at hne'
        obtain ⟨⟨j, hj, -, hψ⟩, ht⟩ := blk_hard P φ K i _ _ (fun v => by rw [hx1, hx2])
          (S_fresh P φ n _ i).1 (S_fresh P φ n _ i).1
          (by rw [(S_fresh P φ n _ i).2, (S_fresh P φ n _ i).2]) hne'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | rfl
        · exact ih (by omega) ht i' hlt
        · refine ⟨lit φ i' j, ?_, ?_⟩
          · simp only [lit]; rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
          · rw [hx1, psi_iff] at hψ; exact hψ
    refine ⟨asg, fun cl hcl => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcl
    have := key φ.length le_rfl hK i hi
    rwa [List.getD_eq_getElem _ _ hi] at this
  · -- SAT ⇒ HP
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
    have hsetK : ∀ v, Lbl.setx v ∈ K ↔ asg v = true := by
      intro v; constructor
      · rintro (⟨v', hv', h1⟩ | ⟨i', h1⟩)
        · obtain rfl := Lbl.setx.inj hv'; exact h1
        · simp [gad] at h1
      · exact fun h1 => Or.inl ⟨v, rfl, h1⟩
    have inv : ∀ i ≤ φ.length, S P φ n (insert .e K) i (.T i) = (if i = 0 then true else P.r) ∧
        S P φ n (K \ {.e}) i (.T i) = (if i = 0 then false else !P.r) := by
      intro i
      induction i with
      | zero => intro _; simp [S_T0]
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
            P.psi (lit φ i (J i)) (S P φ n K' i (.x (lit φ i (J i)).1)) = !P.β := by
          intro K' hK'
          rw [psi_iff, S_x, hK', hsetK, ← hJsat]; simp [hlitn]
        rw [S_succ, S_succ, congr1, congr2,
          blk_sat P φ K i (J i) hJlt hall hnone _ (S_fresh P φ n _ i).1 (S_fresh P φ n _ i).2
            (hψ _ (fun v => by simp)),
          blk_sat P φ K i (J i) hJlt hall hnone _ (S_fresh P φ n _ i).1 (S_fresh P φ n _ i).2
            (hψ _ (fun v => by simp)), ih1, ih2]
        unfold Par.kap
        by_cases hi0 : i = 0
        · subst hi0; cases P.r <;> cases P.α <;> simp
        · simp only [hi0, ite_false]; cases P.r <;> cases P.α <;> simp
    refine ⟨K, ?_, ?_⟩
    · rw [ostar]; simp only [obs, hrun]; rw [(inv _ le_rfl).1]
    · rw [ostar]; simp only [obs, hrun]; rw [(inv _ le_rfl).2]
      split_ifs <;> simp

end DeletionEquivalence.Gadget7
