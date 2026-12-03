import DeletionEquivalence.Bubble
import DeletionEquivalence.AlgTime
import DeletionEquivalence.Instance
import DeletionEquivalence.Helpers

/-!
# Deletion-equivalence in polynomial time for W libraries (paper, Theorem "Polynomial algorithm", last paragraph)

BUBBLE as a program in the cost model (`bubbleT`), with each query answered by the cylinder algorithm on the target
`B(y, b)` written as the full assignments to the cells of `S_y ∪ S_b` that lie in it (`badT`).

* `bubbleT_val`, `bubbleT_cost`: for any query procedure that answers the queries correctly, BUBBLE decides
  `BubbleRev`, with at most `n` queries per level and `n` levels.
* `cover_badT`: the target is exact: its cylinders cover exactly `B(y, b)`.
* `delEq_time` (the main result): for duplicate-free `H₁`, a reordering `H₂`, steps of footprint `≤ k` that satisfy
  W, the program returns `true` iff `H₁ ≡_del H₂` (whole-state observation), at cost at most
  `n² (Q + cell)`, where `Q` is the cost of one query: building its target plus `reachT` with width `2k`.
* `delEq_time_poly`: `Q ≤ (n + 1) (N d + 1)^{2k} B'` for a constant `B'` of `d`, `k` and the charges, so the total is
  polynomial in `n` and `N` for fixed `k`, `d`: `≡_del` for W libraries is in P, in the cost model.
* `cor19_time`: Corollary 19 (Boolean two-cell steps) as the case `d = 2`, `k = 2`, where W holds by Lemma K.
-/

namespace DeletionEquivalence

open Classical Timed

variable {L S : Type*} (M : CostModel)

/-! ## BUBBLE over any query procedure -/

/-- The queries for `y` against the labels `bs` after it: all must answer "not reachable". -/
def queriesT (q : List L → L → L → Timed Bool) (y : L) : List L → List L → Timed Bool
  | _, [] => charge 0 true
  | u, b :: bs => bind (q u y b) fun r => bind (queriesT q y (u ++ [b]) bs) fun r' => charge 0 (r && r')

lemma queries_cons (σ : L → S → S) (s₀ : S) (u : List L) (y b : L) (bs : List L) :
    Queries σ s₀ u y (b :: bs) ↔ ¬ Reach σ s₀ u (badSwap (σ y) (σ b)) ∧ Queries σ s₀ (u ++ [b]) y bs := by
  constructor
  · intro h
    have h0 := h 0 (by simp)
    simp only [List.take_zero, List.append_nil, List.getElem_cons_zero] at h0
    refine ⟨h0, fun t ht => ?_⟩
    have := h (t + 1) (by simp; omega)
    simpa [List.take_succ_cons, List.append_assoc] using this
  · rintro ⟨h0, h⟩ t ht
    cases t with
    | zero => simpa using h0
    | succ t =>
      have := h t (by simp at ht; omega)
      simpa [List.take_succ_cons, List.append_assoc] using this

lemma queriesT_val (σ : L → S → S) (s₀ : S) (q : List L → L → L → Timed Bool)
    (hq : ∀ u y b, u.Nodup → (q u y b).val = decide (¬ Reach σ s₀ u (badSwap (σ y) (σ b)))) (y : L) :
    ∀ (bs u : List L), (u ++ bs).Nodup → ((queriesT q y u bs).val = true ↔ Queries σ s₀ u y bs) := by
  intro bs
  induction bs with
  | nil => intro u _; simp [queriesT, Queries]
  | cons b bs ih =>
    intro u hn
    rw [queries_cons]
    have hu : u.Nodup := List.Nodup.sublist (List.sublist_append_left u _) hn
    have hn' : (u ++ [b] ++ bs).Nodup := by simpa using hn
    simp only [queriesT, bind_val, charge_val, Bool.and_eq_true]
    rw [hq u y b hu, ih (u ++ [b]) hn', decide_eq_true_iff]

lemma queriesT_cost (q : List L → L → L → Timed Bool) (Q n : ℕ)
    (hQ : ∀ u y b, u.length ≤ n → (q u y b).cost ≤ Q) (y : L) :
    ∀ (bs u : List L), u.length + bs.length ≤ n → (queriesT q y u bs).cost ≤ bs.length * Q := by
  intro bs
  induction bs with
  | nil => intro u _; simp [queriesT]
  | cons b bs ih =>
    intro u hl
    simp only [List.length_cons] at hl
    simp only [queriesT, bind_cost, charge_cost, List.length_cons, add_zero]
    have := hQ u y b (by omega)
    have := ih (u ++ [b]) (by simp; omega)
    nlinarith

/-- BUBBLE: for the last label `y` of `H₂` (the head of `r`, which is `H₂` reversed), scan `H₁` for `y` (`|H₁|`
cell reads), ask the queries, and recurse. -/
noncomputable def bubbleT (q : List L → L → L → Timed Bool) : List L → List L → Timed Bool
  | H₁, [] => charge 0 (decide (H₁ = []))
  | H₁, y :: r =>
      if y ∈ H₁ then
        bind (charge (H₁.length * M.cell) ()) fun _ =>
        bind (queriesT q y (H₁.takeWhile (· ≠ y)) (H₁.dropWhile (· ≠ y)).tail) fun ok =>
          bif ok then bubbleT q (H₁.takeWhile (· ≠ y) ++ (H₁.dropWhile (· ≠ y)).tail) r else charge 0 false
      else charge (H₁.length * M.cell) false

lemma nodup_split (H₁ : List L) (y : L) (hy : y ∈ H₁) (hn : H₁.Nodup) :
    (H₁.takeWhile (· ≠ y) ++ (H₁.dropWhile (· ≠ y)).tail).Nodup := by
  have e := split_at_mem H₁ y hy
  rw [e] at hn
  have h1 : (H₁.takeWhile (· ≠ y) ++ y :: (H₁.dropWhile (· ≠ y)).tail).Perm
      (y :: (H₁.takeWhile (· ≠ y) ++ (H₁.dropWhile (· ≠ y)).tail)) := List.perm_middle
  exact (List.nodup_cons.mp (h1.nodup_iff.mp hn)).2

lemma length_split (H₁ : List L) (y : L) (hy : y ∈ H₁) :
    (H₁.takeWhile (· ≠ y)).length + (H₁.dropWhile (· ≠ y)).tail.length + 1 = H₁.length := by
  have e := split_at_mem H₁ y hy
  conv_rhs => rw [e]
  rw [List.length_append, List.length_cons]; omega

theorem bubbleT_val (σ : L → S → S) (s₀ : S) (q : List L → L → L → Timed Bool)
    (hq : ∀ u y b, u.Nodup → (q u y b).val = decide (¬ Reach σ s₀ u (badSwap (σ y) (σ b)))) :
    ∀ (r H₁ : List L), H₁.Nodup → ((bubbleT M q H₁ r).val = true ↔ BubbleRev σ s₀ H₁ r) := by
  intro r
  induction r with
  | nil => intro H₁ _; simp [bubbleT, BubbleRev]
  | cons y r ih =>
    intro H₁ hn
    simp only [BubbleRev]
    unfold bubbleT
    by_cases hy : y ∈ H₁
    · rw [if_pos hy]
      simp only [bind_val, charge_val]
      have hsplit := split_at_mem H₁ y hy
      have hn2 : (H₁.takeWhile (· ≠ y) ++ (H₁.dropWhile (· ≠ y)).tail).Nodup := nodup_split H₁ y hy hn
      have hqv := queriesT_val σ s₀ q hq y (H₁.dropWhile (· ≠ y)).tail (H₁.takeWhile (· ≠ y)) hn2
      cases hb : (queriesT q y (H₁.takeWhile (· ≠ y)) (H₁.dropWhile (· ≠ y)).tail).val with
      | false =>
        simp only [cond_false, charge_val, Bool.false_eq_true, false_iff]
        rw [hb] at hqv
        rintro ⟨_, hQ, _⟩; exact absurd (hqv.mpr hQ) (by simp)
      | true =>
        simp only [cond_true]
        rw [hb] at hqv
        rw [ih _ hn2]
        exact ⟨fun h => ⟨hy, hqv.mp rfl, h⟩, fun h => h.2.2⟩
    · rw [if_neg hy]; simp [hy]

theorem bubbleT_cost (q : List L → L → L → Timed Bool) (Q n : ℕ)
    (hQ : ∀ u y b, u.length ≤ n → (q u y b).cost ≤ Q) :
    ∀ (r H₁ : List L), H₁.length ≤ n → (bubbleT M q H₁ r).cost ≤ r.length * (H₁.length * (Q + M.cell)) := by
  intro r
  induction r with
  | nil => intro H₁ _; simp [bubbleT]
  | cons y r ih =>
    intro H₁ hH
    unfold bubbleT
    by_cases hy : y ∈ H₁
    · rw [if_pos hy]
      simp only [bind_cost, charge_cost, List.length_cons]
      have hl := length_split H₁ y hy
      have h1 := queriesT_cost q Q n hQ y (H₁.dropWhile (· ≠ y)).tail (H₁.takeWhile (· ≠ y)) (by omega)
      have h2 := ih (H₁.takeWhile (· ≠ y) ++ (H₁.dropWhile (· ≠ y)).tail) (by rw [List.length_append]; omega)
      simp only [List.length_append] at h2
      have h3 : (bif (queriesT q y (H₁.takeWhile (· ≠ y)) (H₁.dropWhile (· ≠ y)).tail).val then
          bubbleT M q (H₁.takeWhile (· ≠ y) ++ (H₁.dropWhile (· ≠ y)).tail) r else charge 0 false).cost ≤
          r.length * (H₁.length * (Q + M.cell)) := by
        cases (queriesT q y (H₁.takeWhile (· ≠ y)) (H₁.dropWhile (· ≠ y)).tail).val
        · simp
        · simp only [cond_true]
          refine le_trans h2 (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
      have h4 : (H₁.dropWhile (· ≠ y)).tail.length * Q ≤ H₁.length * Q := Nat.mul_le_mul_right _ (by omega)
      nlinarith
    · rw [if_neg hy]; simp only [charge_cost, List.length_cons]
      calc H₁.length * M.cell ≤ H₁.length * (Q + M.cell) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ (r.length + 1) * (H₁.length * (Q + M.cell)) := Nat.le_mul_of_pos_left _ (by omega)

/-! ## The queries, answered by the cylinder algorithm -/

variable {C D : Type*} [Fintype C] [Fintype D] [Nonempty D] [DecidableEq C]

/-- The cells a step reads and writes. -/
noncomputable def supp (σ : Σ k, Step C D k) : Finset C := Finset.univ.image σ.2.S

lemma card_supp (σ : Σ k, Step C D k) : (supp σ).card ≤ σ.1 :=
  le_trans Finset.card_image_le (by simp)

lemma LocalOn.comp {F G : (C → D) → (C → D)} {U : Finset C} (hF : LocalOn F U) (hG : LocalOn G U) :
    LocalOn (F ∘ G) U := by
  refine ⟨fun s c hc => ?_, fun s s' h c hc => ?_⟩
  · simp only [Function.comp]; rw [hF.1 _ c hc, hG.1 s c hc]
  · simp only [Function.comp]
    exact hF.2 _ _ (fun c' hc' => hG.2 s s' h c' hc') c hc

/-- `B(f, g)` depends only on the cells where both maps are local. -/
lemma badSwap_local {f g : (C → D) → (C → D)} {U : Finset C} (hf : LocalOn f U) (hg : LocalOn g U)
    (s s' : C → D) (h : ∀ c ∈ U, s c = s' c) : s ∈ badSwap f g ↔ s' ∈ badSwap f g := by
  have hP := LocalOn.comp hg hf
  have hQ := LocalOn.comp hf hg
  have key : ∀ t : C → D, g (f t) = f (g t) ↔ ∀ c ∈ U, g (f t) c = f (g t) c := by
    intro t
    refine ⟨fun e c _ => by rw [e], fun e => funext fun c => ?_⟩
    by_cases hc : c ∈ U
    · exact e c hc
    · have h1 := hP.1 t c hc; have h2 := hQ.1 t c hc
      simp only [Function.comp] at h1 h2; rw [h1, h2]
  simp only [badSwap, Set.mem_setOf_eq, not_iff_not]
  rw [key s, key s']
  refine forall₂_congr fun c hc => ?_
  have h1 := hP.2 s s' h c hc; have h2 := hQ.2 s s' h c hc
  simp only [Function.comp] at h1 h2
  rw [h1, h2]

/-- The target of a query: full assignments to `S_y ∪ S_b` inside `B(y, b)`. -/
noncomputable def badT (y b : Σ k, Step C D k) : Finset (Cy C D) :=
  Finset.univ.filter (fun π => dom π = supp y ∪ supp b ∧ ∃ s ∈ cyl π, s ∈ badSwap y.2.act b.2.act)

lemma act_local_supp (σ : Σ k, Step C D k) (U : Finset C) (hU : supp σ ⊆ U) : LocalOn σ.2.act U :=
  (Step.act_local σ.2).mono hU

/-- **The query target is exact.** -/
theorem cover_badT (y b : Σ k, Step C D k) : cover (badT y b) = badSwap y.2.act b.2.act := by
  have hy := act_local_supp y (supp y ∪ supp b) Finset.subset_union_left
  have hb := act_local_supp b (supp y ∪ supp b) Finset.subset_union_right
  ext s
  simp only [cover, badT, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
  constructor
  · rintro ⟨π, ⟨hd, s', hs', hB⟩, hs⟩
    refine (badSwap_local hy hb s s' (fun c hc => ?_)).mpr hB
    rw [← hd, mem_dom, Option.isSome_iff_exists] at hc
    obtain ⟨v, hv⟩ := hc
    rw [hs c v hv, hs' c v hv]
  · intro hB
    refine ⟨fun c => if c ∈ supp y ∪ supp b then some (s c) else none, ⟨?_, s, ?_, hB⟩, ?_⟩
    · ext c; simp [mem_dom]
    · intro c v hv; simp only at hv; split_ifs at hv <;> simp_all
    · intro c v hv; simp only at hv; split_ifs at hv <;> simp_all

lemma width_badT (y b : Σ k, Step C D k) (k : ℕ) (hy : y.1 ≤ k) (hb : b.1 ≤ k) :
    ∀ π ∈ badT y b, width π ≤ 2 * k := by
  intro π hπ
  simp only [badT, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
  unfold width; rw [hπ.1]
  have := Finset.card_union_le (supp y) (supp b)
  have := card_supp y; have := card_supp b
  omega

/-- The charge for building a target: each of the `≤ d^{2k}` assignments costs four step applications, a comparison
on `2k` cells, and one dictionary insertion. -/
def buildCost (M : CostModel) (d k : ℕ) : ℕ :=
  d ^ (2 * k) * (4 * (2 * k * M.cell + M.eval) + 2 * k * M.cell + M.dict)

/-- One query: build the target, run the cylinder algorithm with width `2k`, answer "not reachable". -/
noncomputable def queryT (stepOf : L → Σ k, Step C D k) (k : ℕ) (s₀ : C → D) (u : List L) (y b : L) :
    Timed Bool :=
  bind (charge (buildCost M (Fintype.card D) k) (badT (stepOf y) (stepOf b)).toList) fun T =>
    bind (reachT M (u.map stepOf) T (2 * k) s₀) fun r => charge 0 (!r)

/-- The bound on one query. -/
noncomputable def queryBound (M : CostModel) (C D : Type*) [Fintype C] [Fintype D] (n k : ℕ) : ℕ :=
  buildCost M (Fintype.card D) k + n * (Mw C D (2 * k) * stageBound M (Fintype.card D) k (2 * k)) +
    Mw C D (2 * k) * (2 * k * M.cell)

lemma queryT_val (stepOf : L → Σ k, Step C D k) (k : ℕ) (hk : ∀ l, (stepOf l).1 ≤ k)
    (hW : ∀ l, SatW (stepOf l).2.f) (s₀ : C → D) (u : List L) (hu : u.Nodup) (y b : L) :
    (queryT M stepOf k s₀ u y b).val =
      decide (¬ Reach (fun l => (stepOf l).2.act) s₀ u (badSwap (stepOf y).2.act (stepOf b).2.act)) := by
  simp only [queryT, bind_val, charge_val]
  have h := reachT_val M stepOf u hu (2 * k) (fun l _ => Helpers.satWs_of_satW (hW l) _)
    (badT (stepOf y) (stepOf b)).toList (Finset.nodup_toList _)
    (fun π hπ => width_badT _ _ k (hk y) (hk b) π (Finset.mem_toList.mp hπ)) s₀
  rw [Finset.toList_toFinset, cover_badT] at h
  cases hr : (reachT M (u.map stepOf) (badT (stepOf y) (stepOf b)).toList (2 * k) s₀).val
  · rw [hr] at h; simp only [Bool.not_false]
    rw [eq_comm, decide_eq_true_iff]; exact fun hR => absurd (h.mpr hR) (by simp)
  · rw [hr] at h; simp only [Bool.not_true]
    rw [eq_comm, decide_eq_false_iff_not, not_not]; exact h.mp rfl

lemma queryT_cost (stepOf : L → Σ k, Step C D k) (k : ℕ) (hk : ∀ l, (stepOf l).1 ≤ k) (s₀ : C → D) (n : ℕ)
    (u : List L) (hu : u.length ≤ n) (y b : L) :
    (queryT M stepOf k s₀ u y b).cost ≤ queryBound M C D n k := by
  simp only [queryT, bind_cost, charge_cost, charge_val, add_zero]
  have h := reachT_cost M stepOf u k (fun l _ => hk l) (2 * k) (badT (stepOf y) (stepOf b)).toList
    (Finset.nodup_toList _) (fun π hπ => width_badT _ _ k (hk y) (hk b) π (Finset.mem_toList.mp hπ)) s₀
  have h2 : u.length * (Mw C D (2 * k) * stageBound M (Fintype.card D) k (2 * k)) ≤
      n * (Mw C D (2 * k) * stageBound M (Fintype.card D) k (2 * k)) := Nat.mul_le_mul_right _ hu
  unfold queryBound; omega

/-- **`≡_del` for W libraries in polynomial time** (in the cost model). For a duplicate-free `H₁`, a reordering
`H₂` of it, and steps of footprint `≤ k` that satisfy W, BUBBLE with the cylinder queries answers `true` iff
`H₁ ≡_del H₂` under whole-state observation, at cost at most `n² (Q + cell)`, `Q = queryBound`. -/
theorem delEq_time (stepOf : L → Σ k, Step C D k) (k : ℕ) (hk : ∀ l, (stepOf l).1 ≤ k)
    (hW : ∀ l, SatW (stepOf l).2.f) (s₀ : C → D) (H₁ H₂ : List L) (hn : H₁.Nodup) (hp : H₁.Perm H₂) :
    ((bubbleT M (queryT M stepOf k s₀) H₁ H₂.reverse).val = true ↔
      DelEq (fun l => (stepOf l).2.act) id s₀ H₁ H₂) ∧
    (bubbleT M (queryT M stepOf k s₀) H₁ H₂.reverse).cost ≤
      H₁.length * (H₁.length * (queryBound M C D H₁.length k + M.cell)) := by
  constructor
  · rw [← bubble_iff (fun l => (stepOf l).2.act) s₀ H₂ H₁ hn hp]
    exact bubbleT_val M (fun l => (stepOf l).2.act) s₀ _
      (fun u y b hu => queryT_val M stepOf k hk hW s₀ u hu y b) H₂.reverse H₁ hn
  · have hlen : H₂.reverse.length = H₁.length := by rw [List.length_reverse, hp.length_eq]
    have := bubbleT_cost M (queryT M stepOf k s₀) (queryBound M C D H₁.length k) H₁.length
      (fun u y b hu => queryT_cost M stepOf k hk s₀ H₁.length u hu y b) H₂.reverse H₁ le_rfl
    rwa [hlen] at this


/-- **Polynomial form**: the cost of deciding `≡_del` is at most `(n + 1)^3 (N d + 1)^{2k} B'`, with `B'` depending
only on `d`, `k` and the charges. -/
theorem delEq_time_poly (stepOf : L → Σ k, Step C D k) (k : ℕ) (hk : ∀ l, (stepOf l).1 ≤ k)
    (s₀ : C → D) (H₁ H₂ : List L) (hp : H₁.Perm H₂) :
    (bubbleT M (queryT M stepOf k s₀) H₁ H₂.reverse).cost ≤
      (H₁.length + 1) ^ 3 * (Fintype.card C * Fintype.card D + 1) ^ (2 * k) *
        (buildCost M (Fintype.card D) k + stageBound M (Fintype.card D) k (2 * k) + 2 * k * M.cell + M.cell) := by
  have hlen : H₂.reverse.length = H₁.length := by rw [List.length_reverse, hp.length_eq]
  have h0 := bubbleT_cost M (queryT M stepOf k s₀) (queryBound M C D H₁.length k) H₁.length
    (fun u y b hu => queryT_cost M stepOf k hk s₀ H₁.length u hu y b) H₂.reverse H₁ le_rfl
  rw [hlen] at h0
  have hM := Mw_le (C := C) (D := D) (2 * k)
  set n := H₁.length
  set P := (Fintype.card C * Fintype.card D + 1) ^ (2 * k)
  set A := Mw C D (2 * k)
  set bc := buildCost M (Fintype.card D) k
  set SB := stageBound M (Fintype.card D) k (2 * k)
  set c2 := 2 * k * M.cell
  have hP : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
  have hq : queryBound M C D n k ≤ (n + 1) * P * (bc + SB + c2) := by
    rw [show queryBound M C D n k = bc + n * (A * SB) + A * c2 from rfl]
    have e1 : bc ≤ (n + 1) * P * bc := by
      calc bc = 1 * 1 * bc := by ring
        _ ≤ (n + 1) * P * bc := by gcongr <;> omega
    have e2 : n * (A * SB) ≤ (n + 1) * P * SB := by
      calc n * (A * SB) = n * A * SB := by ring
        _ ≤ (n + 1) * P * SB := by gcongr <;> omega
    have e3 : A * c2 ≤ (n + 1) * P * c2 := by
      calc A * c2 = 1 * A * c2 := by ring
        _ ≤ (n + 1) * P * c2 := by gcongr <;> omega
    have : (n + 1) * P * (bc + SB + c2) = (n + 1) * P * bc + (n + 1) * P * SB + (n + 1) * P * c2 := by ring
    omega
  calc _ ≤ n * (n * (queryBound M C D n k + M.cell)) := h0
    _ ≤ n * (n * ((n + 1) * P * (bc + SB + c2) + M.cell)) := by gcongr
    _ ≤ (n + 1) ^ 3 * P * (bc + SB + c2 + M.cell) := by
        have : M.cell ≤ (n + 1) * P * M.cell := by
          calc M.cell = 1 * 1 * M.cell := by ring
            _ ≤ (n + 1) * P * M.cell := by gcongr <;> omega
        calc n * (n * ((n + 1) * P * (bc + SB + c2) + M.cell))
            ≤ (n + 1) * ((n + 1) * ((n + 1) * P * (bc + SB + c2) + (n + 1) * P * M.cell)) := by gcongr <;> omega
          _ = (n + 1) ^ 3 * P * (bc + SB + c2 + M.cell) := by ring

/-- **Corollary 19** (Boolean two-cell steps): over a two-valued domain, every step on two cells satisfies W
(Lemma K), so BUBBLE with the cylinder queries decides `≡_del` at the cost bound of `delEq_time` with `k = 2`. -/
theorem cor19_time (hD : Fintype.card D = 2) (stepOf : L → Step C D 2) (s₀ : C → D) (H₁ H₂ : List L)
    (hn : H₁.Nodup) (hp : H₁.Perm H₂) :
    ((bubbleT M (queryT M (fun l => ⟨2, stepOf l⟩) 2 s₀) H₁ H₂.reverse).val = true ↔
      DelEq (fun l => (stepOf l).act) id s₀ H₁ H₂) ∧
    (bubbleT M (queryT M (fun l => ⟨2, stepOf l⟩) 2 s₀) H₁ H₂.reverse).cost ≤
      H₁.length * (H₁.length * (queryBound M C D H₁.length 2 + M.cell)) :=
  delEq_time M (fun l => ⟨2, stepOf l⟩) 2 (fun _ => le_rfl) (fun l => lemmaK hD (stepOf l).f) s₀ H₁ H₂ hn hp

end DeletionEquivalence
