import DeletionEquivalence.Budget
import DeletionEquivalence.AlgTime

/-!
# Membership in coNP, the XP algorithm for a budget, and local steps

All in the cost model of `Cost.lean`.

* `checkT`: given a kept set `K`, run both histories and compare the final states. `delEq_coNP`: two histories are
  *not* deletion-equivalent iff some kept set `K` of at most `n` labels makes `checkT` answer `false`, and `checkT`
  costs at most `n (cell + 2 k cell + eval) + N cell`. This is membership of `≡_del` in coNP for steps of footprint
  `≤ k` (paper, introduction: "in coNP whenever steps can be evaluated in polynomial time").
* `budgetT`: try every deletion set of at most `b` labels of the histories. `budgetT_val` and `budgetT_cost`: it
  decides `≡_del` within budget `b`, at cost at most `(n + 1)^b (n (cell + 2 k cell + eval) + N cell)`: the problem
  is in XP for the parameter `b` (paper, Theorem "Bounded deletion": the `O(n^b)` remark).
* `LocalOn g U`: the map `g` changes only cells of `U` and its values there depend only on `U`.
  `step_of_local`: such a map is the action of a `Step` with footprint `|U|`, so the hardness gadgets, once their
  steps are shown local, are instances of the step model these algorithms take. `delEq_restrict`: when every step is
  local inside `U`, whole-state observation and observation of `U` alone give the same relation, so an instance
  needs only the cells of `U`.
-/

namespace DeletionEquivalence

open Classical Timed

variable {C D L : Type*} (M : CostModel)

/-- Run the kept labels of a history: each label costs a membership test (`cell`) and, if kept, one step
application (`2 k cell + eval`, (M2)). -/
noncomputable def runT (k : ℕ) (act : L → (C → D) → (C → D)) (K : Set L) (h : List L) (s : C → D) :
    Timed (C → D) :=
  fold (fun s l => if l ∈ K then charge (M.cell + (2 * k * M.cell + M.eval)) (act l s) else charge M.cell s) h s

lemma runT_val (k : ℕ) (act : L → (C → D) → (C → D)) (K : Set L) (h : List L) (s : C → D) :
    (runT M k act K h s).val = run act K h s := by
  unfold runT
  rw [fold_val]
  induction h generalizing s with
  | nil => rfl
  | cons l h ih =>
    simp only [List.foldl_cons, run_cons]
    by_cases hl : l ∈ K
    · rw [if_pos hl, if_pos hl]; exact ih _
    · rw [if_neg hl, if_neg hl]; exact ih _

lemma runT_cost (k : ℕ) (act : L → (C → D) → (C → D)) (K : Set L) (h : List L) (s : C → D) :
    (runT M k act K h s).cost ≤ h.length * (M.cell + (2 * k * M.cell + M.eval)) := by
  unfold runT
  refine fold_cost_le _ (fun _ => True) _ h (fun _ _ _ _ => trivial) (fun s l _ _ => ?_) s trivial
  by_cases hl : l ∈ K
  · rw [if_pos hl]; simp
  · rw [if_neg hl]; simp

variable [Fintype C]

/-- The certificate check: run both histories under `K`, compare the final states on all `N` cells. -/
noncomputable def checkT (k : ℕ) (act : L → (C → D) → (C → D)) (s₀ : C → D) (h₁ h₂ : List L) (K : Set L) :
    Timed Bool :=
  bind (runT M k act K h₁ s₀) fun a => bind (runT M k act K h₂ s₀) fun b =>
    charge (Fintype.card C * M.cell) (decide (a = b))

lemma checkT_val (k : ℕ) (act : L → (C → D) → (C → D)) (s₀ : C → D) (h₁ h₂ : List L) (K : Set L) :
    (checkT M k act s₀ h₁ h₂ K).val = decide (run act K h₁ s₀ = run act K h₂ s₀) := by
  simp [checkT, runT_val]

lemma checkT_cost (k : ℕ) (act : L → (C → D) → (C → D)) (s₀ : C → D) (h₁ h₂ : List L) (K : Set L) :
    (checkT M k act s₀ h₁ h₂ K).cost ≤
      (h₁.length + h₂.length) * (M.cell + (2 * k * M.cell + M.eval)) + Fintype.card C * M.cell := by
  simp only [checkT, bind_cost, charge_cost]
  have := runT_cost M k act K h₁ s₀
  have := runT_cost M k act K h₂ s₀
  nlinarith

/-- Restricting a kept set to the labels of the histories changes neither run. -/
lemma run_restrict (act : L → (C → D) → (C → D)) (K : Set L) (h₁ h₂ : List L) (s : C → D) (h : List L)
    (hh : ∀ l ∈ h, l ∈ h₁ ∨ l ∈ h₂) :
    run act {l | l ∈ K ∧ (l ∈ h₁ ∨ l ∈ h₂)} h s = run act K h s :=
  run_congr act h (fun l hl => by rcases hh l hl with h | h <;> simp [h] <;> tauto) s

/-- **Membership in coNP** (in the cost model): non-equivalence has a certificate, a kept set of at most `n` labels
of the histories, which `checkT` verifies within `n (cell + 2 k cell + eval) + N cell`. Here `act` may be any
deterministic steps; the cost assumes each step is a footprint-`≤ k` step evaluated as in (M2). -/
theorem delEq_coNP [DecidableEq L] (k : ℕ) (act : L → (C → D) → (C → D)) (s₀ : C → D) (h₁ h₂ : List L) :
    (¬ DelEq act id s₀ h₁ h₂ ↔
      ∃ K : Finset L, K ⊆ (h₁ ++ h₂).toFinset ∧ (checkT M k act s₀ h₁ h₂ (K : Set L)).val = false) ∧
    (∀ K : Set L, (checkT M k act s₀ h₁ h₂ K).cost ≤
      (h₁.length + h₂.length) * (M.cell + (2 * k * M.cell + M.eval)) + Fintype.card C * M.cell) := by
  refine ⟨⟨fun hne => ?_, fun ⟨K, _, hK⟩ hdel => ?_⟩, fun K => checkT_cost M k act s₀ h₁ h₂ K⟩
  · simp only [DelEq, not_forall, id] at hne
    obtain ⟨K, hK⟩ := hne
    refine ⟨(h₁ ++ h₂).toFinset.filter (· ∈ K), Finset.filter_subset _ _, ?_⟩
    rw [checkT_val, decide_eq_false_iff_not]
    have e : ((((h₁ ++ h₂).toFinset.filter (· ∈ K)) : Finset L) : Set L) = {l | l ∈ K ∧ (l ∈ h₁ ∨ l ∈ h₂)} := by
      ext l; simp [and_comm]
    rw [e, run_restrict act K h₁ h₂ s₀ h₁ (fun l hl => Or.inl hl),
      run_restrict act K h₁ h₂ s₀ h₂ (fun l hl => Or.inr hl)]
    exact hK
  · rw [checkT_val, decide_eq_false_iff_not] at hK
    exact hK (hdel K)

/-! ## A deletion budget: the XP algorithm -/

/-- All deletion sets of at most `b` labels of the histories. -/
noncomputable def delSets [DecidableEq L] (h₁ h₂ : List L) (b : ℕ) : Finset (Finset L) :=
  (h₁ ++ h₂).toFinset.powerset.filter (fun Dl => Dl.card ≤ b)

/-- Try every deletion set of at most `b` labels. -/
noncomputable def budgetT [DecidableEq L] (k : ℕ) (act : L → (C → D) → (C → D)) (s₀ : C → D) (h₁ h₂ : List L)
    (b : ℕ) : Timed Bool :=
  fold (fun ok Dl => bind (checkT M k act s₀ h₁ h₂ {l | l ∉ Dl}) fun r => charge 0 (ok && r))
    (delSets h₁ h₂ b).toList true

lemma budgetT_val [DecidableEq L] (k : ℕ) (act : L → (C → D) → (C → D)) (s₀ : C → D) (h₁ h₂ : List L) (b : ℕ) :
    (budgetT M k act s₀ h₁ h₂ b).val = true ↔ Budget.DelEqB act id s₀ h₁ h₂ b := by
  unfold budgetT
  rw [fold_val]
  simp only [bind_val, charge_val, checkT_val]
  rw [foldl_and (fun Dl => decide (run act {l | l ∉ Dl} h₁ s₀ = run act {l | l ∉ Dl} h₂ s₀)), Bool.true_and,
    List.all_eq_true]
  simp only [Finset.mem_toList, delSets, Finset.mem_filter, Finset.mem_powerset, decide_eq_true_eq]
  constructor
  · intro h Dl hc
    have e : ∀ h' : List L, (∀ l ∈ h', l ∈ h₁ ∨ l ∈ h₂) →
        run act {l | l ∉ Dl.filter (· ∈ (h₁ ++ h₂).toFinset)} h' s₀ = run act {l | l ∉ Dl} h' s₀ := by
      intro h' hh'
      exact run_congr act h' (fun l hl => by
        rcases hh' l hl with h | h <;> simp [h]) s₀
    have := h (Dl.filter (· ∈ (h₁ ++ h₂).toFinset))
      ⟨fun x hx => (Finset.mem_filter.mp hx).2,
        le_trans (Finset.card_filter_le _ _) hc⟩
    rw [e h₁ (fun l hl => Or.inl hl), e h₂ (fun l hl => Or.inr hl)] at this
    exact this
  · intro h Dl ⟨_, hc⟩
    exact h Dl hc

/-- `Σ_{j ≤ b} C(m, j) ≤ (m + 1)^b`. -/
lemma sum_choose_le (m b : ℕ) : ∑ j ∈ Finset.range (b + 1), m.choose j ≤ (m + 1) ^ b := by
  rw [add_pow]
  refine Finset.sum_le_sum (fun j hj => ?_)
  have hjb : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  calc m.choose j ≤ m ^ j := Nat.choose_le_pow _ _
    _ ≤ m ^ j * 1 ^ (b - j) * b.choose j := by
        rw [one_pow, mul_one]; exact Nat.le_mul_of_pos_right _ (Nat.choose_pos hjb)

lemma card_delSets_le [DecidableEq L] (h₁ h₂ : List L) (b : ℕ) :
    (delSets h₁ h₂ b).card ≤ (h₁.length + h₂.length + 1) ^ b := by
  set U := (h₁ ++ h₂).toFinset
  have hU : U.card ≤ h₁.length + h₂.length := by
    have := List.toFinset_card_le (h₁ ++ h₂); rw [List.length_append] at this; exact this
  have : delSets h₁ h₂ b = (Finset.range (b + 1)).biUnion (fun j => U.powersetCard j) := by
    ext Dl
    simp only [delSets, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_powersetCard, U]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨Dl.card, by omega, h1, rfl⟩
    · rintro ⟨j, hj, h1, rfl⟩; exact ⟨h1, by omega⟩
  rw [this]
  calc _ ≤ ∑ j ∈ Finset.range (b + 1), (U.powersetCard j).card := Finset.card_biUnion_le
    _ = ∑ j ∈ Finset.range (b + 1), U.card.choose j := by simp [Finset.card_powersetCard]
    _ ≤ (U.card + 1) ^ b := sum_choose_le _ _
    _ ≤ _ := Nat.pow_le_pow_left (by omega) _

/-- **XP for the budget** (in the cost model): `budgetT` decides `≡_del` within budget `b` at cost at most
`(n + 1)^b` certificate checks. -/
theorem budgetT_cost [DecidableEq L] (k : ℕ) (act : L → (C → D) → (C → D)) (s₀ : C → D) (h₁ h₂ : List L)
    (b : ℕ) :
    (budgetT M k act s₀ h₁ h₂ b).cost ≤ (h₁.length + h₂.length + 1) ^ b *
      ((h₁.length + h₂.length) * (M.cell + (2 * k * M.cell + M.eval)) + Fintype.card C * M.cell) := by
  unfold budgetT
  have h := fold_cost_le (fun ok Dl => bind (checkT M k act s₀ h₁ h₂ {l | l ∉ Dl}) fun r => charge 0 (ok && r))
    (fun _ => True) ((h₁.length + h₂.length) * (M.cell + (2 * k * M.cell + M.eval)) + Fintype.card C * M.cell)
    (delSets h₁ h₂ b).toList (fun _ _ _ _ => trivial)
    (fun _ Dl _ _ => by simp only [bind_cost, charge_cost, add_zero]; exact checkT_cost M k act s₀ h₁ h₂ _)
    true trivial
  rw [Finset.length_toList] at h
  exact le_trans h (Nat.mul_le_mul_right _ (card_delSets_le h₁ h₂ b))

/-! ## Local steps -/

/-- `g` changes only cells of `U`, and its values on `U` depend only on `U`. -/
def LocalOn (g : (C → D) → (C → D)) (U : Finset C) : Prop :=
  (∀ s c, c ∉ U → g s c = s c) ∧ (∀ s s', (∀ c ∈ U, s c = s' c) → ∀ c ∈ U, g s c = g s' c)

/-- **A local map is a step**: if `g` is local on `U`, it is the action of a step with footprint `|U|`. -/
theorem step_of_local [DecidableEq C] [Nonempty D] (g : (C → D) → (C → D)) (U : Finset C) (hg : LocalOn g U) :
    ∃ σ : Step C D U.card, σ.act = g := by
  let e := U.equivFin
  let S : Fin U.card → C := fun j => (e.symm j).1
  have hS : Function.Injective S := fun i j h => e.symm.injective (Subtype.ext h)
  let ext : (Fin U.card → D) → (C → D) := fun x c => if hc : c ∈ U then x (e ⟨c, hc⟩) else Classical.arbitrary D
  refine ⟨⟨S, hS, fun x j => g (ext x) (S j)⟩, ?_⟩
  funext s c
  by_cases hc : c ∈ U
  · have hj : S (e ⟨c, hc⟩) = c := by simp [S]
    rw [← hj, Step.act_S]
    simp only [Function.comp]
    apply hg.2
    · intro c' hc'
      simp only [ext, hc', dite_true]
      simp [S]
    · exact (e.symm (e ⟨c, hc⟩)).2
  · rw [Step.act_out _ _ _ (fun j hj => hc (by rw [← hj]; exact (e.symm j).2)), hg.1 s c hc]

/-- Runs of local steps leave cells outside `U` alone. -/
lemma run_out (act : L → (C → D) → (C → D)) (U : Finset C) (hloc : ∀ l, ∀ s c, c ∉ U → act l s c = s c)
    (K : Set L) (h : List L) (s : C → D) (c : C) (hc : c ∉ U) : run act K h s c = s c := by
  induction h generalizing s with
  | nil => rfl
  | cons l h ih =>
    simp only [run_cons]
    rw [ih]
    split_ifs
    · exact hloc l s c hc
    · rfl

/-- **Only the cells of `U` matter**: for steps that change only cells of `U`, whole-state observation and
observation of `U` give the same relation. -/
theorem delEq_restrict (act : L → (C → D) → (C → D)) (U : Finset C)
    (hloc : ∀ l, ∀ s c, c ∉ U → act l s c = s c) (s₀ : C → D) (h₁ h₂ : List L) :
    DelEq act id s₀ h₁ h₂ ↔ DelEq act (fun s (c : U) => s c) s₀ h₁ h₂ := by
  constructor
  · intro h K; have := h K; simp only [id] at this; rw [this]
  · intro h K
    funext c
    by_cases hc : c ∈ U
    · exact congrFun (h K) ⟨c, hc⟩
    · simp only [id]; rw [run_out act U hloc K h₁ s₀ c hc, run_out act U hloc K h₂ s₀ c hc]

end DeletionEquivalence
