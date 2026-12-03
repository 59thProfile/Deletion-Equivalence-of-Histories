import DeletionEquivalence.Bubble

/-!
# Theorem 8, the query count

Paper, Theorem "Bubble lift": BUBBLE makes at most `n(n-1)/2` reachability queries, `n = |Λ|`. `BubbleRev` (in
`Bubble.lean`) asks, at each level of the recursion, one query `Reach(s₀, u b₁ ⋯ b_{t-1}, B(y, b_t))` for each label
`b_t` that follows `y` in `H₁` (`Queries`), then recurses on `H₁` without `y`. `bubbleQueries H₁ H₂` counts those
queries when every one is asked (the worst case: an implementation that stops at the first query that fires asks
fewer), and `bubble_queries_le` bounds it by `n(n-1)/2` for every `H₁` of length `n` and every `H₂`.
-/

namespace DeletionEquivalence

variable {L : Type*} [DecidableEq L]

/-- The number of queries BUBBLE asks on `(H₁, reverse of H₂)` when it asks all of them: `|bs|` for the label `y`
removed at this level, plus the count of the recursive call; a level whose `y` is not in `H₁` rejects and asks none. -/
def bubbleQueriesRev : List L → List L → ℕ
  | _, [] => 0
  | H₁, y :: r =>
      if y ∈ H₁ then
        (H₁.dropWhile (· ≠ y)).tail.length + bubbleQueriesRev (H₁.takeWhile (· ≠ y) ++ (H₁.dropWhile (· ≠ y)).tail) r
      else 0

/-- The number of queries of BUBBLE on `(H₁, H₂)`. -/
def bubbleQueries (H₁ H₂ : List L) : ℕ := bubbleQueriesRev H₁ H₂.reverse

lemma split_length (H : List L) (y : L) (hy : y ∈ H) :
    (H.takeWhile (· ≠ y) ++ (H.dropWhile (· ≠ y)).tail).length + 1 = H.length := by
  have e := congrArg List.length (split_at_mem H y hy)
  simp only [List.length_append, List.length_cons] at e ⊢
  omega

lemma bubbleQueriesRev_le : ∀ (r H₁ : List L), 2 * bubbleQueriesRev H₁ r ≤ H₁.length * (H₁.length - 1) := by
  intro r
  induction r with
  | nil => intro H₁; simp [bubbleQueriesRev]
  | cons y r ih =>
    intro H₁
    simp only [bubbleQueriesRev]
    split_ifs with hy
    · set H' := H₁.takeWhile (· ≠ y) ++ (H₁.dropWhile (· ≠ y)).tail
      have hlen : H'.length + 1 = H₁.length := split_length H₁ y hy
      have hbs : (H₁.dropWhile (· ≠ y)).tail.length ≤ H'.length := by simp [H']
      have h := ih H'
      have : H₁.length * (H₁.length - 1) = (H'.length + 1) * H'.length := by
        rw [← hlen]; simp
      rw [this]
      have : H'.length * (H'.length - 1) + 2 * H'.length ≤ (H'.length + 1) * H'.length := by
        rcases H'.length with _ | m
        · simp
        · simp only [Nat.add_sub_cancel]; nlinarith
      omega
    · simp

/-- **Theorem 8, the query count.** BUBBLE asks at most `n(n-1)/2` reachability queries, `n = |H₁|`, whatever
`H₂` is. -/
theorem bubble_queries_le (H₁ H₂ : List L) : bubbleQueries H₁ H₂ ≤ H₁.length * (H₁.length - 1) / 2 := by
  rw [Nat.le_div_iff_mul_le (by norm_num), mul_comm]
  exact bubbleQueriesRev_le H₂.reverse H₁

end DeletionEquivalence
