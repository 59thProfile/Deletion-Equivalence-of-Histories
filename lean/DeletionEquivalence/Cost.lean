import Mathlib

/-!
# The cost model

Running times and complexity classes are stated in this file's model, not in Mathlib's Turing machines. The model is
a random-access machine whose primitive operations are listed, with their charges, in `CostModel`. A program is a Lean
term of type `Timed α`: a value together with the total charge of the primitives that produced it. Programs are built
from `charge` (one primitive, or a fixed batch of primitives, with its value), `bind` (sequencing) and `fold` (a loop
over a list); control flow itself is free.

## Assumptions (disclosed)

* **(M1) Cells.** A state is an array of cells, and a cylinder is a sparse list of `(cell, value)` entries kept in
  cell order. Reading, writing, copying or comparing one entry costs `cell`. So splitting a cylinder of width `w`
  along a footprint of size `k`, or lifting a local cylinder back, costs `(w + k) * cell`; testing whether a state lies
  in a cylinder of width `w` costs `w * cell`; comparing two whole states on `N` cells costs `N * cell`.
* **(M2) Local maps.** A step's local map `f : D^k → D^k` is given as a table of `d^k` rows. Evaluating `f` on one
  local point costs `eval`; applying a step to a state (read `k` cells, look up, write `k` cells) costs
  `2 k * cell + eval`.
* **(M3) Sets of cylinders.** A set of cylinders is a dictionary (for example a trie over the sparse entries);
  inserting one cylinder, with the duplicate check, costs `dict`. The paper's "standard dictionary operations" take
  `dict = O(w)`. Without any dictionary, a linear scan of a duplicate-free list of at most `M_w` cylinders gives
  `dict ≤ M_w * w * cell`, still polynomial.
* **(M4) Words.** Labels, indices and counters fit in a machine word; enumerating `Fin k → D` and `Fin k → Option D`
  in a fixed order costs nothing beyond the charges for what is done with each element.
* **(M6) Linear algebra.** For the span algorithms, a subspace is kept as a basis in coordinates of a fixed basis of
  an ambient space of dimension `A`. One field operation costs `field`. One stage of a span algorithm (apply the
  step's `A × A` precomposition matrix to at most `A` basis vectors, then Gaussian elimination on at most `2A`
  vectors of length `A`) is charged `3 A³ field`, and evaluating a basis at the start state `A² field`. These are the
  textbook operation counts; Gaussian elimination itself is not verified here, only that every subspace stays inside
  the ambient space, so that "at most `A` basis vectors" is true.
* **(M5) Instance size.** The size of an instance is the number of cells `N` plus the number of step occurrences `n`
  (each step stored as `k` cell indices and a table of `d^k` rows). For fixed `k` and `d` this is linear in `N + n`.
  Reductions are charged one unit per output symbol (cell, label or table row) they write.

What the model leaves out: bit complexity of numbers, memory use, and any check that a program "really" performs only
the charged primitives. That last binding is by reading: inside every program in this development, each primitive is
wrapped in `charge`, and every loop is a `fold`. All results hold for every choice of the charges.

The complexity-class statements (`coNP` membership, `coNP`-hardness, `XP`, parameterized reductions) are phrased in
this model: a certificate checker or reduction whose cost and output size are bounded by an explicit polynomial in the
instance size. They are not theorems about Turing machines.
-/

namespace DeletionEquivalence

/-- **The cost model**: the charge for each primitive operation (see the assumptions above). -/
structure CostModel where
  /-- (M1) read, write, copy or compare one cell entry -/
  cell : ℕ
  /-- (M2) evaluate a local map on one local point -/
  eval : ℕ
  /-- (M3) insert one cylinder into a dictionary of cylinders, with the duplicate check -/
  dict : ℕ
  /-- (M6) one field operation -/
  field : ℕ

/-- A value together with the total charge of the primitives that produced it. -/
structure Timed (α : Type*) where
  val : α
  cost : ℕ

namespace Timed

variable {α β : Type*}

/-- One primitive (or a fixed batch of primitives) with charge `c` and result `a`. -/
def charge (c : ℕ) (a : α) : Timed α := ⟨a, c⟩

/-- Sequencing: run `m`, then `f` on its result. -/
def bind (m : Timed α) (f : α → Timed β) : Timed β := ⟨(f m.val).val, m.cost + (f m.val).cost⟩

/-- A loop over a list, threading an accumulator. -/
def fold (f : β → α → Timed β) : List α → β → Timed β
  | [], b => ⟨b, 0⟩
  | a :: as, b => bind (f b a) (fold f as)

@[simp] lemma charge_val (c : ℕ) (a : α) : (charge c a).val = a := rfl
@[simp] lemma charge_cost (c : ℕ) (a : α) : (charge c a).cost = c := rfl
@[simp] lemma bind_val (m : Timed α) (f : α → Timed β) : (bind m f).val = (f m.val).val := rfl
@[simp] lemma bind_cost (m : Timed α) (f : α → Timed β) : (bind m f).cost = m.cost + (f m.val).cost := rfl

lemma fold_val (f : β → α → Timed β) (as : List α) (b : β) :
    (fold f as b).val = as.foldl (fun b a => (f b a).val) b := by
  induction as generalizing b with
  | nil => rfl
  | cons a as ih => simp only [fold, bind_val, List.foldl_cons]; exact ih _

/-- The cost of a loop is at most the number of rounds times a per-round bound, for any invariant `P` of the
accumulator that the per-round bound may assume. -/
lemma fold_cost_le (f : β → α → Timed β) (P : β → Prop) (B : ℕ) (as : List α)
    (hP : ∀ b a, a ∈ as → P b → P (f b a).val) (hB : ∀ b a, a ∈ as → P b → (f b a).cost ≤ B) (b : β) (hb : P b) :
    (fold f as b).cost ≤ as.length * B := by
  induction as generalizing b with
  | nil => simp [fold]
  | cons a as ih =>
    simp only [fold, bind_cost, List.length_cons]
    have h1 := hB b a (by simp) hb
    have h2 := ih (fun b' a' ha' => hP b' a' (by simp [ha'])) (fun b' a' ha' => hB b' a' (by simp [ha']))
      _ (hP b a (by simp) hb)
    nlinarith

/-- An invariant of the accumulator survives a loop. -/
lemma fold_inv (f : β → α → Timed β) (P : β → Prop) (as : List α)
    (hP : ∀ b a, a ∈ as → P b → P (f b a).val) (b : β) (hb : P b) : P (fold f as b).val := by
  induction as generalizing b with
  | nil => exact hb
  | cons a as ih =>
    simp only [fold, bind_val]
    exact ih (fun b' a' ha' => hP b' a' (by simp [ha'])) _ (hP b a (by simp) hb)

end Timed

end DeletionEquivalence
