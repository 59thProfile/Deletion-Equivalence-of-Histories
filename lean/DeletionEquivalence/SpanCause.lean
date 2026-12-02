import DeletionEquivalence.Span
import DeletionEquivalence.CondPass

/-!
# P sides of the cause note's Theorems 7 and 8: the one-hot span pipeline

Notes, `CAUSE-NOTE.md` §2 (Theorem 1's pipeline), Theorem 8 (P side) and Theorem 7 (tractability).

The pipeline: regress the target set of pairs along `v` in the lockstep pair system (skip or apply), pull it back
through `x ↦ (σ_e x, x)` (apply `e` on copy A, then restrict to the diagonal), regress along `u` in the single system,
and test `s₀`. With sets represented by GF(2) subspaces (`Rep`), every stage is exact for *any* steps
(`actualCause_iff_span`, `hpCause_iff_span`). The class of steps matters only for size: if every step is *one-hot
affine* (each value indicator `[f(x)_c = v]` lies in `L = span{1, [x_c = v]}`), every subspace the pipeline builds lies
in `L²`, whose dimension is at most `(|C|·|D| + 1)²` (`(2|C|·|D| + 1)²` on pairs). Unary coordinates (any domain, any
footprint), XOR-form coordinates and GF(2)-affine coordinates are one-hot affine.

What is *not* formalized here: running time. The theorems bound the dimension of every space the pipeline works in
and prove its answer exact; that a basis can be maintained in polynomial time is the usual linear-algebra argument
and is not stated in Lean.
-/

namespace DeletionEquivalence

open Classical

variable {S L O : Type*}

/-! ## The lockstep reduction for any target set of pairs -/

/-- The lockstep reduction of `actualCause_iff_pair`, for an arbitrary set `T` of (kept-`e`, deleted-`e`) outcome
pairs. -/
theorem pair_reduction (σ : L → S → S) (s₀ : S) (u v : List L) (e : L) (hn : (u ++ e :: v).Nodup)
    (T : Set (S × S)) :
    (∃ K : Set L, (run σ (insert e K) (u ++ e :: v) s₀, run σ (K \ {e}) (u ++ e :: v) s₀) ∈ T) ↔
      ∃ K : Set L, Reach (pairStep σ) (σ e (run σ K u s₀), run σ K u s₀) v T := by
  have heu : e ∉ u := fun h => by
    have := List.disjoint_of_nodup_append hn h; simp at this
  have hev : e ∉ v := fun h => by
    have := (List.nodup_append.mp hn).2.1; simp_all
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

/-- The original-HP target: copy A shows the actual outcome `o`, copy B does not. -/
def DiffHP (obs : S → O) (o : O) : Set (S × S) := {p | obs p.1 = o ∧ obs p.2 ≠ o}

/-- Lockstep reduction for original HP (`CAUSE-NOTE.md` Theorem 7, tractability). -/
theorem hpCause_iff_pair (σ : L → S → S) (obs : S → O) (s₀ : S) (u v : List L) (e : L)
    (hn : (u ++ e :: v).Nodup) :
    HPCause σ obs s₀ (u ++ e :: v) e ↔
      ∃ K : Set L, Reach (pairStep σ) (σ e (run σ K u s₀), run σ K u s₀) v
        (DiffHP obs (obs (run σ Set.univ (u ++ e :: v) s₀))) := by
  unfold HPCause
  exact pair_reduction σ s₀ u v e hn (DiffHP obs (obs (run σ Set.univ (u ++ e :: v) s₀)))

/-! ## The pipeline is exact for any steps -/

/-- Apply `e` on copy A, keep copy B: the pull-back through `σ_e × id` composed with the diagonal. -/
def diag (σ : L → S → S) (e : L) : S → S × S := fun x => (σ e x, x)

/-- The subspace the pipeline ends with: regress `W` along `v` in the pair system, pull back through `diag`,
regress along `u`. -/
noncomputable def causeSpan (σ : L → S → S) (u v : List L) (e : L)
    (W : Submodule (ZMod 2) (S × S → ZMod 2)) : Submodule (ZMod 2) (S → ZMod 2) :=
  spanAlg σ u ((spanAlg (pairStep σ) v W).map (pre (diag σ e)).toLinearMap)

theorem pair_target_span (σ : L → S → S) (s₀ : S) (u v : List L) (e : L) (hn : (u ++ e :: v).Nodup)
    (W : Submodule (ZMod 2) (S × S → ZMod 2)) :
    (∃ K : Set L, Reach (pairStep σ) (σ e (run σ K u s₀), run σ K u s₀) v (Rep W)) ↔
      s₀ ∈ Rep (causeSpan σ u v e W) := by
  have hu : u.Nodup := (List.nodup_append.mp hn).1
  have hv : v.Nodup := (List.nodup_cons.mp (List.nodup_append.mp hn).2.1).2
  unfold causeSpan
  rw [← span_exact σ u hu, rep_map, ← span_exact (pairStep σ) v hv]
  exact Iff.rfl

/-- **The pipeline decides actual cause exactly**, for any steps, given a subspace representing `Diff`. -/
theorem actualCause_iff_span (σ : L → S → S) (obs : S → O) (s₀ : S) (u v : List L) (e : L)
    (hn : (u ++ e :: v).Nodup) (W : Submodule (ZMod 2) (S × S → ZMod 2)) (hW : Rep W = Diff obs) :
    ActualCause σ obs s₀ (u ++ e :: v) e ↔ s₀ ∈ Rep (causeSpan σ u v e W) := by
  rw [actualCause_iff_pair σ obs s₀ u v e hn, ← hW]
  exact pair_target_span σ s₀ u v e hn W

/-- **The pipeline decides original-HP cause exactly**, for any steps, given a subspace representing `DiffHP`
at the actual outcome. -/
theorem hpCause_iff_span (σ : L → S → S) (obs : S → O) (s₀ : S) (u v : List L) (e : L)
    (hn : (u ++ e :: v).Nodup) (W : Submodule (ZMod 2) (S × S → ZMod 2))
    (hW : Rep W = DiffHP obs (obs (run σ Set.univ (u ++ e :: v) s₀))) :
    HPCause σ obs s₀ (u ++ e :: v) e ↔ s₀ ∈ Rep (causeSpan σ u v e W) := by
  rw [hpCause_iff_pair σ obs s₀ u v e hn, ← hW]
  exact pair_target_span σ s₀ u v e hn W

lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

lemma zmod2_mul_eq_one {a b : ZMod 2} (h : a * b = 1) : b = 1 := by
  revert a b; decide

lemma rep_span_singleton {T : Type*} (g : T → ZMod 2) :
    Rep (Submodule.span (ZMod 2) {g}) = {t | g t = 1} := by
  ext t
  simp only [Rep, Set.mem_ofPred_eq, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, h⟩
    exact zmod2_mul_eq_one (a := a) (by simpa using h)
  · intro h
    exact ⟨g, ⟨1, one_smul _ _⟩, h⟩

/-! ## One-hot indicators -/

section OneHot

variable {C D : Type*} [Fintype C] [Fintype D]

/-- The one-hot bit `[x_c = v]`. -/
noncomputable def ind (c : C) (v : D) : (C → D) → ZMod 2 := fun s => if s c = v then 1 else 0

variable (C D) in
/-- `1` and the one-hot bits, as a finite set of generators. -/
noncomputable def gens1 : Finset ((C → D) → ZMod 2) :=
  insert 1 (Finset.univ.image (fun cv : C × D => ind cv.1 cv.2))

variable (C D) in
/-- `1` and the one-hot bits of both copies. -/
noncomputable def gens2 : Finset ((C → D) × (C → D) → ZMod 2) :=
  insert 1 (Finset.univ.image (fun cv : C × D => fun p : (C → D) × (C → D) => ind cv.1 cv.2 p.1) ∪
    Finset.univ.image (fun cv : C × D => fun p : (C → D) × (C → D) => ind cv.1 cv.2 p.2))

variable (C D) in
/-- `L = span{1, [x_c = v]}`: one-hot polynomials of degree at most 1. -/
noncomputable def L1 : Submodule (ZMod 2) ((C → D) → ZMod 2) := Submodule.span (ZMod 2) (gens1 C D : Set _)

variable (C D) in
/-- The same on pairs of states. -/
noncomputable def L2 : Submodule (ZMod 2) ((C → D) × (C → D) → ZMod 2) :=
  Submodule.span (ZMod 2) (gens2 C D : Set _)

lemma one_mem_L1 : (1 : (C → D) → ZMod 2) ∈ L1 C D :=
  Submodule.subset_span (by simp [gens1])

lemma ind_mem_L1 (c : C) (v : D) : ind c v ∈ L1 C D :=
  Submodule.subset_span (by
    simp only [gens1, Finset.coe_insert, Finset.coe_image]
    exact Set.mem_insert_of_mem _ ⟨(c, v), by simp, rfl⟩)

lemma one_mem_L2 : (1 : (C → D) × (C → D) → ZMod 2) ∈ L2 C D :=
  Submodule.subset_span (by simp [gens2])

lemma ind_fst_mem_L2 (c : C) (v : D) : (fun p : (C → D) × (C → D) => ind c v p.1) ∈ L2 C D :=
  Submodule.subset_span (by
    simp only [gens2, Finset.coe_insert, Finset.coe_union, Finset.coe_image]
    exact Set.mem_insert_of_mem _ (Or.inl ⟨(c, v), by simp, rfl⟩))

lemma ind_snd_mem_L2 (c : C) (v : D) : (fun p : (C → D) × (C → D) => ind c v p.2) ∈ L2 C D :=
  Submodule.subset_span (by
    simp only [gens2, Finset.coe_insert, Finset.coe_union, Finset.coe_image]
    exact Set.mem_insert_of_mem _ (Or.inr ⟨(c, v), by simp, rfl⟩))

/-- A Boolean function of one cell is one-hot linear. -/
lemma cell_mem_L1 (i : C) (P : D → Prop) [DecidablePred P] :
    (fun s : C → D => if P (s i) then (1 : ZMod 2) else 0) ∈ L1 C D := by
  have : (fun s : C → D => if P (s i) then (1 : ZMod 2) else 0) =
      ∑ w ∈ Finset.univ.filter P, ind i w := by
    funext s
    simp only [Finset.sum_apply, ind]
    rw [Finset.sum_ite_eq]
    simp
  rw [this]
  exact Submodule.sum_mem _ (fun w _ => ind_mem_L1 i w)

/-- A step is *one-hot affine* if every value indicator of its output is in `L`. -/
def OneHotAffine (f : (C → D) → (C → D)) : Prop := ∀ c v, (fun s => ind c v (f s)) ∈ L1 C D

/-- An output coordinate of the kind Theorem 8's P side allows: unary (it reads at most one cell, any footprint)
or in XOR form on two cells. -/
def CoordOK (f : (C → D) → (C → D)) (c : C) : Prop :=
  (∃ i : C, ∃ h : D → D, ∀ s, f s c = h (s i)) ∨
    (∃ i j : C, ∃ g : D → D → D, XorForm g ∧ ∀ s, f s c = g (s i) (s j))

lemma xor_ind (a b : Bool) :
    (if xor a b then (1 : ZMod 2) else 0) = (if a then 1 else 0) + (if b then 1 else 0) := by
  cases a <;> cases b <;> decide

/-- **Unary and XOR-form coordinates are one-hot affine** (`CAUSE-NOTE.md` Theorem 8, P side). -/
theorem oneHotAffine_of_coords (f : (C → D) → (C → D)) (hf : ∀ c, CoordOK f c) : OneHotAffine f := by
  intro c v
  rcases hf c with ⟨i, h, hh⟩ | ⟨i, j, g, ⟨s₀, t, hst, α, β, hg⟩, hh⟩
  · have : (fun s => ind c v (f s)) = fun s : C → D => if h (s i) = v then (1 : ZMod 2) else 0 := by
      funext s; simp [ind, hh]
    rw [this]; exact cell_mem_L1 i (fun w => h w = v)
  · have hA := cell_mem_L1 (C := C) (D := D) i (fun w => α w = true)
    have hB := cell_mem_L1 (C := C) (D := D) j (fun w => β w = true)
    have hX : (fun s : C → D => if xor (α (s i)) (β (s j)) then (1 : ZMod 2) else 0) =
        (fun s : C → D => if α (s i) = true then (1 : ZMod 2) else 0) +
          (fun s : C → D => if β (s j) = true then (1 : ZMod 2) else 0) := by
      funext s; simp only [Pi.add_apply]; rw [xor_ind]
    have hXm : (fun s : C → D => if xor (α (s i)) (β (s j)) then (1 : ZMod 2) else 0) ∈ L1 C D := by
      rw [hX]; exact Submodule.add_mem _ hA hB
    by_cases hvt : v = t
    · subst hvt
      have : (fun s => ind c v (f s)) =
          fun s : C → D => if xor (α (s i)) (β (s j)) then (1 : ZMod 2) else 0 := by
        funext s; simp only [ind, hh, hg]; split_ifs <;> simp_all
      rw [this]; exact hXm
    · by_cases hvs : v = s₀
      · subst hvs
        have : (fun s => ind c v (f s)) =
            1 + fun s : C → D => if xor (α (s i)) (β (s j)) then (1 : ZMod 2) else 0 := by
          funext s; simp only [ind, hh, hg, Pi.add_apply, Pi.one_apply]
          split_ifs <;> simp_all <;> decide
        rw [this]; exact Submodule.add_mem _ one_mem_L1 hXm
      · have : (fun s => ind c v (f s)) = 0 := by
          funext s; simp only [ind, hh, hg, Pi.zero_apply]; split_ifs <;> simp_all
        rw [this]; exact Submodule.zero_mem _

/-- **GF(2)-affine steps of any footprint are one-hot affine** (`CAUSE-NOTE.md` Theorem 1(ii) at `p = 2`). -/
theorem oneHotAffine_of_affine (f : (C → ZMod 2) → (C → ZMod 2))
    (hf : ∀ c, ∃ a₀ : ZMod 2, ∃ a : C → ZMod 2, ∀ s, f s c = a₀ + ∑ i, a i * s i) : OneHotAffine f := by
  have bit : ∀ (i : C) (s : C → ZMod 2), ind i 1 s = s i := by
    intro i s; simp only [ind]
    rcases zmod2_cases (s i) with h | h <;> rw [h]
    · rw [if_neg (by decide)]
    · rw [if_pos rfl]
  intro c v
  obtain ⟨a₀, a, ha⟩ := hf c
  have hlin : (fun s : C → ZMod 2 => f s c) ∈ L1 C (ZMod 2) := by
    have : (fun s : C → ZMod 2 => f s c) = a₀ • (1 : (C → ZMod 2) → ZMod 2) + ∑ i, a i • ind i 1 := by
      funext s
      rw [ha]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_apply, bit]
    rw [this]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ one_mem_L1)
      (Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (ind_mem_L1 i 1)))
  have hv : ∀ x : ZMod 2, (if x = v then (1 : ZMod 2) else 0) = 1 + v + x := by
    intro x
    split_ifs with h
    · subst h; revert x; decide
    · rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;>
        first | exact absurd rfl h | decide
  have : (fun s => ind c v (f s)) = (1 + v) • (1 : (C → ZMod 2) → ZMod 2) + fun s => f s c := by
    funext s; simp only [ind, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one]; convert hv (f s c)
  rw [this]; exact Submodule.add_mem _ (Submodule.smul_mem _ _ one_mem_L1) hlin

/-! ## Every space the pipeline builds stays in `L²` -/

lemma pre_fst_mem {g : (C → D) → ZMod 2} (hg : g ∈ L1 C D) :
    pre (Prod.fst : (C → D) × (C → D) → C → D) g ∈ L2 C D := by
  have hle : (L1 C D).map (pre (Prod.fst : (C → D) × (C → D) → C → D)).toLinearMap ≤ L2 C D := by
    rw [L1, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    simp only [gens1, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff] at hg
    rcases hg with rfl | ⟨⟨c, v⟩, _, rfl⟩
    · exact one_mem_L2
    · exact ind_fst_mem_L2 c v
  exact hle (Submodule.mem_map_of_mem hg)

lemma pre_snd_mem {g : (C → D) → ZMod 2} (hg : g ∈ L1 C D) :
    pre (Prod.snd : (C → D) × (C → D) → C → D) g ∈ L2 C D := by
  have hle : (L1 C D).map (pre (Prod.snd : (C → D) × (C → D) → C → D)).toLinearMap ≤ L2 C D := by
    rw [L1, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨g, hg, rfl⟩
    simp only [gens1, Finset.coe_insert, Finset.coe_image, Set.mem_insert_iff] at hg
    rcases hg with rfl | ⟨⟨c, v⟩, _, rfl⟩
    · exact one_mem_L2
    · exact ind_snd_mem_L2 c v
  exact hle (Submodule.mem_map_of_mem hg)

lemma L1_eq : L1 C D = Lsp ((gens1 C D : Set _) \ {1}) := by
  rw [L1, Lsp, Set.insert_sdiff_singleton, Set.insert_eq_of_mem (by simp [gens1])]

lemma L2_eq : L2 C D = Lsp ((gens2 C D : Set _) \ {1}) := by
  rw [L2, Lsp, Set.insert_sdiff_singleton, Set.insert_eq_of_mem (by simp [gens2])]

/-- A lockstep step of one-hot affine maps keeps `L²` on pairs. -/
lemma pair_keeps (f : (C → D) → (C → D)) (hf : OneHotAffine f) :
    (L2 C D ^ 2).map (pre (fun p : (C → D) × (C → D) => (f p.1, f p.2))).toLinearMap ≤ L2 C D ^ 2 := by
  rw [L2_eq]
  apply map_pow_le
  intro g hg
  rw [← L2_eq]
  simp only [gens2, Finset.coe_insert, Finset.coe_union, Finset.coe_image, Set.mem_sdiff,
    Set.mem_insert_iff, Set.mem_union] at hg
  rcases hg with ⟨rfl | ⟨⟨c, v⟩, _, rfl⟩ | ⟨⟨c, v⟩, _, rfl⟩, _⟩
  · exact one_mem_L2
  · exact pre_fst_mem (hf c v)
  · exact pre_snd_mem (hf c v)

/-- A single one-hot affine step keeps `L²`. -/
lemma single_keeps (f : (C → D) → (C → D)) (hf : OneHotAffine f) :
    (L1 C D ^ 2).map (pre f).toLinearMap ≤ L1 C D ^ 2 := by
  rw [L1_eq]
  apply map_pow_le
  intro g hg
  rw [← L1_eq]
  simp only [gens1, Finset.coe_insert, Finset.coe_image, Set.mem_sdiff, Set.mem_insert_iff] at hg
  rcases hg with ⟨rfl | ⟨⟨c, v⟩, _, rfl⟩, _⟩
  · exact one_mem_L1
  · exact hf c v

/-- The pull-back through `diag` sends `L²` on pairs into `L²`. -/
lemma diag_keeps (f : (C → D) → (C → D)) (hf : OneHotAffine f) :
    (L2 C D ^ 2).map (pre (fun x : C → D => (f x, x))).toLinearMap ≤ L1 C D ^ 2 := by
  rw [L2_eq, L1_eq]
  apply map_pow_le
  intro g hg
  rw [← L1_eq]
  simp only [gens2, Finset.coe_insert, Finset.coe_union, Finset.coe_image, Set.mem_sdiff,
    Set.mem_insert_iff, Set.mem_union] at hg
  rcases hg with ⟨rfl | ⟨⟨c, v⟩, _, rfl⟩ | ⟨⟨c, v⟩, _, rfl⟩, _⟩
  · exact one_mem_L1
  · exact hf c v
  · exact ind_mem_L1 c v

/-- **Size**: for one-hot affine steps, every subspace the pipeline builds lies in `L²` (pairs) or `L²` (single). -/
theorem causeSpan_le (σ : L → (C → D) → (C → D)) (hσ : ∀ l, OneHotAffine (σ l)) (u v : List L) (e : L)
    (W : Submodule (ZMod 2) ((C → D) × (C → D) → ZMod 2)) (hW : W ≤ L2 C D ^ 2) :
    spanAlg (pairStep σ) v W ≤ L2 C D ^ 2 ∧ causeSpan σ u v e W ≤ L1 C D ^ 2 := by
  have h1 : spanAlg (pairStep σ) v W ≤ L2 C D ^ 2 :=
    span_stays (pairStep σ) _ (fun l => pair_keeps (σ l) (hσ l)) v W hW
  refine ⟨h1, ?_⟩
  apply span_stays σ _ (fun l => single_keeps (σ l) (hσ l)) u
  exact le_trans (Submodule.map_mono h1) (diag_keeps (σ e) (hσ e))

/-- The dimension of `span(F)²` is at most `|F|²`. -/
lemma finrank_span_sq_le {M : Type*} [CommRing M] [Algebra (ZMod 2) M] (F : Finset M) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (F : Set M) ^ 2 : Submodule (ZMod 2) M) ≤ F.card ^ 2 := by
  rw [pow_two, Submodule.span_mul_span, ← Finset.coe_mul]
  exact le_trans (finrank_span_finset_le_card _) (by rw [pow_two]; exact Finset.card_mul_le)

lemma card_gens1 : (gens1 C D).card ≤ Fintype.card C * Fintype.card D + 1 := by
  refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
  exact le_trans Finset.card_image_le (by simp)

lemma card_gens2 : (gens2 C D).card ≤ 2 * (Fintype.card C * Fintype.card D) + 1 := by
  refine le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ ?_)
  refine le_trans (Finset.card_union_le _ _) ?_
  have h1 := (Finset.card_image_le (s := (Finset.univ : Finset (C × D)))
    (f := fun cv : C × D => fun p : (C → D) × (C → D) => ind cv.1 cv.2 p.1))
  have h2 := (Finset.card_image_le (s := (Finset.univ : Finset (C × D)))
    (f := fun cv : C × D => fun p : (C → D) × (C → D) => ind cv.1 cv.2 p.2))
  simp only [Finset.card_univ, Fintype.card_prod] at h1 h2
  omega

/-- `dim L² ≤ (|C|·|D| + 1)²` on single states. -/
theorem finrank_L1_sq :
    Module.finrank (ZMod 2) (L1 C D ^ 2 : Submodule _ _) ≤ (Fintype.card C * Fintype.card D + 1) ^ 2 :=
  le_trans (finrank_span_sq_le _) (Nat.pow_le_pow_left card_gens1 2)

/-- `dim L² ≤ (2|C|·|D| + 1)²` on pairs. -/
theorem finrank_L2_sq :
    Module.finrank (ZMod 2) (L2 C D ^ 2 : Submodule _ _) ≤ (2 * (Fintype.card C * Fintype.card D) + 1) ^ 2 :=
  le_trans (finrank_span_sq_le _) (Nat.pow_le_pow_left card_gens2 2)

/-! ## The targets for a one-cell observer -/

/-- The indicator of `Diff` for the observer `x_o`: `1 + Σ_v [a_o = v][b_o = v]`. -/
noncomputable def diffInd (o : C) : (C → D) × (C → D) → ZMod 2 :=
  1 + ∑ w, fun p => ind o w p.1 * ind o w p.2

/-- The indicator of `DiffHP` at outcome `z`: `[a_o = z](1 + [b_o = z])`. -/
noncomputable def hpInd (o : C) (z : D) : (C → D) × (C → D) → ZMod 2 :=
  fun p => ind o z p.1 * (1 + ind o z p.2)

lemma diffInd_apply (o : C) (p : (C → D) × (C → D)) :
    diffInd o p = if p.1 o ≠ p.2 o then 1 else 0 := by
  simp only [diffInd, Pi.add_apply, Pi.one_apply, Finset.sum_apply, ind]
  have : ∑ w : D, (if p.1 o = w then (1 : ZMod 2) else 0) * (if p.2 o = w then 1 else 0) =
      if p.2 o = p.1 o then 1 else 0 := by
    rw [Finset.sum_eq_single (p.1 o) (fun w _ hw => by rw [if_neg (Ne.symm hw), zero_mul]) (by simp)]
    rw [if_pos rfl, one_mul]
  rw [this]
  by_cases h : p.1 o = p.2 o
  · rw [if_pos h.symm, if_neg (not_not.mpr h)]; decide
  · rw [if_neg (Ne.symm h), if_pos h]; decide

lemma rep_diffInd (o : C) :
    Rep (Submodule.span (ZMod 2) {diffInd (D := D) o}) = Diff (fun s : C → D => s o) := by
  rw [rep_span_singleton]; ext p
  simp only [Set.mem_ofPred_eq, Diff, diffInd_apply]
  split_ifs with h <;> simp_all

lemma rep_hpInd (o : C) (z : D) :
    Rep (Submodule.span (ZMod 2) {hpInd o z}) = DiffHP (fun s : C → D => s o) z := by
  rw [rep_span_singleton]; ext p
  simp only [Set.mem_ofPred_eq, DiffHP, hpInd, ind]
  by_cases h1 : p.1 o = z <;> by_cases h2 : p.2 o = z <;> simp [h1, h2] <;> decide

lemma mem_L2_sq_of_mul {a b : (C → D) × (C → D) → ZMod 2} (ha : a ∈ L2 C D) (hb : b ∈ L2 C D) :
    a * b ∈ L2 C D ^ 2 := by
  rw [pow_two]; exact Submodule.mul_mem_mul ha hb

lemma diffInd_mem (o : C) : diffInd (D := D) o ∈ L2 C D ^ 2 := by
  refine Submodule.add_mem _ ?_ (Submodule.sum_mem _ (fun w _ => ?_))
  · have := mem_L2_sq_of_mul (one_mem_L2 (C := C) (D := D)) one_mem_L2; simpa using this
  · exact mem_L2_sq_of_mul (ind_fst_mem_L2 o w) (ind_snd_mem_L2 o w)

lemma hpInd_mem (o : C) (z : D) : hpInd o z ∈ L2 C D ^ 2 :=
  mem_L2_sq_of_mul (ind_fst_mem_L2 o z) (Submodule.add_mem _ one_mem_L2 (ind_snd_mem_L2 o z))

/-! ## The P sides -/

/-- **Theorem 8, P side** (`CAUSE-NOTE.md`): if every step is one-hot affine (in particular if every output
coordinate is unary or in XOR form, `oneHotAffine_of_coords`), then for a one-cell observer the pipeline started
from `span{[a_o ≠ b_o]}` decides actual cause exactly, every pair space it builds lies in a space of dimension at most
`(2|C|·|D| + 1)²`, and every single-state space in one of dimension at most `(|C|·|D| + 1)²`. -/
theorem thm8_P (σ : L → (C → D) → (C → D)) (hσ : ∀ l, OneHotAffine (σ l)) (o : C) (s₀ : C → D)
    (u v : List L) (e : L) (hn : (u ++ e :: v).Nodup) :
    (ActualCause σ (fun s => s o) s₀ (u ++ e :: v) e ↔
        s₀ ∈ Rep (causeSpan σ u v e (Submodule.span (ZMod 2) {diffInd o}))) ∧
      spanAlg (pairStep σ) v (Submodule.span (ZMod 2) {diffInd o}) ≤ L2 C D ^ 2 ∧
      causeSpan σ u v e (Submodule.span (ZMod 2) {diffInd o}) ≤ L1 C D ^ 2 ∧
      Module.finrank (ZMod 2) (L2 C D ^ 2 : Submodule _ _) ≤ (2 * (Fintype.card C * Fintype.card D) + 1) ^ 2 ∧
      Module.finrank (ZMod 2) (L1 C D ^ 2 : Submodule _ _) ≤ (Fintype.card C * Fintype.card D + 1) ^ 2 := by
  have hW : Submodule.span (ZMod 2) {diffInd (D := D) o} ≤ L2 C D ^ 2 :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (diffInd_mem o)
  obtain ⟨h1, h2⟩ := causeSpan_le σ hσ u v e _ hW
  exact ⟨actualCause_iff_span σ _ s₀ u v e hn _ (rep_diffInd o), h1, h2, finrank_L2_sq, finrank_L1_sq⟩

/-- **Theorem 7, tractable side** (`CAUSE-NOTE.md`): the same for original-HP cause, with the target
`span{[a_o = o*](1 + [b_o = o*])}` at the actual outcome `o*` (one run with nothing deleted). -/
theorem thm7_P (σ : L → (C → D) → (C → D)) (hσ : ∀ l, OneHotAffine (σ l)) (o : C) (s₀ : C → D)
    (u v : List L) (e : L) (hn : (u ++ e :: v).Nodup) :
    let z := run σ Set.univ (u ++ e :: v) s₀ o
    (HPCause σ (fun s => s o) s₀ (u ++ e :: v) e ↔
        s₀ ∈ Rep (causeSpan σ u v e (Submodule.span (ZMod 2) {hpInd o z}))) ∧
      spanAlg (pairStep σ) v (Submodule.span (ZMod 2) {hpInd o z}) ≤ L2 C D ^ 2 ∧
      causeSpan σ u v e (Submodule.span (ZMod 2) {hpInd o z}) ≤ L1 C D ^ 2 := by
  intro z
  have hW : Submodule.span (ZMod 2) {hpInd o z} ≤ L2 C D ^ 2 :=
    (Submodule.span_singleton_le_iff_mem _ _).mpr (hpInd_mem o z)
  obtain ⟨h1, h2⟩ := causeSpan_le σ hσ u v e _ hW
  exact ⟨hpCause_iff_span σ _ s₀ u v e hn _ (rep_hpInd o z), h1, h2⟩

end OneHot

end DeletionEquivalence
