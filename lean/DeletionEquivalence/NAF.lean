import DeletionEquivalence.AndWitness
import DeletionEquivalence.Closure

/-!
# Lemma 37 (paper, "NAF preservation")

Boolean cells of any type `C`. A predicate `P` has an *AND face* at a state `s` with cells `p ≠ q` if, among
`s, s^p, s^q, s^{pq}` (flipping the named cells), exactly `s` lies in `P`; NAF means "no AND face". Let `f` be a
single-write three-cell step: footprint `S = (a, b, c)`, writing `a := g(x_a, x_b, x_c)` and leaving `b, c` unchanged.
Regression is `ψ_f(P) = P ∪ f⁻¹(P)` (`regress`).

* `naf_iff`: `ψ_f` maps every NAF predicate to a NAF predicate iff the local map has no AND witness.

The paper proves the direction "no AND witness ⇒ NAF preserved" by reducing it to an exhaustive check over all NAF
predicates on four cells. This file proves it directly, for any cell type: a face of `ψ_f(P)` either is a face of `P`,
or gives one at `f(s)` with the cells `a` and `q` (when `q` is outside the footprint), or (when the face cells are `b`
and `c`) gives an AND witness of `g` unless `P` has a face among the eight states that differ from `s` only on `a, b, c`.
-/

namespace DeletionEquivalence.NAF

open DeletionEquivalence

variable {C : Type*} [DecidableEq C]

/-- Flip one cell. -/
def flip (s : C → Bool) (c : C) : C → Bool := Function.update s c (!s c)

@[simp] lemma flip_self (s : C → Bool) (c : C) : flip s c c = !s c := by simp [flip]
lemma flip_ne (s : C → Bool) {c d : C} (h : d ≠ c) : flip s c d = s d := by simp [flip, Function.update_of_ne h]
@[simp] lemma flip_flip (s : C → Bool) (c : C) : flip (flip s c) c = s := by
  funext d; by_cases h : d = c
  · subst h; simp
  · rw [flip_ne _ h, flip_ne _ h]
lemma flip_comm (s : C → Bool) {c d : C} (h : c ≠ d) : flip (flip s c) d = flip (flip s d) c := by
  funext e
  by_cases hc : e = c
  · subst hc; rw [flip_ne _ h, flip_self, flip_self, flip_ne _ h]
  by_cases hd : e = d
  · subst hd; rw [flip_self, flip_ne _ hc, flip_ne _ hc, flip_self]
  · rw [flip_ne _ hd, flip_ne _ hc, flip_ne _ hc, flip_ne _ hd]

/-- An AND face of `P` at `s` with cells `p, q`. -/
def AndFaceAt (P : Set (C → Bool)) (s : C → Bool) (p q : C) : Prop :=
  p ≠ q ∧ s ∈ P ∧ flip s p ∉ P ∧ flip s q ∉ P ∧ flip (flip s p) q ∉ P

/-- No AND face. -/
def NAF (P : Set (C → Bool)) : Prop := ∀ s p q, ¬ AndFaceAt P s p q

lemma face_symm {P : Set (C → Bool)} {s : C → Bool} {p q : C} (h : AndFaceAt P s p q) : AndFaceAt P s q p := by
  obtain ⟨hpq, h1, h2, h3, h4⟩ := h
  exact ⟨hpq.symm, h1, h3, h2, by rwa [flip_comm _ hpq.symm]⟩

/-! ### The single-write step -/

/-- The local map: `a := g(x)`, `b, c` unchanged. -/
def floc (g : (Fin 3 → Bool) → Bool) (x : Fin 3 → Bool) : Fin 3 → Bool := ![g x, x 1, x 2]

variable (S : Fin 3 → C) (hS : Function.Injective S) (g : (Fin 3 → Bool) → Bool)

/-- The step on global states. -/
def st : Step C Bool 3 := ⟨S, hS, floc g⟩

lemma act_eq (s : C → Bool) :
    (st S hS g).act s = if g (s ∘ S) = s (S 0) then s else flip s (S 0) := by
  funext d
  by_cases hd : ∃ j, S j = d
  · obtain ⟨j, rfl⟩ := hd
    rw [show (st S hS g).act s (S j) = floc g (s ∘ S) j from (st S hS g).act_S s j]
    fin_cases j
    · simp only [floc, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      split_ifs with h
      · exact h
      · rw [flip_self]; cases h1 : g (s ∘ S) <;> cases h2 : s (S 0) <;> simp_all
    · have : S 1 ≠ S 0 := fun e => absurd (hS e) (by decide)
      split_ifs <;> simp [floc, flip_ne _ this]
    · have : S 2 ≠ S 0 := fun e => absurd (hS e) (by decide)
      split_ifs <;> simp [floc, flip_ne _ this]
  · push_neg at hd
    rw [(st S hS g).act_out s d hd]
    have : d ≠ S 0 := fun e => hd 0 e.symm
    split_ifs <;> simp [flip_ne _ this]

lemma comp_flip_out (s : C → Bool) (q : C) (hq : ∀ j, S j ≠ q) : flip s q ∘ S = s ∘ S :=
  funext fun j => flip_ne _ (hq j)

lemma act_flip_out (s : C → Bool) (q : C) (hq : ∀ j, S j ≠ q) :
    (st S hS g).act (flip s q) = flip ((st S hS g).act s) q := by
  rw [act_eq, act_eq, comp_flip_out S s q hq, flip_ne _ (hq 0)]
  have hne : S 0 ≠ q := hq 0
  split_ifs
  · rfl
  · exact flip_comm _ hne.symm

lemma comp_flip_S (hS : Function.Injective S) (s : C → Bool) (i : Fin 3) : flip s (S i) ∘ S = Function.update (s ∘ S) i (!s (S i)) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · have : S j ≠ S i := fun e => h (hS e)
    simp [flip_ne _ this, Function.update_of_ne h]

/-! ### No AND witness ⇒ NAF is preserved -/

theorem naf_preserved (hW : IsEmpty (AndWitness.Witness (floc g))) (P : Set (C → Bool)) (hP : NAF P) :
    NAF (regress (st S hS g).act P) := by
  set σ := st S hS g
  rintro s p q ⟨hpq, hs, h1, h2, h3⟩
  have nP : ∀ y, y ∉ regress σ.act P → y ∉ P := fun y hy h => hy (Or.inl h)
  have nfP : ∀ y, y ∉ regress σ.act P → σ.act y ∉ P := fun y hy h => hy (Or.inr h)
  -- `s ∈ P` gives a face of `P`
  rcases hs with hs | hs
  · exact hP s p q ⟨hpq, hs, nP _ h1, nP _ h2, nP _ h3⟩
  change σ.act s ∈ P at hs
  -- otherwise `t = f(s) ∈ P`, `s ∉ P`, so `t = s^a`
  by_cases hsP : s ∈ P
  · exact hP s p q ⟨hpq, hsP, nP _ h1, nP _ h2, nP _ h3⟩
  have ht : σ.act s = flip s (S 0) := by
    have := act_eq S hS g s
    split_ifs at this with h
    · rw [this] at hs; exact absurd hs hsP
    · exact this
  rw [ht] at hs
  -- a face cell outside the footprint gives a face of `P` at `t` with cells `a` and that cell
  have outside : ∀ q', (∀ j, S j ≠ q') → flip s q' ∉ regress σ.act P → False := by
    intro q' hq' hq
    refine hP (flip s (S 0)) (S 0) q' ⟨hq' 0, hs, by rw [flip_flip]; exact hsP, ?_, ?_⟩
    · have := nfP _ hq
      rwa [act_flip_out S hS g s q' hq', ht] at this
    · rw [flip_flip]; exact nP _ hq
  by_cases hq : ∀ j, S j ≠ q
  · exact outside q hq h2
  by_cases hp : ∀ j, S j ≠ p
  · exact outside p hp h1
  push_neg at hq hp
  obtain ⟨j, rfl⟩ := hq
  obtain ⟨i, rfl⟩ := hp
  have hij : i ≠ j := fun e => hpq (e ▸ rfl)
  -- a face cell equal to `a` contradicts `s^a = t ∈ P`
  by_cases hi0 : i = 0
  · subst hi0; exact nP _ h1 hs
  by_cases hj0 : j = 0
  · subst hj0; exact nP _ h2 hs
  -- the face cells are `b, c`
  set A := S 0
  have hiA : S i ≠ A := fun e => hi0 (hS e)
  have hjA : S j ≠ A := fun e => hj0 (hS e)
  set x := s ∘ S
  have hgx : g x = !x 0 := by
    have := act_eq S hS g s
    rw [ht] at this
    split_ifs at this with h
    · have := congrFun this (S 0); rw [flip_self] at this; cases h' : s (S 0) <;> simp_all
    · cases h1 : g x <;> cases h2 : s (S 0) <;> simp_all [x]
  -- the corner whose `g` value is `¬x_a`, which must exist since `g` has no AND witness
  have hcorner : g (flip s (S i) ∘ S) = !x 0 ∨ g (flip s (S j) ∘ S) = !x 0 ∨
      g (flip (flip s (S i)) (S j) ∘ S) = !x 0 := by
    by_contra hn
    push_neg at hn
    obtain ⟨n1, n2, n3⟩ := hn
    have e1 : flip s (S i) ∘ S = Function.update x i (!x i) := comp_flip_S S hS s i
    have e2 : flip s (S j) ∘ S = Function.update x j (!x j) := comp_flip_S S hS s j
    have e3 : flip (flip s (S i)) (S j) ∘ S = Function.update (Function.update x i (!x i)) j (!x j) := by
      rw [comp_flip_S S hS _ j, e1, flip_ne _ (fun e => hij (hS e).symm)]; rfl
    refine hW.false ⟨x, i, j, !x i, !x j, 0, !x 0, hij, by simp, by simp, by simp [floc, hgx], ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · rw [← e1]; simpa [floc] using n1
      · rw [← e2]; simpa [floc] using n2
      · rw [← e3]; simpa [floc] using n3
    · refine ⟨by simp, ?_, ?_, ?_⟩
      · rw [Function.update_of_ne (Ne.symm hi0)]; simp
      · rw [Function.update_of_ne (Ne.symm hj0)]; simp
      · rw [Function.update_of_ne (Ne.symm hj0), Function.update_of_ne (Ne.symm hi0)]; simp
  -- NAF of `P` forces `s^{ab}, s^{ac} ∈ P`
  have hAB : flip (flip s A) (S i) ∈ P := by
    by_contra h
    refine hP (flip s A) A (S i) ⟨hiA.symm, hs, by rw [flip_flip]; exact hsP, h, ?_⟩
    rw [flip_flip]; exact nP _ h1
  have hAC : flip (flip s A) (S j) ∈ P := by
    by_contra h
    refine hP (flip s A) A (S j) ⟨hjA.symm, hs, by rw [flip_flip]; exact hsP, h, ?_⟩
    rw [flip_flip]; exact nP _ h2
  -- a corner `y` with `g = ¬x_a` has `f(y) = y^a ∉ P`
  have hflipA : ∀ y : C → Bool, y A = x 0 → g (y ∘ S) = !x 0 → σ.act y = flip y A := by
    intro y hy hg
    rw [act_eq S hS g y]
    rw [if_neg]
    rw [hg, hy]; cases x 0 <;> simp
  rcases hcorner with hc | hc | hc
  · have := nfP _ h1
    rw [hflipA _ (flip_ne _ hiA.symm) hc, flip_comm _ hiA] at this
    exact this hAB
  · have := nfP _ h2
    rw [hflipA _ (flip_ne _ hjA.symm) hc, flip_comm _ hjA] at this
    exact this hAC
  · have hy : flip (flip s (S i)) (S j) A = x 0 := by rw [flip_ne _ hjA.symm, flip_ne _ hiA.symm]; rfl
    have := nfP _ h3
    rw [hflipA _ hy hc] at this
    -- the face of `P` at `s^{ac}` with cells `a, b`
    refine hP (flip (flip s A) (S j)) A (S i) ⟨hiA.symm, hAC, ?_, ?_, ?_⟩
    · rw [flip_comm _ hjA.symm, flip_flip]; exact nP _ h2
    · intro h
      apply this
      rwa [flip_comm (flip s (S i)) hjA, flip_comm s hiA, flip_comm (flip s A) (Ne.symm (fun e => hij (hS e).symm)),
        flip_comm s (hiA.symm)] at *
    · rw [flip_comm _ hjA.symm, flip_flip, flip_comm _ (fun e => hij (hS e).symm)]
      exact nP _ h3

/-! ### An AND witness ⇒ NAF is not preserved -/

/-- A state with a given restriction to the footprint. -/
noncomputable def ext (x : Fin 3 → Bool) : C → Bool := fun d =>
  if h : ∃ j, S j = d then x (Classical.choose h) else false

lemma ext_comp (hS : Function.Injective S) (x : Fin 3 → Bool) : ext S x ∘ S = x := by
  funext j
  have h : ∃ j', S j' = S j := ⟨j, rfl⟩
  simp only [Function.comp, ext, h, dite_true]
  rw [hS (Classical.choose_spec h)]

lemma floc_ne (x : Fin 3 → Bool) (j : Fin 3) (hj : j ≠ 0) : floc g x j = x j := by
  fin_cases j
  · exact absurd rfl hj
  · rfl
  · rfl

lemma bool_three {a b c : Bool} (h1 : a ≠ b) (h2 : b ≠ c) (h3 : a ≠ c) : False := by
  cases a <;> cases b <;> cases c <;> simp_all

theorem naf_broken (W : AndWitness.Witness (floc g)) :
    ∃ P : Set (C → Bool), NAF P ∧ ¬ NAF (regress (st S hS g).act P) := by
  set σ := st S hS g
  -- the witness sits at output `a` (the other outputs are copies)
  have ha : W.a = 0 := by
    by_contra h
    have := W.i1
    rw [floc_ne g W.x W.a h] at this
    exact W.iii.1 this
  have hi1 := W.i1
  have hii := W.ii
  have hiii := W.iii
  rw [ha] at hi1 hii hiii
  -- its inputs are not `a`
  have hp0 : W.p ≠ 0 := by
    intro h
    have := hiii.2.1
    rw [← h, Function.update_self] at this
    have hx := hiii.1
    rw [← h] at hx
    exact bool_three hx (Ne.symm this) (Ne.symm W.hp') |>.elim
  have hq0 : W.q ≠ 0 := by
    intro h
    have := hiii.2.2.1
    rw [← h, Function.update_self] at this
    have hx := hiii.1
    rw [← h] at hx
    exact bool_three hx (Ne.symm this) (Ne.symm W.hq') |>.elim
  have hp' : W.p' = !W.x W.p := by have := W.hp'; cases h1 : W.p' <;> cases h2 : W.x W.p <;> simp_all
  have hq' : W.q' = !W.x W.q := by have := W.hq'; cases h1 : W.q' <;> cases h2 : W.x W.q <;> simp_all
  let P : Set (C → Bool) := {s | s (S 0) = W.v}
  refine ⟨P, ?_, ?_⟩
  · rintro s p q ⟨hpq, h0, h1, h2, _⟩
    have hp : p = S 0 := by
      by_contra h; exact h1 (by show flip s p (S 0) = W.v; rw [flip_ne _ (Ne.symm h)]; exact h0)
    have hq : q = S 0 := by
      by_contra h; exact h2 (by show flip s q (S 0) = W.v; rw [flip_ne _ (Ne.symm h)]; exact h0)
    exact hpq (hp.trans hq.symm)
  · intro hN
    set e := ext S W.x
    have hc := ext_comp S hS W.x
    have hSpq : S W.p ≠ S W.q := fun h => W.hpq (hS h)
    have notR : ∀ y : C → Bool, (y ∘ S) 0 ≠ W.v → floc g (y ∘ S) 0 ≠ W.v → y ∉ regress σ.act P := by
      rintro y h1 h2 (h | h)
      · exact h1 h
      · apply h2
        have : σ.act y (S 0) = floc g (y ∘ S) 0 := σ.act_S y 0
        rw [← this]; exact h
    have e1 : flip e (S W.p) ∘ S = Function.update W.x W.p W.p' := by
      rw [comp_flip_S S hS, hc, hp']; congr 2; exact congrFun hc W.p
    have e2 : flip e (S W.q) ∘ S = Function.update W.x W.q W.q' := by
      rw [comp_flip_S S hS, hc, hq']; congr 2; exact congrFun hc W.q
    have e3 : flip (flip e (S W.p)) (S W.q) ∘ S = Function.update (Function.update W.x W.p W.p') W.q W.q' := by
      rw [comp_flip_S S hS, e1, hq', flip_ne _ (Ne.symm hSpq)]
      congr 2
      exact congrFun hc W.q
    refine hN e (S W.p) (S W.q) ⟨hSpq, Or.inr ?_, ?_, ?_, ?_⟩
    · show σ.act e (S 0) = W.v
      rw [show σ.act e (S 0) = floc g (e ∘ S) 0 from σ.act_S e 0, hc]; exact hi1
    · exact notR _ (by rw [e1]; exact hiii.2.1) (by rw [e1]; exact hii.1)
    · exact notR _ (by rw [e2]; exact hiii.2.2.1) (by rw [e2]; exact hii.2.1)
    · exact notR _ (by rw [e3]; exact hiii.2.2.2) (by rw [e3]; exact hii.2.2)

/-- **Lemma 37 (NAF preservation)**: for a single-write Boolean three-cell step, regression keeps every NAF predicate
NAF iff the local map has no AND witness. -/
theorem naf_iff :
    (∀ P : Set (C → Bool), NAF P → NAF (regress (st S hS g).act P)) ↔ IsEmpty (AndWitness.Witness (floc g)) := by
  constructor
  · intro h
    refine ⟨fun W => ?_⟩
    obtain ⟨P, h1, h2⟩ := naf_broken S hS g W
    exact h2 (h P h1)
  · intro hW P hP
    exact naf_preserved S hS g hW P hP

end DeletionEquivalence.NAF
