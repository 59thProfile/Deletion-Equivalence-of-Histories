// M11(a): spike M8's Lemma K and the backward-reachability algorithm, machine-checked.
// Scope: proven-over-model (binding disclosed). Model: Boolean cells (a state is a total map int -> bool), a step
// reads and writes at most two cells a != b (a one-cell step is the case fb(x,y) = y), terms are conjunctions of
// literals, a predicate is a DNF (finite list of terms). Nothing here touches a real program.
use vstd::prelude::*;

verus! {

pub type State = spec_fn(int) -> bool;
pub type Lit = (int, bool);
pub type Term = Seq<Lit>;
pub type Dnf = Seq<Term>;

pub struct Step {
    pub a: int,
    pub b: int,
    pub fa: spec_fn(bool, bool) -> bool,
    pub fb: spec_fn(bool, bool) -> bool,
}

pub open spec fn step_wf(f: Step) -> bool { f.a != f.b }

pub open spec fn apply(f: Step, s: State) -> State {
    |c: int| if c == f.a { (f.fa)(s(f.a), s(f.b)) } else if c == f.b { (f.fb)(s(f.a), s(f.b)) } else { s(c) }
}

pub open spec fn eval_term(t: Term, s: State) -> bool {
    forall|i: int| 0 <= i < t.len() ==> s((#[trigger] t[i]).0) == t[i].1
}

pub open spec fn eval_dnf(d: Dnf, s: State) -> bool {
    exists|i: int| 0 <= i < d.len() && eval_term(#[trigger] d[i], s)
}

pub open spec fn max_len_le(d: Dnf, k: nat) -> bool {
    forall|i: int| 0 <= i < d.len() ==> (#[trigger] d[i]).len() <= k
}

// ---------------------------------------------------------------- splitting a term into R and its {a,b} part
pub open spec fn strip(t: Term, a: int, b: int) -> Term
    decreases t.len(),
{
    if t.len() == 0 { t } else {
        let r = strip(t.drop_last(), a, b);
        if t.last().0 == a || t.last().0 == b { r } else { r.push(t.last()) }
    }
}

pub open spec fn hasl(t: Term, c: int, v: bool) -> bool {
    exists|i: int| 0 <= i < t.len() && (#[trigger] t[i]).0 == c && t[i].1 == v
}

pub open spec fn has_any(t: Term, c: int) -> bool { hasl(t, c, true) || hasl(t, c, false) }

pub open spec fn ind(p: bool) -> nat { if p { 1 } else { 0 } }

proof fn lemma_has_drop_last(t: Term, c: int, v: bool)
    requires t.len() > 0,
    ensures hasl(t, c, v) == (hasl(t.drop_last(), c, v) || (t.last().0 == c && t.last().1 == v)),
{
    let t2 = t.drop_last();
    if hasl(t, c, v) {
        let i = choose|i: int| 0 <= i < t.len() && (#[trigger] t[i]).0 == c && t[i].1 == v;
        if i < t.len() - 1 { assert(t2[i] == t[i]); }
    }
    if hasl(t2, c, v) {
        let i = choose|i: int| 0 <= i < t2.len() && (#[trigger] t2[i]).0 == c && t2[i].1 == v;
        assert(t[i] == t2[i]);
    }
    if t.last().0 == c && t.last().1 == v { assert(t[t.len() - 1] == t.last()); }
}

proof fn lemma_strip(t: Term, a: int, b: int, s: State)
    requires a != b,
    ensures
        forall|i: int| 0 <= i < strip(t, a, b).len() ==> (#[trigger] strip(t, a, b)[i]).0 != a && strip(t, a, b)[i].0 != b,
        strip(t, a, b).len() + ind(has_any(t, a)) + ind(has_any(t, b)) <= t.len(),
        eval_term(t, s) == (eval_term(strip(t, a, b), s)
            && (hasl(t, a, true) ==> s(a)) && (hasl(t, a, false) ==> !s(a))
            && (hasl(t, b, true) ==> s(b)) && (hasl(t, b, false) ==> !s(b))),
    decreases t.len(),
{
    if t.len() == 0 {
        assert(!hasl(t, a, true) && !hasl(t, a, false) && !hasl(t, b, true) && !hasl(t, b, false));
    } else {
        let t2 = t.drop_last();
        let l = t.last();
        lemma_strip(t2, a, b, s);
        lemma_has_drop_last(t, a, true);
        lemma_has_drop_last(t, a, false);
        lemma_has_drop_last(t, b, true);
        lemma_has_drop_last(t, b, false);
        let r2 = strip(t2, a, b);
        assert(t[t.len() - 1] == l);
        // eval_term(t) = eval_term(t2) && s(l.0) == l.1
        assert(eval_term(t, s) == (eval_term(t2, s) && s(l.0) == l.1)) by {
            if eval_term(t, s) {
                assert forall|i: int| 0 <= i < t2.len() implies s((#[trigger] t2[i]).0) == t2[i].1 by { assert(t2[i] == t[i]); }
            }
            if eval_term(t2, s) && s(l.0) == l.1 {
                assert forall|i: int| 0 <= i < t.len() implies s((#[trigger] t[i]).0) == t[i].1 by {
                    if i < t.len() - 1 { assert(t[i] == t2[i]); }
                }
            }
        }
        if l.0 == a || l.0 == b {
        } else {
            let r = r2.push(l);
            assert(eval_term(r, s) == (eval_term(r2, s) && s(l.0) == l.1)) by {
                if eval_term(r, s) {
                    assert forall|i: int| 0 <= i < r2.len() implies s((#[trigger] r2[i]).0) == r2[i].1 by { assert(r2[i] == r[i]); }
                    assert(r[r.len() - 1] == l);
                }
                if eval_term(r2, s) && s(l.0) == l.1 {
                    assert forall|i: int| 0 <= i < r.len() implies s((#[trigger] r[i]).0) == r[i].1 by {
                        if i < r.len() - 1 { assert(r[i] == r2[i]); }
                    }
                }
            }
            assert forall|i: int| 0 <= i < r.len() implies (#[trigger] r[i]).0 != a && r[i].0 != b by {
                if i < r.len() - 1 { assert(r[i] == r2[i]); }
            }
        }
    }
}

// ---------------------------------------------------------------- the local (two-cell) part
pub type Loc = (Option<bool>, Option<bool>);

pub open spec fn ok(o: Option<bool>, x: bool) -> bool {
    match o { Option::None => true, Option::Some(v) => x == v }
}

pub open spec fn osize(o: Option<bool>) -> nat { match o { Option::None => 0, Option::Some(_) => 1 } }

pub open spec fn lsize(l: Loc) -> nat { osize(l.0) + osize(l.1) }

pub open spec fn lok(l: Loc, x: bool, y: bool) -> bool { ok(l.0, x) && ok(l.1, y) }

/// G(x, y) = L(x, y) or L(f(x, y)): the local part of T or T o f.
pub open spec fn g(l: Loc, f: Step, x: bool, y: bool) -> bool {
    lok(l, x, y) || lok(l, (f.fa)(x, y), (f.fb)(x, y))
}

pub open spec fn mt(l: Loc, f: Step, x: bool, y: bool) -> Seq<Loc> {
    if g(l, f, x, y) { seq![(Option::Some(x), Option::Some(y))] } else { seq![] }
}

/// The heart of Lemma K: a cover of G by local terms no larger than L. The size-1 case uses that the domain is
/// Boolean: x != v pins x to the single value !v.
pub open spec fn cover(l: Loc, f: Step) -> Seq<Loc> {
    match l {
        (Option::None, Option::None) => seq![l],
        (Option::Some(v), Option::None) => {
            let g0 = (f.fa)(!v, false) == v;
            let g1 = (f.fa)(!v, true) == v;
            seq![l] + if g0 && g1 { seq![(Option::None, Option::None)] } else if g0 {
                seq![(Option::None, Option::Some(false))] } else if g1 { seq![(Option::None, Option::Some(true))] }
                else { seq![] }
        },
        (Option::None, Option::Some(v)) => {
            let g0 = (f.fb)(false, !v) == v;
            let g1 = (f.fb)(true, !v) == v;
            seq![l] + if g0 && g1 { seq![(Option::None, Option::None)] } else if g0 {
                seq![(Option::Some(false), Option::None)] } else if g1 { seq![(Option::Some(true), Option::None)] }
                else { seq![] }
        },
        (Option::Some(_), Option::Some(_)) =>
            mt(l, f, false, false) + mt(l, f, false, true) + mt(l, f, true, false) + mt(l, f, true, true),
    }
}

pub open spec fn cover_holds(c: Seq<Loc>, x: bool, y: bool) -> bool {
    exists|j: int| 0 <= j < c.len() && lok(#[trigger] c[j], x, y)
}

proof fn lemma_cover(l: Loc, f: Step, x: bool, y: bool)
    ensures
        cover_holds(cover(l, f), x, y) == g(l, f, x, y),
        forall|j: int| 0 <= j < cover(l, f).len() ==> lsize(#[trigger] cover(l, f)[j]) <= lsize(l),
{
    let c = cover(l, f);
    match l {
        (Option::None, Option::None) => {
            assert(lok(c[0], x, y));
        },
        (Option::Some(v), Option::None) => {
            assert(c[0] == l);
            if g(l, f, x, y) {
                if x == v { assert(lok(c[0], x, y)); } else { assert(lok(c[1], x, y)); }
            }
        },
        (Option::None, Option::Some(v)) => {
            assert(c[0] == l);
            if g(l, f, x, y) {
                if y == v { assert(lok(c[0], x, y)); } else { assert(lok(c[1], x, y)); }
            }
        },
        (Option::Some(_), Option::Some(_)) => {
            let m00 = mt(l, f, false, false);
            let m01 = mt(l, f, false, true);
            let m10 = mt(l, f, true, false);
            let m11 = mt(l, f, true, true);
            assert(c == m00 + m01 + m10 + m11);
            if g(l, f, x, y) {
                let j = (if !x && !y { 0int } else if !x && y { m00.len() as int } else if x && !y {
                    (m00.len() + m01.len()) as int } else { (m00.len() + m01.len() + m10.len()) as int });
                assert(lok(c[j], x, y));
            }
            if cover_holds(c, x, y) {
                let j = choose|j: int| 0 <= j < c.len() && lok(#[trigger] c[j], x, y);
                assert(c[j] == (Option::Some(x), Option::Some(y)));
            }
        },
    }
}

// ---------------------------------------------------------------- pre-image of one term
pub open spec fn contra(t: Term, f: Step) -> bool {
    (hasl(t, f.a, true) && hasl(t, f.a, false)) || (hasl(t, f.b, true) && hasl(t, f.b, false))
}

pub open spec fn part(t: Term, c: int) -> Option<bool> {
    if hasl(t, c, true) { Option::Some(true) } else if hasl(t, c, false) { Option::Some(false) } else { Option::None }
}

pub open spec fn lits(l: Loc, f: Step) -> Term {
    (match l.0 { Option::None => seq![], Option::Some(x) => seq![(f.a, x)] })
        + (match l.1 { Option::None => seq![], Option::Some(y) => seq![(f.b, y)] })
}

pub open spec fn pre_term(t: Term, f: Step) -> Dnf {
    if contra(t, f) { seq![] } else {
        let r = strip(t, f.a, f.b);
        cover((part(t, f.a), part(t, f.b)), f).map(|j: int, lc: Loc| r + lits(lc, f))
    }
}

proof fn lemma_eval_concat(r: Term, e: Term, s: State)
    ensures eval_term(r + e, s) == (eval_term(r, s) && eval_term(e, s)),
{
    let re = r + e;
    if eval_term(re, s) {
        assert forall|i: int| 0 <= i < r.len() implies s((#[trigger] r[i]).0) == r[i].1 by { assert(re[i] == r[i]); }
        assert forall|i: int| 0 <= i < e.len() implies s((#[trigger] e[i]).0) == e[i].1 by { assert(re[r.len() + i] == e[i]); }
    }
    if eval_term(r, s) && eval_term(e, s) {
        assert forall|i: int| 0 <= i < re.len() implies s((#[trigger] re[i]).0) == re[i].1 by {
            if i < r.len() { assert(re[i] == r[i]); } else { assert(re[i] == e[i - r.len()]); }
        }
    }
}

proof fn lemma_lits(l: Loc, f: Step, s: State)
    ensures
        eval_term(lits(l, f), s) == lok(l, s(f.a), s(f.b)),
        lits(l, f).len() == lsize(l),
{
    let e0: Term = match l.0 { Option::None => seq![], Option::Some(x) => seq![(f.a, x)] };
    let e1: Term = match l.1 { Option::None => seq![], Option::Some(y) => seq![(f.b, y)] };
    lemma_eval_concat(e0, e1, s);
    if e0.len() == 1 { assert(eval_term(e0, s) == (s(e0[0].0) == e0[0].1)); }
    if e1.len() == 1 { assert(eval_term(e1, s) == (s(e1[0].0) == e1[0].1)); }
}

proof fn lemma_avoid(r: Term, f: Step, s: State)
    requires forall|i: int| 0 <= i < r.len() ==> (#[trigger] r[i]).0 != f.a && r[i].0 != f.b,
    ensures eval_term(r, apply(f, s)) == eval_term(r, s),
{
    let s2 = apply(f, s);
    assert forall|i: int| 0 <= i < r.len() implies s2((#[trigger] r[i]).0) == s(r[i].0) by {}
}

/// Lemma K, one term: T or T o f is a DNF whose terms are no longer than T.
pub proof fn lemma_k_term(t: Term, f: Step, s: State)
    requires step_wf(f),
    ensures
        eval_dnf(pre_term(t, f), s) == (eval_term(t, s) || eval_term(t, apply(f, s))),
        max_len_le(pre_term(t, f), (t.len() - 1) as nat),
{
    let s2 = apply(f, s);
    lemma_strip(t, f.a, f.b, s);
    lemma_strip(t, f.a, f.b, s2);
    let r = strip(t, f.a, f.b);
    if contra(t, f) {
        assert(!eval_term(t, s));
        assert(!eval_term(t, s2));
    } else {
        let l: Loc = (part(t, f.a), part(t, f.b));
        let c = cover(l, f);
        let x = s(f.a);
        let y = s(f.b);
        lemma_cover(l, f, x, y);
        lemma_avoid(r, f, s);
        assert(s2(f.a) == (f.fa)(x, y));
        assert(s2(f.b) == (f.fb)(x, y));
        assert(eval_term(t, s) == (eval_term(r, s) && lok(l, x, y)));
        assert(eval_term(t, s2) == (eval_term(r, s) && lok(l, (f.fa)(x, y), (f.fb)(x, y))));
        let p = pre_term(t, f);
        assert(p.len() == c.len());
        assert forall|j: int| 0 <= j < c.len() implies eval_term(#[trigger] p[j], s) == (eval_term(r, s) && lok(c[j], x, y)) by {
            assert(p[j] == r + lits(c[j], f));
            lemma_eval_concat(r, lits(c[j], f), s);
            lemma_lits(c[j], f, s);
        }
        if eval_dnf(p, s) {
            let j = choose|j: int| 0 <= j < p.len() && eval_term(#[trigger] p[j], s);
            assert(lok(c[j], x, y));
        }
        if eval_term(t, s) || eval_term(t, s2) {
            assert(g(l, f, x, y));
            let j = choose|j: int| 0 <= j < c.len() && lok(#[trigger] c[j], x, y);
            assert(eval_term(p[j], s));
        }
        assert(lsize(l) == ind(has_any(t, f.a)) + ind(has_any(t, f.b)));
        assert forall|j: int| 0 <= j < p.len() implies (#[trigger] p[j]).len() <= t.len() by {
            assert(p[j] == r + lits(c[j], f));
            lemma_lits(c[j], f, s);
        }
    }
}

// ---------------------------------------------------------------- pre-image of a DNF
pub open spec fn pre_dnf(d: Dnf, f: Step) -> Dnf
    decreases d.len(),
{
    if d.len() == 0 { seq![] } else { pre_dnf(d.drop_last(), f) + pre_term(d.last(), f) }
}

/// Lemma K: F or F o f stays a DNF with terms of at most k literals.
pub proof fn lemma_k(d: Dnf, f: Step, k: nat, s: State)
    requires step_wf(f), max_len_le(d, k),
    ensures
        eval_dnf(pre_dnf(d, f), s) == (eval_dnf(d, s) || eval_dnf(d, apply(f, s))),
        max_len_le(pre_dnf(d, f), k),
    decreases d.len(),
{
    if d.len() > 0 {
        let d2 = d.drop_last();
        let t = d.last();
        assert(d[d.len() - 1] == t);
        assert(max_len_le(d2, k)) by { assert forall|i: int| 0 <= i < d2.len() implies (#[trigger] d2[i]).len() <= k by { assert(d2[i] == d[i]); } }
        lemma_k(d2, f, k, s);
        lemma_k_term(t, f, s);
        let p2 = pre_dnf(d2, f);
        let pt = pre_term(t, f);
        let p = p2 + pt;
        assert(pre_dnf(d, f) == p);
        assert forall|i: int| 0 <= i < p.len() implies (#[trigger] p[i]).len() <= k by {
            if i < p2.len() { assert(p[i] == p2[i]); } else { assert(p[i] == pt[i - p2.len()]); }
        }
        // eval over concatenation and over drop_last
        assert forall|q: State| #[trigger] eval_dnf(d, q) == (eval_dnf(d2, q) || eval_term(t, q)) by {
            if eval_dnf(d, q) {
                let i = choose|i: int| 0 <= i < d.len() && eval_term(#[trigger] d[i], q);
                if i < d2.len() { assert(d2[i] == d[i]); }
            }
            if eval_dnf(d2, q) {
                let i = choose|i: int| 0 <= i < d2.len() && eval_term(#[trigger] d2[i], q);
                assert(d[i] == d2[i]);
            }
        }
        assert(eval_dnf(p, s) == (eval_dnf(p2, s) || eval_dnf(pt, s))) by {
            if eval_dnf(p, s) {
                let i = choose|i: int| 0 <= i < p.len() && eval_term(#[trigger] p[i], s);
                if i < p2.len() { assert(p[i] == p2[i]); } else { assert(p[i] == pt[i - p2.len()]); }
            }
            if eval_dnf(p2, s) {
                let i = choose|i: int| 0 <= i < p2.len() && eval_term(#[trigger] p2[i], s);
                assert(p[i] == p2[i]);
            }
            if eval_dnf(pt, s) {
                let i = choose|i: int| 0 <= i < pt.len() && eval_term(#[trigger] pt[i], s);
                assert(p[p2.len() + i] == pt[i]);
            }
        }
        let s2 = apply(f, s);
        assert(eval_dnf(d, s2) == (eval_dnf(d2, s2) || eval_term(t, s2)));
    }
}

// ---------------------------------------------------------------- subsequence reachability and the algorithm
/// Some subsequence of u (each step kept or deleted) takes s into a state satisfying d.
pub open spec fn reach(s: State, u: Seq<Step>, d: Dnf) -> bool
    decreases u.len(),
{
    if u.len() == 0 { eval_dnf(d, s) } else { reach(s, u.drop_first(), d) || reach(apply(u[0], s), u.drop_first(), d) }
}

/// The run of u with keep-mask m (m[i] = step i kept).
pub open spec fn run_mask(s: State, u: Seq<Step>, m: Seq<bool>) -> State
    decreases u.len(),
{
    if u.len() == 0 || m.len() == 0 { s } else {
        run_mask(if m[0] { apply(u[0], s) } else { s }, u.drop_first(), m.drop_first())
    }
}

/// reach is exactly "some deletion set reaches d".
pub proof fn lemma_reach_mask(s: State, u: Seq<Step>, d: Dnf)
    ensures reach(s, u, d) == exists|m: Seq<bool>| m.len() == u.len() && #[trigger] eval_dnf(d, run_mask(s, u, m)),
    decreases u.len(),
{
    if u.len() == 0 {
        if reach(s, u, d) { let m: Seq<bool> = seq![]; assert(run_mask(s, u, m) == s); }
    } else {
        let u2 = u.drop_first();
        lemma_reach_mask(s, u2, d);
        lemma_reach_mask(apply(u[0], s), u2, d);
        if reach(s, u, d) {
            if reach(s, u2, d) {
                let m2 = choose|m: Seq<bool>| m.len() == u2.len() && #[trigger] eval_dnf(d, run_mask(s, u2, m));
                let m = seq![false] + m2;
                assert(m.drop_first() == m2);
                assert(eval_dnf(d, run_mask(s, u, m)));
            } else {
                let m2 = choose|m: Seq<bool>| m.len() == u2.len() && #[trigger] eval_dnf(d, run_mask(apply(u[0], s), u2, m));
                let m = seq![true] + m2;
                assert(m.drop_first() == m2);
                assert(eval_dnf(d, run_mask(s, u, m)));
            }
        }
        if exists|m: Seq<bool>| m.len() == u.len() && #[trigger] eval_dnf(d, run_mask(s, u, m)) {
            let m = choose|m: Seq<bool>| m.len() == u.len() && #[trigger] eval_dnf(d, run_mask(s, u, m));
            let m2 = m.drop_first();
            if m[0] {
                assert(eval_dnf(d, run_mask(apply(u[0], s), u2, m2)));
            } else {
                assert(eval_dnf(d, run_mask(s, u2, m2)));
            }
        }
    }
}

pub open spec fn all_wf(u: Seq<Step>) -> bool { forall|i: int| 0 <= i < u.len() ==> step_wf(#[trigger] u[i]) }

/// The backward predicate F_{i-1} = F_i or F_i o f_i.
pub open spec fn back(u: Seq<Step>, d: Dnf) -> Dnf
    decreases u.len(),
{
    if u.len() == 0 { d } else { pre_dnf(back(u.drop_first(), d), u[0]) }
}

/// Algorithm correctness: the backward predicate decides subsequence reachability, and it stays a disjunction of
/// terms of at most k literals (k = 3 for M8's swap target).
pub proof fn thm_back(u: Seq<Step>, d: Dnf, k: nat)
    requires all_wf(u), max_len_le(d, k),
    ensures
        max_len_le(back(u, d), k),
        forall|s: State| #[trigger] eval_dnf(back(u, d), s) == reach(s, u, d),
    decreases u.len(),
{
    if u.len() > 0 {
        let u2 = u.drop_first();
        assert(all_wf(u2)) by { assert forall|i: int| 0 <= i < u2.len() implies step_wf(#[trigger] u2[i]) by { assert(u2[i] == u[i + 1]); } }
        assert(step_wf(u[0]));
        thm_back(u2, d, k);
        let b2 = back(u2, d);
        assert forall|s: State| #[trigger] eval_dnf(back(u, d), s) == reach(s, u, d) by {
            lemma_k(b2, u[0], k, s);
        }
        lemma_k(b2, u[0], k, |c: int| false);
    }
}


// ---------------------------------------------------------------- M8 section 1: one swap reduces to reachability
pub open spec fn reach_p(s: State, u: Seq<Step>, p: spec_fn(State) -> bool) -> bool
    decreases u.len(),
{
    if u.len() == 0 { p(s) } else { reach_p(s, u.drop_first(), p) || reach_p(apply(u[0], s), u.drop_first(), p) }
}

pub proof fn lemma_reach_p_mask(s: State, u: Seq<Step>, p: spec_fn(State) -> bool)
    ensures reach_p(s, u, p) == exists|m: Seq<bool>| m.len() == u.len() && #[trigger] p(run_mask(s, u, m)),
    decreases u.len(),
{
    if u.len() == 0 {
        if reach_p(s, u, p) { let m: Seq<bool> = seq![]; assert(run_mask(s, u, m) == s); }
    } else {
        let u2 = u.drop_first();
        lemma_reach_p_mask(s, u2, p);
        lemma_reach_p_mask(apply(u[0], s), u2, p);
        if reach_p(s, u, p) {
            if reach_p(s, u2, p) {
                let m2 = choose|m: Seq<bool>| m.len() == u2.len() && #[trigger] p(run_mask(s, u2, m));
                let m = seq![false] + m2;
                assert(m.drop_first() == m2);
                assert(p(run_mask(s, u, m)));
            } else {
                let m2 = choose|m: Seq<bool>| m.len() == u2.len() && #[trigger] p(run_mask(apply(u[0], s), u2, m));
                let m = seq![true] + m2;
                assert(m.drop_first() == m2);
                assert(p(run_mask(s, u, m)));
            }
        }
        if exists|m: Seq<bool>| m.len() == u.len() && #[trigger] p(run_mask(s, u, m)) {
            let m = choose|m: Seq<bool>| m.len() == u.len() && #[trigger] p(run_mask(s, u, m));
            let m2 = m.drop_first();
            if m[0] { assert(p(run_mask(apply(u[0], s), u2, m2))); } else { assert(p(run_mask(s, u2, m2))); }
        }
    }
}

/// The pair p;q run with keep bits kp, kq.
pub open spec fn pair(s: State, p: Step, q: Step, kp: bool, kq: bool) -> State {
    let s1 = if kp { apply(p, s) } else { s };
    if kq { apply(q, s1) } else { s1 }
}

/// H1 = u y z v, H2 = u z y v. A deletion set is a label set: mu on u, ky, kz on y and z, mv on v; both histories
/// read the same bits for the same labels.
pub open spec fn fin1(s0: State, u: Seq<Step>, y: Step, z: Step, v: Seq<Step>, mu: Seq<bool>, ky: bool, kz: bool, mv: Seq<bool>) -> State {
    run_mask(pair(run_mask(s0, u, mu), y, z, ky, kz), v, mv)
}
pub open spec fn fin2(s0: State, u: Seq<Step>, y: Step, z: Step, v: Seq<Step>, mu: Seq<bool>, ky: bool, kz: bool, mv: Seq<bool>) -> State {
    run_mask(pair(run_mask(s0, u, mu), z, y, kz, ky), v, mv)
}

/// Deletion-equivalence under whole-state observation.
pub open spec fn same(s0: State, u: Seq<Step>, y: Step, z: Step, v: Seq<Step>, mu: Seq<bool>, ky: bool, kz: bool, mv: Seq<bool>) -> bool {
    forall|c: int| #[trigger] fin1(s0, u, y, z, v, mu, ky, kz, mv)(c) == fin2(s0, u, y, z, v, mu, ky, kz, mv)(c)
}
pub open spec fn sim_i(s0: State, u: Seq<Step>, y: Step, z: Step, v: Seq<Step>) -> bool {
    forall|mu: Seq<bool>, ky: bool, kz: bool, mv: Seq<bool>| mu.len() == u.len() && mv.len() == v.len() ==>
        #[trigger] same(s0, u, y, z, v, mu, ky, kz, mv)
}

/// B: the states where y;z and z;y disagree on some cell.
pub open spec fn bad(y: Step, z: Step) -> spec_fn(State) -> bool {
    |s: State| exists|c: int| #[trigger] apply(z, apply(y, s))(c) != apply(y, apply(z, s))(c)
}

pub proof fn lemma_run_mask_all_false(s: State, v: Seq<Step>, mv: Seq<bool>)
    requires forall|i: int| 0 <= i < mv.len() ==> !(#[trigger] mv[i]),
    ensures run_mask(s, v, mv) == s,
    decreases v.len(),
{
    if v.len() > 0 && mv.len() > 0 {
        let m2 = mv.drop_first();
        assert(!mv[0]);
        assert forall|i: int| 0 <= i < m2.len() implies !(#[trigger] m2[i]) by { assert(m2[i] == mv[i + 1]); }
        lemma_run_mask_all_false(s, v.drop_first(), m2);
    }
}

/// M8 section 1: H1 ~I H2 iff no subsequence of u reaches B.
pub proof fn thm_swap(s0: State, u: Seq<Step>, y: Step, z: Step, v: Seq<Step>)
    ensures sim_i(s0, u, y, z, v) == !reach_p(s0, u, bad(y, z)),
{
    let b = bad(y, z);
    lemma_reach_p_mask(s0, u, b);
    if reach_p(s0, u, b) {
        let mu = choose|m: Seq<bool>| m.len() == u.len() && #[trigger] b(run_mask(s0, u, m));
        let x = run_mask(s0, u, mu);
        let c = choose|c: int| #[trigger] apply(z, apply(y, x))(c) != apply(y, apply(z, x))(c);
        let mv = Seq::new(v.len(), |i: int| false);
        lemma_run_mask_all_false(pair(x, y, z, true, true), v, mv);
        lemma_run_mask_all_false(pair(x, z, y, true, true), v, mv);
        assert(fin1(s0, u, y, z, v, mu, true, true, mv)(c) != fin2(s0, u, y, z, v, mu, true, true, mv)(c));
        assert(!same(s0, u, y, z, v, mu, true, true, mv));
    } else {
        assert forall|mu: Seq<bool>, ky: bool, kz: bool, mv: Seq<bool>| mu.len() == u.len() && mv.len() == v.len() implies
            #[trigger] same(s0, u, y, z, v, mu, ky, kz, mv) by {
            let x = run_mask(s0, u, mu);
            assert(!b(x));
            let p1 = pair(x, y, z, ky, kz);
            let p2 = pair(x, z, y, kz, ky);
            assert(p1 =~= p2);
        }
    }
}

} // verus!

fn main() {}
