// M15 obligation 1: Lemma K's backward algorithm over DEDUPLICATED dense terms, with a machine-checked bound on the
// number of distinct terms ((2N+1)^k, i.e. O((2N)^3) for k = 3), the same exactness theorem as M10's lemmak.rs, and
// the bad-swap set B = {s : z(y(s)) != y(z(s))} built as an explicit DNF of width <= 3.
// Scope: proven-over-model (binding disclosed). Model: N Boolean cells 0..N-1 (a state is int -> bool; cells
// outside 0..N are never read), a step writes <= 2 cells a != b in 0..N as any function of those two, a term is a
// dense partial assignment (Seq<Option<bool>> of length N), a predicate is a list of terms (DNF).
use vstd::prelude::*;

verus! {

pub type State = spec_fn(int) -> bool;
pub type Term = Seq<Option<bool>>;
pub type Dnf = Seq<Term>;

pub struct Step {
    pub a: int,
    pub b: int,
    pub fa: spec_fn(bool, bool) -> bool,
    pub fb: spec_fn(bool, bool) -> bool,
}

pub open spec fn step_wf(f: Step, n: nat) -> bool { f.a != f.b && 0 <= f.a < n && 0 <= f.b < n }

pub open spec fn apply(f: Step, s: State) -> State {
    |c: int| if c == f.a { (f.fa)(s(f.a), s(f.b)) } else if c == f.b { (f.fb)(s(f.a), s(f.b)) } else { s(c) }
}

pub open spec fn ok(o: Option<bool>, x: bool) -> bool {
    match o { Option::None => true, Option::Some(v) => x == v }
}

pub open spec fn eval_term(t: Term, s: State) -> bool {
    forall|i: int| 0 <= i < t.len() ==> ok(#[trigger] t[i], s(i))
}

pub open spec fn eval_dnf(d: Dnf, s: State) -> bool {
    exists|i: int| 0 <= i < d.len() && eval_term(#[trigger] d[i], s)
}

pub open spec fn osize(o: Option<bool>) -> nat { match o { Option::None => 0, Option::Some(_) => 1 } }

/// Width of a term: the number of cells it fixes.
pub open spec fn wd(t: Term) -> nat
    decreases t.len(),
{
    if t.len() == 0 { 0 } else { wd(t.drop_last()) + osize(t.last()) }
}

pub open spec fn wf_dnf(d: Dnf, n: nat, k: nat) -> bool {
    forall|i: int| 0 <= i < d.len() ==> (#[trigger] d[i]).len() == n && wd(d[i]) <= k
}

proof fn lemma_wd_update(t: Term, i: int, x: Option<bool>)
    requires 0 <= i < t.len(),
    ensures wd(t.update(i, x)) + osize(t[i]) == wd(t) + osize(x),
    decreases t.len(),
{
    let t2 = t.update(i, x);
    if i == t.len() - 1 {
        assert(t2.drop_last() =~= t.drop_last());
    } else {
        lemma_wd_update(t.drop_last(), i, x);
        assert(t2.drop_last() =~= t.drop_last().update(i, x));
    }
}

// ---------------------------------------------------------------- the local (two-cell) cover, as in lemmak.rs
pub type Loc = (Option<bool>, Option<bool>);

pub open spec fn lsize(l: Loc) -> nat { osize(l.0) + osize(l.1) }

pub open spec fn lok(l: Loc, x: bool, y: bool) -> bool { ok(l.0, x) && ok(l.1, y) }

pub open spec fn g(l: Loc, f: Step, x: bool, y: bool) -> bool {
    lok(l, x, y) || lok(l, (f.fa)(x, y), (f.fb)(x, y))
}

pub open spec fn mt(l: Loc, f: Step, x: bool, y: bool) -> Seq<Loc> {
    if g(l, f, x, y) { seq![(Option::Some(x), Option::Some(y))] } else { seq![] }
}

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
        cover(l, f).len() <= 4,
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

// ---------------------------------------------------------------- pre-image of one dense term
pub open spec fn put(t: Term, f: Step, lc: Loc) -> Term { t.update(f.a, lc.0).update(f.b, lc.1) }

pub open spec fn pre_term(t: Term, f: Step) -> Dnf {
    cover((t[f.a], t[f.b]), f).map(|j: int, lc: Loc| put(t, f, lc))
}

proof fn lemma_put_eval(t: Term, f: Step, lc: Loc, s: State, n: nat)
    requires step_wf(f, n), t.len() == n,
    ensures
        eval_term(put(t, f, lc), s) == (eval_term(put(t, f, (Option::None, Option::None)), s) && lok(lc, s(f.a), s(f.b))),
        put(t, f, lc).len() == n,
        wd(put(t, f, lc)) + lsize((t[f.a], t[f.b])) == wd(t) + lsize(lc),
{
    let p = put(t, f, lc);
    let r = put(t, f, (Option::None, Option::None));
    if eval_term(p, s) {
        assert(ok(p[f.a], s(f.a)));
        assert(ok(p[f.b], s(f.b)));
        assert forall|i: int| 0 <= i < r.len() implies ok(#[trigger] r[i], s(i)) by {
            if i != f.a && i != f.b { assert(r[i] == p[i]); }
        }
    }
    if eval_term(r, s) && lok(lc, s(f.a), s(f.b)) {
        assert forall|i: int| 0 <= i < p.len() implies ok(#[trigger] p[i], s(i)) by {
            if i != f.a && i != f.b { assert(r[i] == p[i]); }
        }
    }
    lemma_wd_update(t, f.a, lc.0);
    let t1 = t.update(f.a, lc.0);
    lemma_wd_update(t1, f.b, lc.1);
    assert(t1[f.b] == t[f.b]);
}

proof fn lemma_term_split(t: Term, f: Step, s: State, n: nat)
    requires step_wf(f, n), t.len() == n,
    ensures
        eval_term(t, s) == (eval_term(put(t, f, (Option::None, Option::None)), s) && lok((t[f.a], t[f.b]), s(f.a), s(f.b))),
        eval_term(put(t, f, (Option::None, Option::None)), apply(f, s)) == eval_term(put(t, f, (Option::None, Option::None)), s),
{
    let l: Loc = (t[f.a], t[f.b]);
    lemma_put_eval(t, f, l, s, n);
    assert(put(t, f, l) =~= t);
    let r = put(t, f, (Option::None, Option::None));
    let s2 = apply(f, s);
    assert forall|i: int| 0 <= i < r.len() implies ok(#[trigger] r[i], s2(i)) == ok(r[i], s(i)) by {}
    if eval_term(r, s) {
        assert forall|i: int| 0 <= i < r.len() implies ok(#[trigger] r[i], s2(i)) by {}
    }
    if eval_term(r, s2) {
        assert forall|i: int| 0 <= i < r.len() implies ok(#[trigger] r[i], s(i)) by { assert(ok(r[i], s2(i))); }
    }
}

/// Lemma K, one dense term.
pub proof fn lemma_k_term(t: Term, f: Step, s: State, n: nat, k: nat)
    requires step_wf(f, n), t.len() == n, wd(t) <= k,
    ensures
        eval_dnf(pre_term(t, f), s) == (eval_term(t, s) || eval_term(t, apply(f, s))),
        wf_dnf(pre_term(t, f), n, k),
        pre_term(t, f).len() <= 4,
{
    let s2 = apply(f, s);
    let l: Loc = (t[f.a], t[f.b]);
    let c = cover(l, f);
    let x = s(f.a);
    let y = s(f.b);
    let r = put(t, f, (Option::None, Option::None));
    lemma_cover(l, f, x, y);
    lemma_term_split(t, f, s, n);
    lemma_term_split(t, f, s2, n);
    assert(s2(f.a) == (f.fa)(x, y));
    assert(s2(f.b) == (f.fb)(x, y));
    assert(put(t, f, (Option::None, Option::None)) == r);
    // r is the same term evaluated at s2: its value at s2 equals its value at s
    assert(eval_term(t, s2) == (eval_term(r, s) && lok(l, (f.fa)(x, y), (f.fb)(x, y))));
    let p = pre_term(t, f);
    assert(p.len() == c.len());
    assert forall|j: int| 0 <= j < c.len() implies eval_term(#[trigger] p[j], s) == (eval_term(r, s) && lok(c[j], x, y)) by {
        assert(p[j] == put(t, f, c[j]));
        lemma_put_eval(t, f, c[j], s, n);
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
    assert forall|j: int| 0 <= j < p.len() implies (#[trigger] p[j]).len() == n && wd(p[j]) <= k by {
        assert(p[j] == put(t, f, c[j]));
        lemma_put_eval(t, f, c[j], s, n);
    }
}

// ---------------------------------------------------------------- pre-image of a DNF
pub open spec fn pre_dnf(d: Dnf, f: Step) -> Dnf
    decreases d.len(),
{
    if d.len() == 0 { seq![] } else { pre_dnf(d.drop_last(), f) + pre_term(d.last(), f) }
}

proof fn lemma_eval_concat(p: Dnf, q: Dnf, s: State)
    ensures eval_dnf(p + q, s) == (eval_dnf(p, s) || eval_dnf(q, s)),
{
    let pq = p + q;
    if eval_dnf(pq, s) {
        let i = choose|i: int| 0 <= i < pq.len() && eval_term(#[trigger] pq[i], s);
        if i < p.len() { assert(pq[i] == p[i]); } else { assert(pq[i] == q[i - p.len()]); }
    }
    if eval_dnf(p, s) {
        let i = choose|i: int| 0 <= i < p.len() && eval_term(#[trigger] p[i], s);
        assert(pq[i] == p[i]);
    }
    if eval_dnf(q, s) {
        let i = choose|i: int| 0 <= i < q.len() && eval_term(#[trigger] q[i], s);
        assert(pq[p.len() + i] == q[i]);
    }
}

proof fn lemma_eval_drop_last(d: Dnf, s: State)
    requires d.len() > 0,
    ensures eval_dnf(d, s) == (eval_dnf(d.drop_last(), s) || eval_term(d.last(), s)),
{
    assert(d =~= d.drop_last() + seq![d.last()]);
    lemma_eval_concat(d.drop_last(), seq![d.last()], s);
    let one: Dnf = seq![d.last()];
    if eval_dnf(one, s) { let i = choose|i: int| 0 <= i < one.len() && eval_term(#[trigger] one[i], s); }
    if eval_term(d.last(), s) { assert(eval_term(one[0], s)); }
}

pub proof fn lemma_k(d: Dnf, f: Step, n: nat, k: nat, s: State)
    requires step_wf(f, n), wf_dnf(d, n, k),
    ensures
        eval_dnf(pre_dnf(d, f), s) == (eval_dnf(d, s) || eval_dnf(d, apply(f, s))),
        wf_dnf(pre_dnf(d, f), n, k),
        pre_dnf(d, f).len() <= 4 * d.len(),
    decreases d.len(),
{
    if d.len() > 0 {
        let d2 = d.drop_last();
        let t = d.last();
        assert(d[d.len() - 1] == t);
        assert(wf_dnf(d2, n, k)) by { assert forall|i: int| 0 <= i < d2.len() implies (#[trigger] d2[i]).len() == n && wd(d2[i]) <= k by { assert(d2[i] == d[i]); } }
        lemma_k(d2, f, n, k, s);
        lemma_k_term(t, f, s, n, k);
        let p2 = pre_dnf(d2, f);
        let pt = pre_term(t, f);
        let p = p2 + pt;
        assert(pre_dnf(d, f) == p);
        assert forall|i: int| 0 <= i < p.len() implies (#[trigger] p[i]).len() == n && wd(p[i]) <= k by {
            if i < p2.len() { assert(p[i] == p2[i]); } else { assert(p[i] == pt[i - p2.len()]); }
        }
        lemma_eval_concat(p2, pt, s);
        lemma_eval_drop_last(d, s);
        lemma_eval_drop_last(d, apply(f, s));
    }
}

// ---------------------------------------------------------------- deduplication
pub open spec fn dd(d: Dnf) -> Dnf
    decreases d.len(),
{
    if d.len() == 0 { d } else {
        let r = dd(d.drop_last());
        if r.contains(d.last()) { r } else { r.push(d.last()) }
    }
}

pub proof fn lemma_dd(d: Dnf)
    ensures
        dd(d).no_duplicates(),
        forall|t: Term| #[trigger] dd(d).contains(t) <==> d.contains(t),
        dd(d).len() <= d.len(),
    decreases d.len(),
{
    if d.len() > 0 {
        let d2 = d.drop_last();
        lemma_dd(d2);
        let r = dd(d2);
        let x = d.last();
        assert forall|t: Term| d.contains(t) <==> (d2.contains(t) || t == x) by {
            if d.contains(t) {
                let i = choose|i: int| 0 <= i < d.len() && d[i] == t;
                if i < d2.len() { assert(d2[i] == d[i]); }
            }
            if d2.contains(t) {
                let i = choose|i: int| 0 <= i < d2.len() && d2[i] == t;
                assert(d[i] == d2[i]);
            }
            if t == x { assert(d[d.len() - 1] == x); }
        }
        if !r.contains(x) {
            let r2 = r.push(x);
            assert forall|t: Term| r2.contains(t) <==> (r.contains(t) || t == x) by {
                if r2.contains(t) {
                    let i = choose|i: int| 0 <= i < r2.len() && r2[i] == t;
                    if i < r.len() { assert(r2[i] == r[i]); }
                }
                if r.contains(t) {
                    let i = choose|i: int| 0 <= i < r.len() && r[i] == t;
                    assert(r2[i] == r[i]);
                }
                if t == x { assert(r2[r.len() as int] == x); }
            }
            assert forall|i: int, j: int| 0 <= i < r2.len() && 0 <= j < r2.len() && i != j implies r2[i] != r2[j] by {
                if i < r.len() && j < r.len() {
                    assert(r2[i] == r[i] && r2[j] == r[j]);
                } else if i < r.len() {
                    assert(r2[i] == r[i]);
                    assert(r.contains(r2[i]));
                } else {
                    assert(r2[j] == r[j]);
                    assert(r.contains(r2[j]));
                }
            }
        }
    }
}

pub proof fn lemma_dd_eval(d: Dnf, s: State, n: nat, k: nat)
    ensures
        eval_dnf(dd(d), s) == eval_dnf(d, s),
        wf_dnf(d, n, k) ==> wf_dnf(dd(d), n, k),
{
    lemma_dd(d);
    let r = dd(d);
    if eval_dnf(r, s) {
        let i = choose|i: int| 0 <= i < r.len() && eval_term(#[trigger] r[i], s);
        assert(r.contains(r[i]));
        assert(d.contains(r[i]));
        let j = choose|j: int| 0 <= j < d.len() && d[j] == r[i];
        assert(eval_term(d[j], s));
    }
    if eval_dnf(d, s) {
        let i = choose|i: int| 0 <= i < d.len() && eval_term(#[trigger] d[i], s);
        assert(d.contains(d[i]));
        assert(r.contains(d[i]));
        let j = choose|j: int| 0 <= j < r.len() && r[j] == d[i];
        assert(eval_term(r[j], s));
    }
    if wf_dnf(d, n, k) {
        assert forall|i: int| 0 <= i < r.len() implies (#[trigger] r[i]).len() == n && wd(r[i]) <= k by {
            assert(r.contains(r[i]));
            let j = choose|j: int| 0 <= j < d.len() && d[j] == r[i];
        }
    }
}

// ---------------------------------------------------------------- the counting bound
/// All dense terms of length l and width <= w, enumerated.
pub open spec fn all(l: nat, w: nat) -> Dnf
    decreases l,
{
    if l == 0 { seq![Seq::<Option<bool>>::empty()] } else {
        let none = all((l - 1) as nat, w).map_values(|t: Term| t.push(Option::None));
        if w == 0 { none } else {
            let sub = all((l - 1) as nat, (w - 1) as nat);
            none + sub.map_values(|t: Term| t.push(Option::Some(true))) + sub.map_values(|t: Term| t.push(Option::Some(false)))
        }
    }
}

pub open spec fn cnt(l: nat, w: nat) -> nat
    decreases l,
{
    if l == 0 { 1 } else if w == 0 { cnt((l - 1) as nat, w) } else { cnt((l - 1) as nat, w) + 2 * cnt((l - 1) as nat, (w - 1) as nat) }
}

pub open spec fn pw(b: nat, e: nat) -> nat
    decreases e,
{
    if e == 0 { 1 } else { b * pw(b, (e - 1) as nat) }
}

proof fn lemma_all_len(l: nat, w: nat)
    ensures all(l, w).len() == cnt(l, w),
    decreases l,
{
    if l > 0 {
        lemma_all_len((l - 1) as nat, w);
        if w > 0 { lemma_all_len((l - 1) as nat, (w - 1) as nat); }
    }
}

proof fn lemma_all_complete(t: Term, w: nat)
    requires wd(t) <= w,
    ensures all(t.len(), w).contains(t),
    decreases t.len(),
{
    let l = t.len();
    if l == 0 {
        assert(t =~= Seq::<Option<bool>>::empty());
        assert(all(0, w)[0] == t);
    } else {
        let t2 = t.drop_last();
        assert(t =~= t2.push(t.last()));
        let none = all((l - 1) as nat, w).map_values(|t: Term| t.push(Option::None));
        match t.last() {
            Option::None => {
                lemma_all_complete(t2, w);
                let a2 = all((l - 1) as nat, w);
                let i = choose|i: int| 0 <= i < a2.len() && a2[i] == t2;
                assert(none[i] == t);
                if w == 0 { assert(all(l, w)[i] == t); } else {
                    let sub = all((l - 1) as nat, (w - 1) as nat);
                    let a = none + sub.map_values(|t: Term| t.push(Option::Some(true))) + sub.map_values(|t: Term| t.push(Option::Some(false)));
                    assert(a[i] == t);
                }
            },
            Option::Some(v) => {
                assert(w > 0);
                lemma_all_complete(t2, (w - 1) as nat);
                let sub = all((l - 1) as nat, (w - 1) as nat);
                let i = choose|i: int| 0 <= i < sub.len() && sub[i] == t2;
                let mt = sub.map_values(|t: Term| t.push(Option::Some(true)));
                let mf = sub.map_values(|t: Term| t.push(Option::Some(false)));
                let a = none + mt + mf;
                if v { assert(a[none.len() + i] == t); } else { assert(a[none.len() + mt.len() + i] == t); }
            },
        }
    }
}

proof fn lemma_pw_mono(a: nat, b: nat, e: nat)
    requires a <= b,
    ensures pw(a, e) <= pw(b, e),
    decreases e,
{
    if e > 0 {
        lemma_pw_mono(a, b, (e - 1) as nat);
        let x = pw(a, (e - 1) as nat);
        let y = pw(b, (e - 1) as nat);
        assert(a * x <= b * y) by (nonlinear_arith) requires a <= b, x <= y;
    }
}

proof fn lemma_cnt_bound(l: nat, w: nat)
    ensures cnt(l, w) <= pw(2 * l + 1, w),
    decreases l,
{
    if l == 0 {
        lemma_pw_mono(1, 1, w);
        assert(pw(1, w) == 1) by { lemma_pw_one(w); }
    } else if w == 0 {
        lemma_cnt_bound((l - 1) as nat, w);
    } else {
        let l1 = (l - 1) as nat;
        let w1 = (w - 1) as nat;
        lemma_cnt_bound(l1, w);
        lemma_cnt_bound(l1, w1);
        lemma_pw_mono(2 * l1 + 1, 2 * l + 1, w1);
        let p = pw(2 * l1 + 1, w1);
        let q = pw(2 * l + 1, w1);
        assert(pw(2 * l1 + 1, w) == (2 * l1 + 1) * p);
        assert(pw(2 * l + 1, w) == (2 * l + 1) * q);
        assert((2 * l1 + 1) * p + 2 * p <= (2 * l + 1) * q) by (nonlinear_arith) requires p <= q, l == l1 + 1;
    }
}

proof fn lemma_pw_one(e: nat)
    ensures pw(1, e) == 1,
    decreases e,
{
    if e > 0 { lemma_pw_one((e - 1) as nat); }
}

/// The bound: a duplicate-free list of length-n terms of width <= k has at most cnt(n, k) <= (2n+1)^k entries.
pub proof fn thm_count(d: Dnf, n: nat, k: nat)
    requires d.no_duplicates(), wf_dnf(d, n, k),
    ensures d.len() <= cnt(n, k), cnt(n, k) <= pw(2 * n + 1, k),
{
    let a = all(n, k);
    lemma_all_len(n, k);
    lemma_cnt_bound(n, k);
    d.unique_seq_to_set();
    a.lemma_cardinality_of_set();
    assert forall|t: Term| d.to_set().contains(t) implies a.to_set().contains(t) by {
        let i = choose|i: int| 0 <= i < d.len() && d[i] == t;
        lemma_all_complete(t, k);
    }
    assert(d.to_set().subset_of(a.to_set()));
    vstd::set_lib::lemma_len_subset(d.to_set(), a.to_set());
}

// ---------------------------------------------------------------- reachability and the deduplicated algorithm
pub open spec fn reach(s: State, u: Seq<Step>, d: Dnf) -> bool
    decreases u.len(),
{
    if u.len() == 0 { eval_dnf(d, s) } else { reach(s, u.drop_first(), d) || reach(apply(u[0], s), u.drop_first(), d) }
}

pub open spec fn all_wf(u: Seq<Step>, n: nat) -> bool { forall|i: int| 0 <= i < u.len() ==> step_wf(#[trigger] u[i], n) }

/// F_{i-1} = dedup(F_i or F_i o f_i).
pub open spec fn back_dd(u: Seq<Step>, d: Dnf) -> Dnf
    decreases u.len(),
{
    if u.len() == 0 { dd(d) } else { dd(pre_dnf(back_dd(u.drop_first(), d), u[0])) }
}

/// Terms generated before deduplication, summed over all steps: the work of the algorithm.
pub open spec fn work(u: Seq<Step>, d: Dnf) -> nat
    decreases u.len(),
{
    if u.len() == 0 { d.len() } else { work(u.drop_first(), d) + pre_dnf(back_dd(u.drop_first(), d), u[0]).len() }
}

/// Exactness + the polynomial bound: the deduplicated backward predicate decides subsequence reachability, every
/// intermediate predicate is duplicate-free with at most (2N+1)^k terms of width <= k, and the total number of
/// generated terms is at most |d| + 4 n (2N+1)^k.
pub proof fn thm_back_dd(u: Seq<Step>, d: Dnf, n: nat, k: nat)
    requires all_wf(u, n), wf_dnf(d, n, k),
    ensures
        wf_dnf(back_dd(u, d), n, k),
        back_dd(u, d).no_duplicates(),
        back_dd(u, d).len() <= pw(2 * n + 1, k),
        work(u, d) <= d.len() + 4 * u.len() * pw(2 * n + 1, k),
        forall|s: State| #[trigger] eval_dnf(back_dd(u, d), s) == reach(s, u, d),
    decreases u.len(),
{
    let m = pw(2 * n + 1, k);
    if u.len() == 0 {
        lemma_dd(d);
        lemma_dd_eval(d, |c: int| false, n, k);
        assert forall|s: State| #[trigger] eval_dnf(back_dd(u, d), s) == reach(s, u, d) by { lemma_dd_eval(d, s, n, k); }
        thm_count(back_dd(u, d), n, k);
    } else {
        let u2 = u.drop_first();
        assert(all_wf(u2, n)) by { assert forall|i: int| 0 <= i < u2.len() implies step_wf(#[trigger] u2[i], n) by { assert(u2[i] == u[i + 1]); } }
        assert(step_wf(u[0], n));
        thm_back_dd(u2, d, n, k);
        let b2 = back_dd(u2, d);
        let p = pre_dnf(b2, u[0]);
        lemma_k(b2, u[0], n, k, |c: int| false);
        lemma_dd(p);
        lemma_dd_eval(p, |c: int| false, n, k);
        assert forall|s: State| #[trigger] eval_dnf(back_dd(u, d), s) == reach(s, u, d) by {
            lemma_k(b2, u[0], n, k, s);
            lemma_dd_eval(p, s, n, k);
        }
        thm_count(back_dd(u, d), n, k);
        let w2 = work(u2, d);
        let l2 = u2.len();
        assert(w2 + p.len() <= d.len() + 4 * u.len() * m) by (nonlinear_arith)
            requires w2 <= d.len() + 4 * l2 * m, p.len() <= 4 * b2.len(), b2.len() <= m, u.len() == l2 + 1;
    }
}

// ---------------------------------------------------------------- B as a width-<=3 DNF
pub open spec fn none_n(n: nat) -> Term { Seq::new(n, |i: int| Option::<bool>::None) }

/// All full assignments to the cells cs (over the all-None term of length n).
pub open spec fn full(cs: Seq<int>, n: nat) -> Dnf
    decreases cs.len(),
{
    if cs.len() == 0 { seq![none_n(n)] } else {
        let r = full(cs.drop_last(), n);
        let c = cs.last();
        r.map_values(|t: Term| t.update(c, Option::Some(true))) + r.map_values(|t: Term| t.update(c, Option::Some(false)))
    }
}

pub open spec fn in_cs(cs: Seq<int>, c: int) -> bool { cs.contains(c) }

pub open spec fn cells_ok(cs: Seq<int>, n: nat) -> bool { forall|i: int| 0 <= i < cs.len() ==> 0 <= #[trigger] cs[i] < n }

/// The state a full term stands for (cells it does not fix read false).
pub open spec fn st(t: Term) -> State { |c: int| 0 <= c < t.len() && t[c] == Option::Some(true) }

pub open spec fn agree(s: State, s2: State, cs: Seq<int>) -> bool { forall|i: int| 0 <= i < cs.len() ==> s(#[trigger] cs[i]) == s2(cs[i]) }

proof fn lemma_full(cs: Seq<int>, n: nat)
    requires cells_ok(cs, n),
    ensures
        wf_dnf(full(cs, n), n, cs.len()),
        forall|i: int, c: int| 0 <= i < full(cs, n).len() && 0 <= c < n ==>
            (#[trigger] full(cs, n)[i][c] is Some <==> cs.contains(c)),
        forall|i: int, s: State| 0 <= i < full(cs, n).len() && #[trigger] eval_term(full(cs, n)[i], s) ==> agree(s, st(full(cs, n)[i]), cs),
        forall|s: State| #[trigger] eval_dnf(full(cs, n), s),
    decreases cs.len(),
{
    let fl = full(cs, n);
    if cs.len() == 0 {
        let t0 = none_n(n);
        assert(wd(t0) == 0) by { lemma_wd_none(n); }
        assert forall|s: State| #[trigger] eval_dnf(fl, s) by {
            assert(eval_term(fl[0], s));
        }
    } else {
        let cs2 = cs.drop_last();
        let c = cs.last();
        assert(cells_ok(cs2, n)) by { assert forall|i: int| 0 <= i < cs2.len() implies 0 <= #[trigger] cs2[i] < n by { assert(cs2[i] == cs[i]); } }
        assert(0 <= c < n) by { assert(cs[cs.len() - 1] == c); }
        lemma_full(cs2, n);
        let r = full(cs2, n);
        let mt = r.map_values(|t: Term| t.update(c, Option::Some(true)));
        let mf = r.map_values(|t: Term| t.update(c, Option::Some(false)));
        assert(fl == mt + mf);
        assert forall|x: int| cs.contains(x) <==> (cs2.contains(x) || x == c) by {
            if cs.contains(x) { let i = choose|i: int| 0 <= i < cs.len() && cs[i] == x; if i < cs2.len() { assert(cs2[i] == cs[i]); } }
            if cs2.contains(x) { let i = choose|i: int| 0 <= i < cs2.len() && cs2[i] == x; assert(cs[i] == cs2[i]); }
            if x == c { assert(cs[cs.len() - 1] == c); }
        }
        // shape of each entry
        assert forall|i: int| 0 <= i < fl.len() implies exists|j: int, v: bool| 0 <= j < r.len() && #[trigger] fl[i] == r[j].update(c, Option::Some(v)) by {
            if i < mt.len() { assert(fl[i] == r[i].update(c, Option::Some(true))); } else { assert(fl[i] == r[i - mt.len()].update(c, Option::Some(false))); }
        }
        assert forall|i: int| 0 <= i < fl.len() implies (#[trigger] fl[i]).len() == n && wd(fl[i]) <= cs.len() by {
            let (j, v) = choose|j: int, v: bool| 0 <= j < r.len() && #[trigger] fl[i] == r[j].update(c, Option::Some(v));
            lemma_wd_update(r[j], c, Option::Some(v));
        }
        assert forall|i: int, x: int| 0 <= i < fl.len() && 0 <= x < n implies (#[trigger] fl[i][x] is Some <==> cs.contains(x)) by {
            let (j, v) = choose|j: int, v: bool| 0 <= j < r.len() && #[trigger] fl[i] == r[j].update(c, Option::Some(v));
        }
        assert forall|i: int, s: State| 0 <= i < fl.len() && #[trigger] eval_term(fl[i], s) implies agree(s, st(fl[i]), cs) by {
            let (j, v) = choose|j: int, v: bool| 0 <= j < r.len() && #[trigger] fl[i] == r[j].update(c, Option::Some(v));
            let t = fl[i];
            assert forall|y: int| 0 <= y < cs.len() implies s(#[trigger] cs[y]) == st(t)(cs[y]) by {
                let x = cs[y];
                assert(ok(t[x], s(x)));
                assert(cs.contains(x));
                assert(t[x] is Some);
            }
        }
        assert forall|s: State| #[trigger] eval_dnf(fl, s) by {
            assert(eval_dnf(r, s));
            let j = choose|j: int| 0 <= j < r.len() && #[trigger] eval_term(r[j], s);
            let t = r[j].update(c, Option::Some(s(c)));
            let i = if s(c) { j } else { mt.len() + j };
            assert(fl[i] == t);
            assert forall|x: int| 0 <= x < t.len() implies ok(#[trigger] t[x], s(x)) by {
                if x != c { assert(ok(r[j][x], s(x))); }
            }
        }
    }
}

proof fn lemma_wd_none(n: nat)
    ensures wd(none_n(n)) == 0,
    decreases n,
{
    if n > 0 {
        lemma_wd_none((n - 1) as nat);
        assert(none_n(n).drop_last() =~= none_n((n - 1) as nat));
    }
}

/// Any predicate that reads only the cells cs is the DNF filter(full(cs), P o st), of width <= |cs|.
pub open spec fn dnf_of(p: spec_fn(State) -> bool, cs: Seq<int>, n: nat) -> Dnf {
    full(cs, n).filter(|t: Term| p(st(t)))
}

pub open spec fn local(p: spec_fn(State) -> bool, cs: Seq<int>) -> bool {
    forall|s: State, s2: State| agree(s, s2, cs) ==> p(s) == p(s2)
}

pub proof fn thm_dnf_of(p: spec_fn(State) -> bool, cs: Seq<int>, n: nat)
    requires cells_ok(cs, n), local(p, cs),
    ensures
        wf_dnf(dnf_of(p, cs, n), n, cs.len()),
        forall|s: State| #[trigger] eval_dnf(dnf_of(p, cs, n), s) == p(s),
{
    let fl = full(cs, n);
    let pr = |t: Term| p(st(t));
    let d = fl.filter(pr);
    lemma_full(cs, n);
    assert forall|i: int| 0 <= i < d.len() implies (#[trigger] d[i]).len() == n && wd(d[i]) <= cs.len() by {
        fl.lemma_filter_contains_rev(pr, d[i]);
        assert(d.contains(d[i]));
    }
    assert forall|s: State| #[trigger] eval_dnf(d, s) == p(s) by {
        if eval_dnf(d, s) {
            let i = choose|i: int| 0 <= i < d.len() && eval_term(#[trigger] d[i], s);
            assert(d.contains(d[i]));
            fl.lemma_filter_contains_rev(pr, d[i]);
            let j = choose|j: int| 0 <= j < fl.len() && fl[j] == d[i];
            assert(agree(s, st(fl[j]), cs));
        }
        if p(s) {
            assert(eval_dnf(fl, s));
            let j = choose|j: int| 0 <= j < fl.len() && #[trigger] eval_term(fl[j], s);
            assert(agree(s, st(fl[j]), cs));
            assert(pr(fl[j]));
            fl.lemma_filter_contains(pr, j);
            let i = choose|i: int| 0 <= i < d.len() && d[i] == fl[j];
            assert(eval_term(d[i], s));
        }
    }
}

pub open spec fn bad(y: Step, z: Step) -> spec_fn(State) -> bool {
    |s: State| exists|c: int| #[trigger] apply(z, apply(y, s))(c) != apply(y, apply(z, s))(c)
}

pub open spec fn overlap(y: Step, z: Step) -> bool { z.a == y.a || z.a == y.b || z.b == y.a || z.b == y.b }

/// The <= 3 cells B reads when y and z overlap.
pub open spec fn bcells(y: Step, z: Step) -> Seq<int> {
    seq![y.a, y.b, if z.a == y.a || z.a == y.b { z.b } else { z.a }]
}

pub open spec fn bad_dnf(y: Step, z: Step, n: nat) -> Dnf {
    if overlap(y, z) { dnf_of(bad(y, z), bcells(y, z), n) } else { seq![] }
}

proof fn lemma_apply_agree(f: Step, s: State, s2: State, cs: Seq<int>)
    requires agree(s, s2, cs), cs.contains(f.a), cs.contains(f.b),
    ensures agree(apply(f, s), apply(f, s2), cs),
{
    let ia = choose|i: int| 0 <= i < cs.len() && cs[i] == f.a;
    let ib = choose|i: int| 0 <= i < cs.len() && cs[i] == f.b;
    assert(s(cs[ia]) == s2(cs[ia]));
    assert(s(cs[ib]) == s2(cs[ib]));
}

/// B is exactly a DNF of width <= 3 over the n cells.
pub proof fn thm_bad_dnf(y: Step, z: Step, n: nat)
    requires step_wf(y, n), step_wf(z, n),
    ensures
        wf_dnf(bad_dnf(y, z, n), n, 2),
        forall|s: State| #[trigger] eval_dnf(bad_dnf(y, z, n), s) == bad(y, z)(s),
{
    if overlap(y, z) {
        let cs = bcells(y, z);
        assert(cs[0] == y.a && cs[1] == y.b);
        assert(cs.contains(y.a) && cs.contains(y.b));
        assert(cs.contains(z.a) && cs.contains(z.b)) by {
            if z.a == y.a || z.a == y.b { assert(cs[2] == z.b); } else { assert(cs[2] == z.a); }
        }
        assert(cells_ok(cs, n));
        assert forall|s: State, s2: State| agree(s, s2, cs) implies bad(y, z)(s) == bad(y, z)(s2) by {
            lemma_apply_agree(y, s, s2, cs);
            lemma_apply_agree(z, s, s2, cs);
            lemma_apply_agree(z, apply(y, s), apply(y, s2), cs);
            lemma_apply_agree(y, apply(z, s), apply(z, s2), cs);
            if bad(y, z)(s) {
                let c = choose|c: int| #[trigger] apply(z, apply(y, s))(c) != apply(y, apply(z, s))(c);
                if !cs.contains(c) { assert(false); }
                let i = choose|i: int| 0 <= i < cs.len() && cs[i] == c;
                assert(apply(z, apply(y, s2))(cs[i]) != apply(y, apply(z, s2))(cs[i]));
            }
            if bad(y, z)(s2) {
                let c = choose|c: int| #[trigger] apply(z, apply(y, s2))(c) != apply(y, apply(z, s2))(c);
                if !cs.contains(c) { assert(false); }
                let i = choose|i: int| 0 <= i < cs.len() && cs[i] == c;
                assert(apply(z, apply(y, s))(cs[i]) != apply(y, apply(z, s))(cs[i]));
            }
        }
        thm_dnf_of(bad(y, z), cs, n);
    } else {
        assert forall|s: State| #[trigger] eval_dnf(bad_dnf(y, z, n), s) == bad(y, z)(s) by {
            assert(apply(z, apply(y, s)) =~= apply(y, apply(z, s)));
        }
    }
}

// ---------------------------------------------------------------- the one-swap test, end to end
pub open spec fn reach_p(s: State, u: Seq<Step>, p: spec_fn(State) -> bool) -> bool
    decreases u.len(),
{
    if u.len() == 0 { p(s) } else { reach_p(s, u.drop_first(), p) || reach_p(apply(u[0], s), u.drop_first(), p) }
}

proof fn lemma_reach_eq(s: State, u: Seq<Step>, d: Dnf, p: spec_fn(State) -> bool)
    requires forall|q: State| #[trigger] eval_dnf(d, q) == p(q),
    ensures reach(s, u, d) == reach_p(s, u, p),
    decreases u.len(),
{
    if u.len() > 0 {
        lemma_reach_eq(s, u.drop_first(), d, p);
        lemma_reach_eq(apply(u[0], s), u.drop_first(), d, p);
    }
}

/// "Does some subsequence of u reach B?" is answered by one evaluation of a duplicate-free DNF of at most
/// (2N+1)^3 terms, each of width <= 3, built with at most 4 |u| (2N+1)^3 generated terms in total.
pub proof fn thm_swap_query(s0: State, u: Seq<Step>, y: Step, z: Step, n: nat)
    requires all_wf(u, n), step_wf(y, n), step_wf(z, n),
    ensures
        eval_dnf(back_dd(u, bad_dnf(y, z, n)), s0) == reach_p(s0, u, bad(y, z)),
        back_dd(u, bad_dnf(y, z, n)).len() <= pw(2 * n + 1, 3),
        wf_dnf(back_dd(u, bad_dnf(y, z, n)), n, 3),
{
    let b = bad_dnf(y, z, n);
    thm_bad_dnf(y, z, n);
    thm_back_dd(u, b, n, 3);
    lemma_reach_eq(s0, u, b, bad(y, z));
}

} // verus!

fn main() {}
