// M15 obligation 2: spike M13's closure theorem, machine-checked for a general domain d and footprint k.
// Scope: proven-over-model (binding disclosed). Model: cells are all integers (unboundedly many), a state maps
// every cell to a value in 0..d, a step is a footprint S (k distinct cells) and a local map f : D^k -> D^k; the
// step's deletion regression is psi_f(P) = P or P o f ("skip or apply"). A cylinder is a finite set of cells with
// a value on each; its width is the number of cells. D_s = predicates that are unions of cylinders of width <= s
// (C1(P) <= s), quantified over valid states only.
// Proved: (if) W(f) ==> every D_s is closed under psi_f; (only if) if every D_s is closed under psi_f then W(f).
// So: W(f) <==> (forall s. D_s closed under psi_f). Plus the witness a := b and c (d = 2, k = 3) fails both.
use vstd::prelude::*;
use vstd::set_lib::*;
use vstd::relations::injective_on;

verus! {

pub type State = spec_fn(int) -> int;

pub struct Cyl { pub dom: Set<int>, pub v: spec_fn(int) -> int }

pub open spec fn valid(s: State, d: nat) -> bool { forall|c: int| 0 <= #[trigger] s(c) < d }

pub open spec fn in_cyl(t: Cyl, s: State) -> bool { forall|c: int| t.dom.contains(c) ==> s(c) == (t.v)(c) }

pub open spec fn cyl_ok(t: Cyl, w: nat) -> bool { t.dom.finite() && t.dom.len() <= w }

/// P is a union of cylinders of width <= w (over valid states): every point of P has a certificate.
pub open spec fn in_d(p: spec_fn(State) -> bool, w: nat, d: nat) -> bool {
    forall|s: State| valid(s, d) && #[trigger] p(s) ==> exists|t: Cyl| #[trigger] cert(t, p, s, w, d)
}

pub open spec fn cert(t: Cyl, p: spec_fn(State) -> bool, s: State, w: nat, d: nat) -> bool {
    cyl_ok(t, w) && in_cyl(t, s) && forall|z: State| valid(z, d) && #[trigger] in_cyl(t, z) ==> p(z)
}

// ---------------------------------------------------------------- local side
pub type Loc = Seq<int>;

pub open spec fn lvalid(x: Loc, k: nat, d: nat) -> bool { x.len() == k && forall|j: int| 0 <= j < k ==> 0 <= #[trigger] x[j] < d }

pub open spec fn f_ok(f: spec_fn(Loc) -> Loc, k: nat, d: nat) -> bool { forall|x: Loc| lvalid(x, k, d) ==> lvalid(#[trigger] f(x), k, d) }

pub open spec fn lin(t: Cyl, x: Loc) -> bool { forall|j: int| t.dom.contains(j) ==> x[j] == (t.v)(j) }

pub open spec fn ldom(t: Cyl, k: nat) -> bool { t.dom.finite() && forall|j: int| t.dom.contains(j) ==> 0 <= j < k }

/// Q_{f,A,alpha}(x) = [x_A = alpha] or [f(x)_A = alpha], alpha given as a local cylinder with domain A.
pub open spec fn q(f: spec_fn(Loc) -> Loc, al: Cyl, x: Loc) -> bool { lin(al, x) || lin(al, f(x)) }

/// pi is a local certificate of width <= |A| for x inside Q.
pub open spec fn lcert(pi: Cyl, f: spec_fn(Loc) -> Loc, al: Cyl, x: Loc, k: nat, d: nat) -> bool {
    ldom(pi, k) && pi.dom.len() <= al.dom.len() + 1 && lin(pi, x)
        && forall|z: Loc| lvalid(z, k, d) && #[trigger] lin(pi, z) ==> q(f, al, z)
}

/// M13's criterion W: C1(Q_{f,A,alpha}) <= |A| for every non-empty proper A (the cases A = {} and A = S always hold).
pub open spec fn w_crit(f: spec_fn(Loc) -> Loc, k: nat, d: nat) -> bool {
    forall|al: Cyl, x: Loc| ldom(al, k) && 0 < al.dom.len() < k && lvalid(x, k, d) && #[trigger] q(f, al, x) ==>
        exists|pi: Cyl| #[trigger] lcert(pi, f, al, x, k, d)
}

// ---------------------------------------------------------------- the step
pub open spec fn fp_ok(sq: Seq<int>, k: nat) -> bool { sq.len() == k && sq.no_duplicates() }

pub open spec fn pos(sq: Seq<int>, c: int) -> int { choose|j: int| 0 <= j < sq.len() && sq[j] == c }

pub open spec fn loc(s: State, sq: Seq<int>) -> Loc { Seq::new(sq.len(), |j: int| s(sq[j])) }

pub open spec fn apply(sq: Seq<int>, f: spec_fn(Loc) -> Loc, s: State) -> State {
    |c: int| if sq.contains(c) { f(loc(s, sq))[pos(sq, c)] } else { s(c) }
}

pub open spec fn psi(p: spec_fn(State) -> bool, sq: Seq<int>, f: spec_fn(Loc) -> Loc) -> spec_fn(State) -> bool {
    |s: State| p(s) || p(apply(sq, f, s))
}

proof fn lemma_pos(sq: Seq<int>, j: int)
    requires sq.no_duplicates(), 0 <= j < sq.len(),
    ensures pos(sq, sq[j]) == j, sq.contains(sq[j]),
{
    assert(sq.contains(sq[j]));
    let i = pos(sq, sq[j]);
}

proof fn lemma_apply_at(sq: Seq<int>, f: spec_fn(Loc) -> Loc, s: State, j: int)
    requires sq.no_duplicates(), 0 <= j < sq.len(),
    ensures apply(sq, f, s)(sq[j]) == f(loc(s, sq))[j],
{
    lemma_pos(sq, j);
}

proof fn lemma_apply_valid(sq: Seq<int>, f: spec_fn(Loc) -> Loc, s: State, k: nat, d: nat)
    requires fp_ok(sq, k), f_ok(f, k, d), valid(s, d),
    ensures valid(apply(sq, f, s), d), lvalid(loc(s, sq), k, d),
{
    let x = loc(s, sq);
    assert(lvalid(x, k, d));
    assert(lvalid(f(x), k, d));
    assert forall|c: int| 0 <= #[trigger] apply(sq, f, s)(c) < d by {
        if sq.contains(c) {
            let j = pos(sq, c);
            assert(0 <= f(x)[j] < d);
        } else {
            assert(0 <= s(c) < d);
        }
    }
}

// ---------------------------------------------------------------- cardinality helpers
pub open spec fn img(sq: Seq<int>, a: Set<int>) -> Set<int> { a.map(|j: int| sq[j]) }

proof fn lemma_img(sq: Seq<int>, a: Set<int>, k: nat)
    requires fp_ok(sq, k), forall|j: int| a.contains(j) ==> 0 <= j < k,
    ensures a.finite(), img(sq, a).finite(), img(sq, a).len() == a.len(),
        forall|c: int| img(sq, a).contains(c) <==> exists|j: int| a.contains(j) && sq[j] == c,
{
    lemma_int_range(0, k as int);
    assert(a.subset_of(set_int_range(0, k as int)));
    lemma_set_subset_finite(set_int_range(0, k as int), a);
    let fj = |j: int| sq[j];
    assert(injective_on(fj, a)) by {
        assert forall|x1: int, x2: int| a.contains(x1) && a.contains(x2) && #[trigger] fj(x1) == #[trigger] fj(x2) implies x1 == x2 by {}
    }
    lemma_map_size(a, img(sq, a), fj);
    assert forall|c: int| img(sq, a).contains(c) <==> exists|j: int| a.contains(j) && sq[j] == c by {
        if exists|j: int| a.contains(j) && sq[j] == c {
            let j = choose|j: int| a.contains(j) && sq[j] == c;
            assert(fj(j) == c);
        }
    }
}

pub open spec fn sset(sq: Seq<int>) -> Set<int> { Set::new(|c: int| sq.contains(c)) }

/// The positions of S that a set of cells fixes.
pub open spec fn posset(sq: Seq<int>, dm: Set<int>) -> Set<int> { Set::new(|j: int| 0 <= j < sq.len() && dm.contains(sq[j])) }

proof fn lemma_posset(sq: Seq<int>, dm: Set<int>, k: nat)
    requires fp_ok(sq, k), dm.finite(),
    ensures posset(sq, dm).finite(), posset(sq, dm).len() + dm.difference(sset(sq)).len() == dm.len(),
        img(sq, posset(sq, dm)) == dm.intersect(sset(sq)),
{
    let a = posset(sq, dm);
    lemma_img(sq, a, k);
    assert(img(sq, a) =~= dm.intersect(sset(sq))) by {
        assert forall|c: int| dm.intersect(sset(sq)).contains(c) implies img(sq, a).contains(c) by {
            let j = choose|j: int| 0 <= j < sq.len() && sq[j] == c;
            assert(a.contains(j));
        }
    }
    assert(sset(sq).finite()) by {
        vstd::seq_lib::seq_to_set_is_finite(sq);
        assert(sset(sq) =~= sq.to_set());
    }
    lemma_set_difference_len(dm, sset(sq));
}

// ---------------------------------------------------------------- the closure theorem, 'if' direction
pub open spec fn alpha_of(sq: Seq<int>, t: Cyl) -> Cyl { Cyl { dom: posset(sq, t.dom), v: |j: int| (t.v)(sq[j]) } }

pub open spec fn full_of(x: Loc, k: nat) -> Cyl { Cyl { dom: set_int_range(0, k as int), v: |j: int| x[j] } }

pub open spec fn empty_cyl() -> Cyl { Cyl { dom: Set::empty(), v: |j: int| 0int } }

/// The regressed certificate R and lift(pi).
pub open spec fn glue(sq: Seq<int>, t: Cyl, pi: Cyl) -> Cyl {
    Cyl {
        dom: t.dom.difference(sset(sq)).union(img(sq, pi.dom)),
        v: |c: int| if sq.contains(c) { (pi.v)(pos(sq, c)) } else { (t.v)(c) },
    }
}

/// The local certificate exists for every A, assuming W (A = {} and A = S are handled here).
proof fn lemma_local_cert(f: spec_fn(Loc) -> Loc, al: Cyl, x: Loc, k: nat, d: nat) -> (pi: Cyl)
    requires w_crit(f, k, d), ldom(al, k), lvalid(x, k, d), q(f, al, x),
    ensures lcert(pi, f, al, x, k, d),
{
    if al.dom.len() == 0 {
        let pi = empty_cyl();
        assert(al.dom =~= Set::<int>::empty()) by { lemma_set_empty_equivalency_len(al.dom); }
        assert forall|z: Loc| lvalid(z, k, d) && #[trigger] lin(pi, z) implies q(f, al, z) by {}
        assert(pi.dom.len() == 0);
        pi
    } else if al.dom.len() >= k {
        let pi = full_of(x, k);
        lemma_int_range(0, k as int);
        assert forall|z: Loc| lvalid(z, k, d) && #[trigger] lin(pi, z) implies q(f, al, z) by {
            assert(z =~= x) by { assert forall|j: int| 0 <= j < k implies z[j] == x[j] by { assert(pi.dom.contains(j)); } }
        }
        pi
    } else {
        choose|pi: Cyl| #[trigger] lcert(pi, f, al, x, k, d)
    }
}

pub proof fn thm_closure_if(p: spec_fn(State) -> bool, sq: Seq<int>, f: spec_fn(Loc) -> Loc, k: nat, d: nat, w: nat)
    requires fp_ok(sq, k), f_ok(f, k, d), w_crit(f, k, d), in_d(p, w, d),
    ensures in_d(psi(p, sq, f), w, d),
{
    let pp = psi(p, sq, f);
    assert forall|s: State| valid(s, d) && #[trigger] pp(s) implies exists|t: Cyl| #[trigger] cert(t, pp, s, w, d) by {
        if p(s) {
            let t = choose|t: Cyl| #[trigger] cert(t, p, s, w, d);
            assert(cert(t, pp, s, w, d));
        } else {
            let y = apply(sq, f, s);
            lemma_apply_valid(sq, f, s, k, d);
            assert(p(y));
            let t = choose|t: Cyl| #[trigger] cert(t, p, y, w, d);
            let t2 = lemma_regress(p, sq, f, k, d, w, s, t);
            assert(cert(t2, pp, s, w, d));
        }
    }
}

proof fn lemma_regress(p: spec_fn(State) -> bool, sq: Seq<int>, f: spec_fn(Loc) -> Loc, k: nat, d: nat, w: nat, s: State, t: Cyl) -> (t2: Cyl)
    requires fp_ok(sq, k), f_ok(f, k, d), w_crit(f, k, d), valid(s, d), cert(t, p, apply(sq, f, s), w, d),
    ensures cert(t2, psi(p, sq, f), s, w, d),
{
    let y = apply(sq, f, s);
    let x = loc(s, sq);
    lemma_apply_valid(sq, f, s, k, d);
    let al = alpha_of(sq, t);
    lemma_posset(sq, t.dom, k);
    assert(ldom(al, k));
    // f(x) is in alpha
    assert(lin(al, f(x))) by {
        assert forall|j: int| al.dom.contains(j) implies f(x)[j] == (al.v)(j) by {
            lemma_apply_at(sq, f, s, j);
        }
    }
    let pi = lemma_local_cert(f, al, x, k, d);
    let t2 = glue(sq, t, pi);
    let r = t.dom.difference(sset(sq));
    lemma_img(sq, pi.dom, k);
    assert(sset(sq).finite()) by { vstd::seq_lib::seq_to_set_is_finite(sq); assert(sset(sq) =~= sq.to_set()); }
    lemma_set_difference_len(t.dom, sset(sq));
    assert(r.disjoint(img(sq, pi.dom))) by {
        assert forall|c: int| r.contains(c) implies !img(sq, pi.dom).contains(c) by {
            if img(sq, pi.dom).contains(c) {
                let j = choose|j: int| pi.dom.contains(j) && sq[j] == c;
                assert(sq.contains(sq[j]));
            }
        }
    }
    lemma_set_disjoint_lens(r, img(sq, pi.dom));
    assert(r.finite());
    assert(t2.dom.len() <= w);
    // s is in t2
    assert(in_cyl(t2, s)) by {
        assert forall|c: int| t2.dom.contains(c) implies s(c) == (t2.v)(c) by {
            if sq.contains(c) {
                assert(img(sq, pi.dom).contains(c));
                let j = choose|j: int| pi.dom.contains(j) && sq[j] == c;
                lemma_pos(sq, j);
                assert(x[j] == (pi.v)(j));
            } else {
                assert(y(c) == s(c));
            }
        }
    }
    // t2 is inside psi(p)
    assert forall|z: State| valid(z, d) && #[trigger] in_cyl(t2, z) implies psi(p, sq, f)(z) by {
        let xz = loc(z, sq);
        lemma_apply_valid(sq, f, z, k, d);
        assert(lin(pi, xz)) by {
            assert forall|j: int| pi.dom.contains(j) implies xz[j] == (pi.v)(j) by {
                lemma_pos(sq, j);
                assert(img(sq, pi.dom).contains(sq[j])) by { assert(sq[j] == sq[j]); }
                assert(t2.dom.contains(sq[j]));
            }
        }
        assert(q(f, al, xz));
        if lin(al, xz) {
            assert(in_cyl(t, z)) by {
                assert forall|c: int| t.dom.contains(c) implies z(c) == (t.v)(c) by {
                    if sq.contains(c) {
                        let j = choose|j: int| 0 <= j < sq.len() && sq[j] == c;
                        assert(al.dom.contains(j));
                        assert(xz[j] == z(sq[j]));
                    } else {
                        assert(t2.dom.contains(c));
                        assert(z(c) == (t2.v)(c));
                    }
                }
            }
            assert(p(z));
        } else {
            let yz = apply(sq, f, z);
            assert(in_cyl(t, yz)) by {
                assert forall|c: int| t.dom.contains(c) implies yz(c) == (t.v)(c) by {
                    if sq.contains(c) {
                        let j = choose|j: int| 0 <= j < sq.len() && sq[j] == c;
                        assert(al.dom.contains(j));
                        lemma_apply_at(sq, f, z, j);
                    } else {
                        assert(t2.dom.contains(c));
                        assert(z(c) == (t2.v)(c));
                    }
                }
            }
            assert(p(yz));
        }
    }
    t2
}

// ---------------------------------------------------------------- the 'only if' direction (at s = |A|)
/// The global cylinder [x_{S restricted to A} = alpha].
pub open spec fn lift(sq: Seq<int>, al: Cyl) -> Cyl { Cyl { dom: img(sq, al.dom), v: |c: int| (al.v)(pos(sq, c)) } }

pub open spec fn cylp(t: Cyl) -> spec_fn(State) -> bool { |s: State| in_cyl(t, s) }

/// Embed a local state into a global one (cells off S read x[0]).
pub open spec fn emb(sq: Seq<int>, x: Loc, base: State) -> State { |c: int| if sq.contains(c) { x[pos(sq, c)] } else { base(c) } }

proof fn lemma_emb(sq: Seq<int>, x: Loc, base: State, k: nat, d: nat)
    requires fp_ok(sq, k), lvalid(x, k, d), valid(base, d),
    ensures valid(emb(sq, x, base), d), loc(emb(sq, x, base), sq) == x,
{
    let e = emb(sq, x, base);
    assert forall|c: int| 0 <= #[trigger] e(c) < d by {
        if sq.contains(c) { let j = choose|j: int| 0 <= j < sq.len() && sq[j] == c; lemma_pos(sq, j); }
    }
    assert(loc(e, sq) =~= x) by {
        assert forall|j: int| 0 <= j < k implies loc(e, sq)[j] == x[j] by { lemma_pos(sq, j); }
    }
}

proof fn lemma_lift_in(sq: Seq<int>, al: Cyl, s: State, k: nat)
    requires fp_ok(sq, k), ldom(al, k),
    ensures in_cyl(lift(sq, al), s) == lin(al, loc(s, sq)),
{
    lemma_img(sq, al.dom, k);
    let x = loc(s, sq);
    if in_cyl(lift(sq, al), s) {
        assert forall|j: int| al.dom.contains(j) implies x[j] == (al.v)(j) by {
            lemma_pos(sq, j);
            assert(al.dom.contains(j) && sq[j] == sq[j]);
            assert(img(sq, al.dom).contains(sq[j]));
            let lp = lift(sq, al);
            assert(lp.dom.contains(sq[j]));
            assert(in_cyl(lp, s));
            assert(s(sq[j]) == (lp.v)(sq[j]));
            assert(x[j] == s(sq[j]));
        }
    }
    if lin(al, x) {
        assert forall|c: int| lift(sq, al).dom.contains(c) implies s(c) == (lift(sq, al).v)(c) by {
            assert(img(sq, al.dom).contains(c));
            let j = choose|j: int| al.dom.contains(j) && sq[j] == c;
            lemma_pos(sq, j);
            assert(x[j] == s(sq[j]));
            assert(x[j] == (al.v)(j));
        }
    }
}

pub open spec fn closed_all(sq: Seq<int>, f: spec_fn(Loc) -> Loc, d: nat) -> bool {
    forall|p: spec_fn(State) -> bool, w: nat| #[trigger] in_d(p, w, d) ==> in_d(psi(p, sq, f), w, d)
}

pub proof fn thm_closure_only_if(sq: Seq<int>, f: spec_fn(Loc) -> Loc, k: nat, d: nat)
    requires fp_ok(sq, k), f_ok(f, k, d), closed_all(sq, f, d),
    ensures w_crit(f, k, d),
{
    assert forall|al: Cyl, x: Loc| ldom(al, k) && 0 < al.dom.len() < k && lvalid(x, k, d) && #[trigger] q(f, al, x) implies
        exists|pi: Cyl| #[trigger] lcert(pi, f, al, x, k, d) by {
        lemma_img(sq, al.dom, k);
        let lp = lift(sq, al);
        let p = cylp(lp);
        let w = al.dom.len();
        // p is in D_w: its own cylinder is a certificate
        assert(in_d(p, w, d)) by {
            assert forall|s: State| valid(s, d) && #[trigger] p(s) implies exists|t: Cyl| #[trigger] cert(t, p, s, w, d) by {
                assert(cert(lp, p, s, w, d));
            }
        }
        assert(in_d(psi(p, sq, f), w, d));
        let base: State = |c: int| x[0];
        assert(valid(base, d)) by { assert forall|c: int| 0 <= #[trigger] base(c) < d by { assert(0 <= x[0] < d); } }
        let xs = emb(sq, x, base);
        lemma_emb(sq, x, base, k, d);
        lemma_lift_in(sq, al, xs, k);
        lemma_lift_in(sq, al, apply(sq, f, xs), k);
        lemma_apply_valid(sq, f, xs, k, d);
        assert(loc(apply(sq, f, xs), sq) =~= f(x)) by {
            assert forall|j: int| 0 <= j < k implies loc(apply(sq, f, xs), sq)[j] == f(x)[j] by { lemma_apply_at(sq, f, xs, j); }
        }
        assert(psi(p, sq, f)(xs));
        let t = choose|t: Cyl| #[trigger] cert(t, psi(p, sq, f), xs, w, d);
        // project t onto S
        let pi = Cyl { dom: posset(sq, t.dom), v: |j: int| (t.v)(sq[j]) };
        lemma_posset(sq, t.dom, k);
        assert(pi.dom.len() <= w);
        assert(lin(pi, x)) by {
            assert forall|j: int| pi.dom.contains(j) implies x[j] == (pi.v)(j) by { lemma_pos(sq, j); }
        }
        assert forall|z: Loc| lvalid(z, k, d) && #[trigger] lin(pi, z) implies q(f, al, z) by {
            let zs = emb(sq, z, xs);
            lemma_emb(sq, z, xs, k, d);
            assert(in_cyl(t, zs)) by {
                assert forall|c: int| t.dom.contains(c) implies zs(c) == (t.v)(c) by {
                    if sq.contains(c) {
                        let j = choose|j: int| 0 <= j < sq.len() && sq[j] == c;
                        lemma_pos(sq, j);
                        assert(pi.dom.contains(j));
                    }
                }
            }
            assert(psi(p, sq, f)(zs));
            lemma_lift_in(sq, al, zs, k);
            lemma_lift_in(sq, al, apply(sq, f, zs), k);
            lemma_apply_valid(sq, f, zs, k, d);
            assert(loc(apply(sq, f, zs), sq) =~= f(z)) by {
                assert forall|j: int| 0 <= j < k implies loc(apply(sq, f, zs), sq)[j] == f(z)[j] by { lemma_apply_at(sq, f, zs, j); }
            }
        }
        assert(lcert(pi, f, al, x, k, d));
    }
}

/// M13 Lemma 1 over the model: W(f) iff every D_s is closed under skip-or-apply f.
pub proof fn thm_closure_iff(sq: Seq<int>, f: spec_fn(Loc) -> Loc, k: nat, d: nat)
    requires fp_ok(sq, k), f_ok(f, k, d),
    ensures w_crit(f, k, d) <==> closed_all(sq, f, d),
{
    if w_crit(f, k, d) {
        assert forall|p: spec_fn(State) -> bool, w: nat| #[trigger] in_d(p, w, d) implies in_d(psi(p, sq, f), w, d) by {
            thm_closure_if(p, sq, f, k, d, w);
        }
    }
    if closed_all(sq, f, d) { thm_closure_only_if(sq, f, k, d); }
}

/// Non-vacuity of W: the identity map on any footprint passes it (via the iff).
pub proof fn thm_id_w(sq: Seq<int>, k: nat, d: nat)
    requires fp_ok(sq, k),
    ensures w_crit(|x: Loc| x, k, d),
{
    let f = |x: Loc| x;
    assert forall|p: spec_fn(State) -> bool, w: nat| #[trigger] in_d(p, w, d) implies in_d(psi(p, sq, f), w, d) by {
        assert forall|s: State| #[trigger] psi(p, sq, f)(s) == p(s) by {
            assert(apply(sq, f, s) =~= s) by {
                assert forall|c: int| #[trigger] apply(sq, f, s)(c) == s(c) by {
                    if sq.contains(c) { let j = choose|j: int| 0 <= j < sq.len() && sq[j] == c; lemma_pos(sq, j); }
                }
            }
        }
        assert(psi(p, sq, f) =~= p);
    }
    thm_closure_iff(sq, f, k, d);
}

// ---------------------------------------------------------------- the AND witness: a := b and c fails W
pub open spec fn and_f() -> spec_fn(Loc) -> Loc {
    |x: Loc| seq![if x[1] == 1 && x[2] == 1 { 1int } else { 0int }, x[1], x[2]]
}

pub proof fn thm_and_not_w()
    ensures !w_crit(and_f(), 3, 2),
{
    let f = and_f();
    let al = Cyl { dom: set![0int], v: |j: int| 1int };
    let x: Loc = seq![0int, 1, 1];
    assert(al.dom.len() == 1);
    assert(ldom(al, 3));
    assert(lvalid(x, 3, 2));
    assert(f(x) =~= seq![1int, 1, 1]);
    assert(lin(al, f(x)));
    assert(q(f, al, x));
    if w_crit(f, 3, 2) {
        let pi = choose|pi: Cyl| #[trigger] lcert(pi, f, al, x, 3, 2);
        // pi has at most one cell, so it misses 1 or 2
        if pi.dom.contains(1) && pi.dom.contains(2) {
            assert(set![1int, 2int].subset_of(pi.dom));
            lemma_len_subset(set![1int, 2int], pi.dom);
            assert(set![1int, 2int].len() == 2) by {
                assert(set![1int, 2int] =~= set![1int].insert(2int));
            }
        }
        let z: Loc = if !pi.dom.contains(1) { seq![0int, 0, 1] } else { seq![0int, 1, 0] };
        assert(lin(pi, z)) by {
            assert forall|j: int| pi.dom.contains(j) implies z[j] == (pi.v)(j) by { assert(x[j] == (pi.v)(j)); }
        }
        assert(lvalid(z, 3, 2));
        assert(!lin(al, z)) by { assert(al.dom.contains(0)); }
        assert(!lin(al, f(z))) by { assert(al.dom.contains(0)); assert(f(z)[0] == 0); }
        assert(false);
    }
}

} // verus!

fn main() {}
