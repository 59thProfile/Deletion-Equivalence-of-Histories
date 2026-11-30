// M15 obligation 3: lift M8/M10's one-swap reduction to arbitrary pairs of histories (M5's B2 / BUBBLE), for label
// deletion with whole-state observation, machine-checked.
// Scope: proven-over-model (binding disclosed). Model: any state type S; a history is a duplicate-free sequence of
// labels; each label l carries a deterministic step g(l) : S -> S; a deletion set is a label set K, read identically
// by both histories (the LAB model); run applies the kept steps in the history's order. H1 ~I H2 iff H1, H2 are
// permutations of each other and run(H1, K) == run(H2, K) for every K.
// Proved: H1 ~I H2  <==>  bubble(H1, H2), where bubble moves H2's last label to the end of H1 by adjacent swaps,
// each checked with the one-swap query "no subsequence of the prefix reaches B(y, z)", then recurses. bubble makes at
// most |H|^2 such queries.
use vstd::prelude::*;

verus! {

pub open spec fn step_if<S>(g: spec_fn(int) -> spec_fn(S) -> S, s: S, l: int, k: Set<int>) -> S {
    if k.contains(l) { g(l)(s) } else { s }
}

pub open spec fn run<S>(g: spec_fn(int) -> spec_fn(S) -> S, s: S, h: Seq<int>, k: Set<int>) -> S
    decreases h.len(),
{
    if h.len() == 0 { s } else { step_if(g, run(g, s, h.drop_last(), k), h.last(), k) }
}

pub open spec fn perm(h1: Seq<int>, h2: Seq<int>) -> bool {
    h1.no_duplicates() && h2.no_duplicates() && h1.len() == h2.len() && forall|x: int| h1.contains(x) <==> h2.contains(x)
}

pub open spec fn sim<S>(g: spec_fn(int) -> spec_fn(S) -> S, s0: S, h1: Seq<int>, h2: Seq<int>) -> bool {
    perm(h1, h2) && forall|k: Set<int>| #[trigger] run(g, s0, h1, k) == run(g, s0, h2, k)
}

/// B(y, z): the states where y;z and z;y disagree.
pub open spec fn bad<S>(g: spec_fn(int) -> spec_fn(S) -> S, y: int, z: int, x: S) -> bool { g(z)(g(y)(x)) != g(y)(g(z)(x)) }

/// Some deletion set on u drives s0 into B(y, z).
pub open spec fn reach<S>(g: spec_fn(int) -> spec_fn(S) -> S, s0: S, u: Seq<int>, y: int, z: int) -> bool {
    exists|k: Set<int>| #[trigger] bad(g, y, z, run(g, s0, u, k))
}

pub open spec fn idx(h: Seq<int>, y: int) -> int { choose|i: int| 0 <= i < h.len() && h[i] == y }

pub open spec fn checks<S>(g: spec_fn(int) -> spec_fn(S) -> S, s0: S, a: Seq<int>, y: int, b: Seq<int>) -> bool {
    forall|t: int| 0 <= t < b.len() ==> !#[trigger] reach(g, s0, a + b.take(t), y, b[t])
}

pub open spec fn bubble<S>(g: spec_fn(int) -> spec_fn(S) -> S, s0: S, h1: Seq<int>, h2: Seq<int>) -> bool
    decreases h1.len(),
{
    if h1.len() == 0 { h2.len() == 0 } else if h2.len() == 0 || !h1.contains(h2.last()) { false } else {
        let y = h2.first();
        let i = idx(h1, y);
        let a = h1.take(i);
        let b = h1.skip(i + 1);
        checks(g, s0, a, y, b) && bubble(g, s0, a + b, h2.drop_last())
    }
}

/// Number of one-swap queries bubble issues.
pub open spec fn queries(h1: Seq<int>, h2: Seq<int>) -> nat
    decreases h1.len(),
{
    if h1.len() == 0 || h2.len() == 0 || !h1.contains(h2.last()) { 0 } else {
        let i = idx(h1, h2.last());
        (h1.len() - i - 1) as nat + queries(h1.take(i) + h1.skip(i + 1), h2.drop_last())
    }
}

// ---------------------------------------------------------------- run lemmas
pub proof fn lemma_run_concat<S>(g: spec_fn(int) -> spec_fn(S) -> S, s: S, p: Seq<int>, q: Seq<int>, k: Set<int>)
    ensures run(g, s, p + q, k) == run(g, run(g, s, p, k), q, k),
    decreases q.len(),
{
    if q.len() == 0 {
        assert(p + q =~= p);
    } else {
        assert((p + q).drop_last() =~= p + q.drop_last());
        lemma_run_concat(g, s, p, q.drop_last(), k);
    }
}

/// run reads K only on h's labels.
pub proof fn lemma_run_congr<S>(g: spec_fn(int) -> spec_fn(S) -> S, s: S, h: Seq<int>, k1: Set<int>, k2: Set<int>)
    requires forall|l: int| h.contains(l) ==> (k1.contains(l) == k2.contains(l)),
    ensures run(g, s, h, k1) == run(g, s, h, k2),
    decreases h.len(),
{
    if h.len() > 0 {
        let h2 = h.drop_last();
        assert forall|l: int| h2.contains(l) implies (k1.contains(l) == k2.contains(l)) by {
            let i = choose|i: int| 0 <= i < h2.len() && h2[i] == l;
            assert(h[i] == l);
        }
        lemma_run_congr(g, s, h2, k1, k2);
        assert(h.contains(h.last())) by { assert(h[h.len() - 1] == h.last()); }
    }
}

proof fn lemma_run_none<S>(g: spec_fn(int) -> spec_fn(S) -> S, s: S, h: Seq<int>, k: Set<int>)
    requires forall|l: int| h.contains(l) ==> !k.contains(l),
    ensures run(g, s, h, k) == s,
    decreases h.len(),
{
    if h.len() > 0 {
        let h2 = h.drop_last();
        assert forall|l: int| h2.contains(l) implies !k.contains(l) by {
            let i = choose|i: int| 0 <= i < h2.len() && h2[i] == l;
            assert(h[i] == l);
        }
        lemma_run_none(g, s, h2, k);
        assert(h.contains(h.last())) by { assert(h[h.len() - 1] == h.last()); }
    }
}

proof fn lemma_run_push<S>(g: spec_fn(int) -> spec_fn(S) -> S, s: S, h: Seq<int>, y: int, k: Set<int>)
    ensures run(g, s, h.push(y), k) == step_if(g, run(g, s, h, k), y, k),
{
    assert(h.push(y).drop_last() =~= h);
}

// ---------------------------------------------------------------- one legal swap is sound
proof fn lemma_swap_sound<S>(g: spec_fn(int) -> spec_fn(S) -> S, s0: S, u: Seq<int>, y: int, z: int, v: Seq<int>, k: Set<int>)
    requires !reach(g, s0, u, y, z),
    ensures run(g, s0, u + seq![y, z] + v, k) == run(g, s0, u + seq![z, y] + v, k),
{
    let x = run(g, s0, u, k);
    assert(!bad(g, y, z, x));
    lemma_run_concat(g, s0, u + seq![y, z], v, k);
    lemma_run_concat(g, s0, u + seq![z, y], v, k);
    lemma_run_concat(g, s0, u, seq![y, z], k);
    lemma_run_concat(g, s0, u, seq![z, y], k);
    assert(seq![y, z] =~= seq![y].push(z));
    assert(seq![z, y] =~= seq![z].push(y));
    lemma_run_push(g, x, seq![y], z, k);
    lemma_run_push(g, x, seq![z], y, k);
    assert(seq![y] =~= Seq::<int>::empty().push(y));
    assert(seq![z] =~= Seq::<int>::empty().push(z));
    lemma_run_push(g, x, Seq::<int>::empty(), y, k);
    lemma_run_push(g, x, Seq::<int>::empty(), z, k);
}

// ---------------------------------------------------------------- the bubble walk
pub open spec fn wt(a: Seq<int>, y: int, b: Seq<int>, t: int) -> Seq<int> { a + b.take(t) + seq![y] + b.skip(t) }

/// After t checked swaps the current word runs like the original one, for every K.
proof fn lemma_walk<S>(g: spec_fn(int) -> spec_fn(S) -> S, s0: S, a: Seq<int>, y: int, b: Seq<int>, t: int, k: Set<int>)
    requires 0 <= t <= b.len(), forall|t2: int| 0 <= t2 < t ==> !#[trigger] reach(g, s0, a + b.take(t2), y, b[t2]),
    ensures run(g, s0, wt(a, y, b, t), k) == run(g, s0, wt(a, y, b, 0), k),
    decreases t,
{
    if t > 0 {
        let t1 = t - 1;
        lemma_walk(g, s0, a, y, b, t1, k);
        let u = a + b.take(t1);
        let z = b[t1];
        let v = b.skip(t);
        assert(!reach(g, s0, u, y, z));
        lemma_swap_sound(g, s0, u, y, z, v, k);
        assert(wt(a, y, b, t1) =~= u + seq![y, z] + v);
        assert(wt(a, y, b, t) =~= u + seq![z, y] + v);
    }
}

proof fn lemma_contains_concat(p: Seq<int>, q: Seq<int>, x: int)
    ensures (p + q).contains(x) <==> (p.contains(x) || q.contains(x)),
{
    if (p + q).contains(x) {
        let i = choose|i: int| 0 <= i < (p + q).len() && (p + q)[i] == x;
        if i < p.len() { assert(p[i] == x); } else { assert(q[i - p.len()] == x); }
    }
    if p.contains(x) { let i = choose|i: int| 0 <= i < p.len() && p[i] == x; assert((p + q)[i] == x); }
    if q.contains(x) { let i = choose|i: int| 0 <= i < q.len() && q[i] == x; assert((p + q)[p.len() + i] == x); }
}

/// Bookkeeping for h1 = a + [y] + b with distinct labels.
pub proof fn lemma_split(h1: Seq<int>, y: int)
    requires h1.no_duplicates(), h1.contains(y),
    ensures ({
        let i = idx(h1, y);
        let a = h1.take(i);
        let b = h1.skip(i + 1);
        &&& 0 <= i < h1.len() && h1[i] == y
        &&& h1 =~= a + seq![y] + b
        &&& (a + b).no_duplicates() && (a + b).len() + 1 == h1.len()
        &&& forall|x: int| (a + b).contains(x) <==> (h1.contains(x) && x != y)
        &&& !a.contains(y) && !b.contains(y)
        &&& forall|t: int| 0 <= t <= b.len() ==> (#[trigger] wt(a, y, b, t)).no_duplicates()
        &&& forall|t: int| 0 <= t <= b.len() ==> (#[trigger] wt(a, y, b, t)).len() == h1.len()
        &&& forall|t: int, x: int| 0 <= t <= b.len() ==> (#[trigger] wt(a, y, b, t).contains(x) <==> h1.contains(x))
    }),
{
    let i = idx(h1, y);
    let a = h1.take(i);
    let b = h1.skip(i + 1);
    assert(h1 =~= a + seq![y] + b);
    let ab = a + b;
    // a + b is h1 without position i
    assert forall|j: int| 0 <= j < ab.len() implies #[trigger] ab[j] == h1[if j < i { j } else { j + 1 }] by {}
    assert(ab.no_duplicates()) by {
        assert forall|p: int, q: int| 0 <= p < ab.len() && 0 <= q < ab.len() && p != q implies ab[p] != ab[q] by {
            assert(ab[p] == h1[if p < i { p } else { p + 1 }]);
            assert(ab[q] == h1[if q < i { q } else { q + 1 }]);
        }
    }
    assert forall|x: int| ab.contains(x) <==> (h1.contains(x) && x != y) by {
        if ab.contains(x) {
            let j = choose|j: int| 0 <= j < ab.len() && ab[j] == x;
            assert(ab[j] == h1[if j < i { j } else { j + 1 }]);
        }
        if h1.contains(x) && x != y {
            let j = choose|j: int| 0 <= j < h1.len() && h1[j] == x;
            assert(j != i);
            if j < i { assert(ab[j] == x); } else { assert(ab[j - 1] == x); }
        }
    }
    assert(!a.contains(y)) by { if a.contains(y) { let j = choose|j: int| 0 <= j < a.len() && a[j] == y; assert(h1[j] == y); } }
    assert(!b.contains(y)) by { if b.contains(y) { let j = choose|j: int| 0 <= j < b.len() && b[j] == y; assert(h1[i + 1 + j] == y); } }
    assert forall|t: int| 0 <= t <= b.len() implies (#[trigger] wt(a, y, b, t)).no_duplicates()
        && wt(a, y, b, t).len() == h1.len() && forall|x: int| wt(a, y, b, t).contains(x) <==> h1.contains(x) by {
        let w = wt(a, y, b, t);
        let p = a + b.take(t);
        let r = b.skip(t);
        assert(ab =~= p + r);
        assert(w =~= p + seq![y] + r);
        // w is ab with y inserted at position p.len()
        let m = p.len() as int;
        assert forall|j: int| 0 <= j < w.len() implies #[trigger] w[j] == (if j < m { ab[j] } else if j == m { y } else { ab[j - 1] }) by {}
        assert forall|x: int| w.contains(x) <==> h1.contains(x) by {
            if w.contains(x) {
                let j = choose|j: int| 0 <= j < w.len() && w[j] == x;
                if j < m { assert(ab.contains(ab[j])); } else if j > m { assert(ab.contains(ab[j - 1])); } else { assert(h1[i] == y); }
            }
            if h1.contains(x) {
                if x == y { assert(w[m] == y); } else {
                    assert(ab.contains(x));
                    let j = choose|j: int| 0 <= j < ab.len() && ab[j] == x;
                    if j < m { assert(w[j] == x); } else { assert(w[j + 1] == x); }
                }
            }
        }
        assert forall|p1: int, q1: int| 0 <= p1 < w.len() && 0 <= q1 < w.len() && p1 != q1 implies w[p1] != w[q1] by {
            if p1 == m {
                if q1 < m { assert(ab.contains(ab[q1])); } else { assert(ab.contains(ab[q1 - 1])); }
            } else if q1 == m {
                if p1 < m { assert(ab.contains(ab[p1])); } else { assert(ab.contains(ab[p1 - 1])); }
            } else {
                let pp = if p1 < m { p1 } else { p1 - 1 };
                let qq = if q1 < m { q1 } else { q1 - 1 };
                assert(w[p1] == ab[pp] && w[q1] == ab[qq]);
            }
        }
    }
}

// ---------------------------------------------------------------- B2
/// Soundness: if every swap is legal, the histories are deletion-equivalent.
proof fn lemma_sound<S>(g: spec_fn(int) -> spec_fn(S) -> S, s0: S, h1: Seq<int>, h2: Seq<int>)
    requires perm(h1, h2), bubble(g, s0, h1, h2),
    ensures forall|k: Set<int>| #[trigger] run(g, s0, h1, k) == run(g, s0, h2, k),
    decreases h1.len(),
{
    if h1.len() > 0 {
        let y = h2.last();
        assert(h2.contains(y)) by { assert(h2[h2.len() - 1] == y); }
        lemma_split(h1, y);
        let i = idx(h1, y);
        let a = h1.take(i);
        let b = h1.skip(i + 1);
        let h2p = h2.drop_last();
        assert(h2 =~= h2p.push(y));
        assert(perm(a + b, h2p)) by { lemma_perm_drop(h1, h2, y); }
        lemma_sound(g, s0, a + b, h2p);
        assert forall|k: Set<int>| #[trigger] run(g, s0, h1, k) == run(g, s0, h2, k) by {
            lemma_walk(g, s0, a, y, b, b.len() as int, k);
            assert(wt(a, y, b, 0) =~= h1);
            assert(wt(a, y, b, b.len() as int) =~= (a + b).push(y));
            lemma_run_push(g, s0, a + b, y, k);
            lemma_run_push(g, s0, h2p, y, k);
        }
    }
}

proof fn lemma_perm_drop(h1: Seq<int>, h2: Seq<int>, y: int)
    requires perm(h1, h2), h2.len() > 0, y == h2.last(), h1.contains(y),
    ensures ({ let i = idx(h1, y); perm(h1.take(i) + h1.skip(i + 1), h2.drop_last()) }),
{
    lemma_split(h1, y);
    let h2p = h2.drop_last();
    assert(h2.contains(y)) by { assert(h2[h2.len() - 1] == y); }
    assert(h2p.no_duplicates()) by {
        assert forall|p: int, q: int| 0 <= p < h2p.len() && 0 <= q < h2p.len() && p != q implies h2p[p] != h2p[q] by {
            assert(h2p[p] == h2[p] && h2p[q] == h2[q]);
        }
    }
    assert forall|x: int| h2p.contains(x) <==> (h2.contains(x) && x != y) by {
        if h2p.contains(x) {
            let j = choose|j: int| 0 <= j < h2p.len() && h2p[j] == x;
            assert(h2[j] == x);
            assert(h2[h2.len() - 1] == y);
        }
        if h2.contains(x) && x != y {
            let j = choose|j: int| 0 <= j < h2.len() && h2[j] == x;
            assert(j != h2.len() - 1);
            assert(h2p[j] == x);
        }
    }
}

/// Completeness: deletion-equivalent histories pass every swap check.
proof fn lemma_complete<S>(g: spec_fn(int) -> spec_fn(S) -> S, s0: S, h1: Seq<int>, h2: Seq<int>)
    requires sim(g, s0, h1, h2),
    ensures bubble(g, s0, h1, h2),
    decreases h1.len(),
{
    if h1.len() > 0 {
        let y = h2.last();
        assert(h2.contains(y)) by { assert(h2[h2.len() - 1] == y); }
        assert(h1.contains(y));
        lemma_split(h1, y);
        let i = idx(h1, y);
        let a = h1.take(i);
        let b = h1.skip(i + 1);
        let h2p = h2.drop_last();
        assert(h2 =~= h2p.push(y));
        assert(!h2p.contains(y)) by {
            if h2p.contains(y) { let j = choose|j: int| 0 <= j < h2p.len() && h2p[j] == y; assert(h2[j] == y); assert(h2[h2.len() - 1] == y); }
        }
        lemma_checks(g, s0, h1, h2, a, y, b, b.len() as int);
        assert(checks(g, s0, a, y, b));
        // the shorter pair is deletion-equivalent
        lemma_perm_drop(h1, h2, y);
        assert forall|k: Set<int>| #[trigger] run(g, s0, a + b, k) == run(g, s0, h2p, k) by {
            let k2 = k.remove(y);
            lemma_walk(g, s0, a, y, b, b.len() as int, k2);
            assert(wt(a, y, b, 0) =~= h1);
            assert(wt(a, y, b, b.len() as int) =~= (a + b).push(y));
            lemma_run_push(g, s0, a + b, y, k2);
            lemma_run_push(g, s0, h2p, y, k2);
            assert(run(g, s0, h1, k2) == run(g, s0, h2, k2));
            assert forall|l: int| (a + b).contains(l) implies (k.contains(l) == k2.contains(l)) by {}
            assert forall|l: int| h2p.contains(l) implies (k.contains(l) == k2.contains(l)) by {}
            lemma_run_congr(g, s0, a + b, k, k2);
            lemma_run_congr(g, s0, h2p, k, k2);
        }
        lemma_complete(g, s0, a + b, h2p);
    }
}

/// The necessity half of each swap: check t passes, given that the earlier ones did.
proof fn lemma_checks<S>(g: spec_fn(int) -> spec_fn(S) -> S, s0: S, h1: Seq<int>, h2: Seq<int>, a: Seq<int>, y: int, b: Seq<int>, t: int)
    requires
        sim(g, s0, h1, h2), h1.no_duplicates(), h2.len() > 0, y == h2.last(), !h2.drop_last().contains(y),
        h1 =~= a + seq![y] + b, 0 <= t <= b.len(),
        forall|t3: int| 0 <= t3 <= b.len() ==> (#[trigger] wt(a, y, b, t3)).no_duplicates(),
    ensures forall|t2: int| 0 <= t2 < t ==> !#[trigger] reach(g, s0, a + b.take(t2), y, b[t2]),
    decreases t,
{
    if t > 0 {
        let t1 = t - 1;
        lemma_checks(g, s0, h1, h2, a, y, b, t1);
        let u = a + b.take(t1);
        let z = b[t1];
        let v = b.skip(t);
        let w = wt(a, y, b, t1);
        assert(w =~= u + seq![y, z] + v);
        if reach(g, s0, u, y, z) {
            let k = choose|k: Set<int>| #[trigger] bad(g, y, z, run(g, s0, u, k));
            let x = run(g, s0, u, k);
            let k1 = Set::new(|l: int| (k.contains(l) && u.contains(l)) || l == y || l == z);
            let k2 = Set::new(|l: int| (k.contains(l) && u.contains(l)) || l == z);
            // labels of w are distinct: y, z are not in u, and v shares nothing with u, y, z
            assert(w.no_duplicates());
            assert(!u.contains(y) && !u.contains(z)) by {
                if u.contains(y) { let j = choose|j: int| 0 <= j < u.len() && u[j] == y; assert(w[j] == y); assert(w[u.len() as int] == y); }
                if u.contains(z) { let j = choose|j: int| 0 <= j < u.len() && u[j] == z; assert(w[j] == z); assert(w[u.len() as int + 1] == z); }
            }
            assert(y != z) by { assert(w[u.len() as int] == y); assert(w[u.len() as int + 1] == z); }
            assert forall|l: int| v.contains(l) implies !k1.contains(l) && !k2.contains(l) by {
                let j = choose|j: int| 0 <= j < v.len() && v[j] == l;
                let pj = u.len() + 2 + j;
                assert(w[pj] == l);
                if u.contains(l) { let q = choose|q: int| 0 <= q < u.len() && u[q] == l; assert(w[q] == l); }
                assert(w[u.len() as int] == y);
                assert(w[u.len() as int + 1] == z);
            }
            lemma_run_congr(g, s0, u, k, k1);
            lemma_run_congr(g, s0, u, k, k2);
            // run(w, k1) = z(y(x)), run(w, k2) = z(x)
            let yz: Seq<int> = seq![y, z];
            assert(yz =~= Seq::<int>::empty().push(y).push(z));
            lemma_run_concat(g, s0, u + yz, v, k1);
            lemma_run_concat(g, s0, u, yz, k1);
            lemma_run_push(g, x, Seq::<int>::empty().push(y), z, k1);
            lemma_run_push(g, x, Seq::<int>::empty(), y, k1);
            lemma_run_none(g, run(g, s0, u + yz, k1), v, k1);
            lemma_run_concat(g, s0, u + yz, v, k2);
            lemma_run_concat(g, s0, u, yz, k2);
            lemma_run_push(g, x, Seq::<int>::empty().push(y), z, k2);
            lemma_run_push(g, x, Seq::<int>::empty(), y, k2);
            lemma_run_none(g, run(g, s0, u + yz, k2), v, k2);
            assert(run(g, s0, w, k1) == g(z)(g(y)(x)));
            assert(run(g, s0, w, k2) == g(z)(x));
            // w runs like h1, which runs like h2
            assert forall|kk: Set<int>| #[trigger] run(g, s0, w, kk) == run(g, s0, h2, kk) by {
                lemma_walk(g, s0, a, y, b, t1, kk);
                assert(wt(a, y, b, 0) =~= h1);
            }
            // on h2, y is last
            let h2p = h2.drop_last();
            assert(h2 =~= h2p.push(y));
            lemma_run_push(g, s0, h2p, y, k1);
            lemma_run_push(g, s0, h2p, y, k2);
            assert forall|l: int| h2p.contains(l) implies (k1.contains(l) == k2.contains(l)) by {}
            lemma_run_congr(g, s0, h2p, k1, k2);
            assert(run(g, s0, h2, k1) == g(y)(run(g, s0, h2p, k1)));
            assert(run(g, s0, h2, k2) == run(g, s0, h2p, k2));
            assert(run(g, s0, h2, k1) == g(y)(g(z)(x)));
            assert(false);
        }
    }
}

/// B2 for the deletion model: H1 ~I H2 iff the bubble procedure (|H|^2 one-swap queries) accepts.
pub proof fn thm_b2<S>(g: spec_fn(int) -> spec_fn(S) -> S, s0: S, h1: Seq<int>, h2: Seq<int>)
    requires perm(h1, h2),
    ensures sim(g, s0, h1, h2) <==> bubble(g, s0, h1, h2),
{
    if sim(g, s0, h1, h2) { lemma_complete(g, s0, h1, h2); }
    if bubble(g, s0, h1, h2) { lemma_sound(g, s0, h1, h2); }
}

pub proof fn thm_queries(h1: Seq<int>, h2: Seq<int>)
    ensures queries(h1, h2) <= h1.len() * h1.len(),
    decreases h1.len(),
{
    if h1.len() > 0 && h2.len() > 0 && h1.contains(h2.last()) {
        let y = h2.last();
        let i = idx(h1, y);
        let ab = h1.take(i) + h1.skip(i + 1);
        assert(ab.len() == h1.len() - 1);
        thm_queries(ab, h2.drop_last());
        let n = h1.len();
        let m = ab.len();
        assert(queries(ab, h2.drop_last()) + (n - i - 1) <= n * n) by (nonlinear_arith)
            requires queries(ab, h2.drop_last()) <= m * m, m == n - 1, 0 <= i, n >= 1;
    }
}

} // verus!

fn main() {}
