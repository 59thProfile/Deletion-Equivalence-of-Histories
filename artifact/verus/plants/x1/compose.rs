// M15: the three obligations composed. Deciding H1 ~I H2 (label deletion, whole-state observation, Boolean cells,
// 2-cell steps) for ARBITRARY H1, H2 reduces (bubble.rs, B2) to at most |H|^2 one-swap queries, and each query is one
// evaluation at s0 of a duplicate-free DNF of at most (2N+1)^3 width-<=3 terms (polyk.rs).
// Scope: proven-over-model (binding disclosed).
use vstd::prelude::*;
pub mod polyk;
pub mod bubble;

verus! {

pub open spec fn gl(st: spec_fn(int) -> polyk::Step) -> spec_fn(int) -> spec_fn(polyk::State) -> polyk::State {
    |l: int| |s: polyk::State| polyk::apply(st(l), s)
}

pub open spec fn steps(st: spec_fn(int) -> polyk::Step, u: Seq<int>) -> Seq<polyk::Step> { u.map_values(st) }

/// Label-set reachability (bubble.rs) equals mask reachability (polyk.rs) on duplicate-free label words.
pub proof fn lemma_reach_bridge(st: spec_fn(int) -> polyk::Step, s: polyk::State, u: Seq<int>, p: spec_fn(polyk::State) -> bool)
    requires u.no_duplicates(),
    ensures polyk::reach_p(s, steps(st, u), p) == exists|k: Set<int>| #[trigger] p(bubble::run(gl(st), s, u, k)),
    decreases u.len(),
{
    let g = gl(st);
    if u.len() == 0 {
        if polyk::reach_p(s, steps(st, u), p) { assert(p(bubble::run(g, s, u, Set::empty()))); }
    } else {
        let u0 = u[0];
        let u2 = u.drop_first();
        assert(u2.no_duplicates()) by {
            assert forall|i: int, j: int| 0 <= i < u2.len() && 0 <= j < u2.len() && i != j implies u2[i] != u2[j] by {
                assert(u2[i] == u[i + 1] && u2[j] == u[j + 1]);
            }
        }
        assert(!u2.contains(u0)) by {
            if u2.contains(u0) { let j = choose|j: int| 0 <= j < u2.len() && u2[j] == u0; assert(u[j + 1] == u0); }
        }
        assert(steps(st, u).drop_first() =~= steps(st, u2));
        assert(steps(st, u)[0] == st(u0));
        lemma_reach_bridge(st, s, u2, p);
        lemma_reach_bridge(st, polyk::apply(st(u0), s), u2, p);
        assert(u =~= seq![u0] + u2);
        assert forall|k: Set<int>| #[trigger] bubble::run(g, s, u, k) == bubble::run(g, bubble::step_if(g, s, u0, k), u2, k) by {
            bubble::lemma_run_concat(g, s, seq![u0], u2, k);
            assert(seq![u0].drop_last() =~= Seq::<int>::empty());
            assert(seq![u0].last() == u0);
            assert(bubble::run(g, s, Seq::<int>::empty(), k) == s);
            assert(bubble::run(g, s, seq![u0], k) == bubble::step_if(g, s, u0, k));
        }
        if polyk::reach_p(s, steps(st, u), p) {
            if polyk::reach_p(s, steps(st, u2), p) {
                let k = choose|k: Set<int>| #[trigger] p(bubble::run(g, s, u2, k));
                let k2 = k.remove(u0);
                bubble::lemma_run_congr(g, s, u2, k, k2);
                assert(p(bubble::run(g, s, u, k2)));
            } else {
                let k = choose|k: Set<int>| #[trigger] p(bubble::run(g, polyk::apply(st(u0), s), u2, k));
                let k2 = k.insert(u0);
                bubble::lemma_run_congr(g, polyk::apply(st(u0), s), u2, k, k2);
                assert(p(bubble::run(g, s, u, k2)));
            }
        }
        if exists|k: Set<int>| #[trigger] p(bubble::run(g, s, u, k)) {
            let k = choose|k: Set<int>| #[trigger] p(bubble::run(g, s, u, k));
            if k.contains(u0) {
                assert(p(bubble::run(g, polyk::apply(st(u0), s), u2, k)));
            } else {
                assert(p(bubble::run(g, s, u2, k)));
            }
        }
    }
}

pub open spec fn wf_table(st: spec_fn(int) -> polyk::Step, n: nat) -> bool { forall|l: int| polyk::step_wf(#[trigger] st(l), n) }

/// The query the algorithm evaluates for one swap.
pub open spec fn query(st: spec_fn(int) -> polyk::Step, n: nat, s0: polyk::State, u: Seq<int>, y: int, z: int) -> bool {
    polyk::eval_dnf(polyk::back_dd(steps(st, u), polyk::bad_dnf(st(y), st(y), n)), s0)
}

/// One swap query of bubble.rs equals one evaluation of the deduplicated backward DNF, of size <= (2N+1)^3.
pub proof fn thm_query(st: spec_fn(int) -> polyk::Step, n: nat, s0: polyk::State, u: Seq<int>, y: int, z: int)
    requires wf_table(st, n), u.no_duplicates(),
    ensures
        bubble::reach(gl(st), s0, u, y, z) == query(st, n, s0, u, y, z),
        polyk::back_dd(steps(st, u), polyk::bad_dnf(st(y), st(z), n)).len() <= polyk::pw(2 * n + 1, 3),
{
    let g = gl(st);
    let su = steps(st, u);
    assert(polyk::all_wf(su, n)) by { assert forall|i: int| 0 <= i < su.len() implies polyk::step_wf(#[trigger] su[i], n) by { assert(su[i] == st(u[i])); } }
    assert(polyk::step_wf(st(y), n) && polyk::step_wf(st(z), n));
    polyk::thm_swap_query(s0, su, st(y), st(z), n);
    let b = polyk::bad(st(y), st(z));
    lemma_reach_bridge(st, s0, u, b);
    assert forall|x: polyk::State| #[trigger] b(x) == bubble::bad(g, y, z, x) by {
        if b(x) {
            let c = choose|c: int| #[trigger] polyk::apply(st(z), polyk::apply(st(y), x))(c) != polyk::apply(st(y), polyk::apply(st(z), x))(c);
        }
        if bubble::bad(g, y, z, x) {
            if !b(x) {
                assert(polyk::apply(st(z), polyk::apply(st(y), x)) =~= polyk::apply(st(y), polyk::apply(st(z), x)));
            }
        }
    }
    if bubble::reach(g, s0, u, y, z) {
        let k = choose|k: Set<int>| #[trigger] bubble::bad(g, y, z, bubble::run(g, s0, u, k));
        assert(b(bubble::run(g, s0, u, k)));
    }
    if exists|k: Set<int>| #[trigger] b(bubble::run(g, s0, u, k)) {
        let k = choose|k: Set<int>| #[trigger] b(bubble::run(g, s0, u, k));
        assert(bubble::bad(g, y, z, bubble::run(g, s0, u, k)));
    }
}

/// bubble with every query answered by the deduplicated backward DNF.
pub open spec fn bubble_dnf(st: spec_fn(int) -> polyk::Step, n: nat, s0: polyk::State, h1: Seq<int>, h2: Seq<int>) -> bool
    decreases h1.len(),
{
    if h1.len() == 0 { h2.len() == 0 } else if h2.len() == 0 || !h1.contains(h2.last()) { false } else {
        let y = h2.last();
        let i = bubble::idx(h1, y);
        let a = h1.take(i);
        let b = h1.skip(i + 1);
        (forall|t: int| 0 <= t < b.len() ==> !#[trigger] query(st, n, s0, a + b.take(t), y, b[t]))
            && bubble_dnf(st, n, s0, a + b, h2.drop_last())
    }
}

proof fn lemma_bubble_eq(st: spec_fn(int) -> polyk::Step, n: nat, s0: polyk::State, h1: Seq<int>, h2: Seq<int>)
    requires wf_table(st, n), h1.no_duplicates(),
    ensures bubble::bubble(gl(st), s0, h1, h2) == bubble_dnf(st, n, s0, h1, h2),
    decreases h1.len(),
{
    if h1.len() > 0 && h2.len() > 0 && h1.contains(h2.last()) {
        let y = h2.last();
        bubble::lemma_split(h1, y);
        let i = bubble::idx(h1, y);
        let a = h1.take(i);
        let b = h1.skip(i + 1);
        assert forall|t: int| 0 <= t < b.len() implies #[trigger] bubble::reach(gl(st), s0, a + b.take(t), y, b[t]) == query(st, n, s0, a + b.take(t), y, b[t]) by {
            let w = bubble::wt(a, y, b, t);
            assert(w.no_duplicates());
            let u = a + b.take(t);
            assert(u.no_duplicates()) by {
                assert forall|p: int, q: int| 0 <= p < u.len() && 0 <= q < u.len() && p != q implies u[p] != u[q] by {
                    assert(w[p] == u[p] && w[q] == u[q]);
                }
            }
            thm_query(st, n, s0, u, y, b[t]);
        }
        lemma_bubble_eq(st, n, s0, a + b, h2.drop_last());
        if bubble::checks(gl(st), s0, a, y, b) {
            assert forall|t: int| 0 <= t < b.len() implies !#[trigger] query(st, n, s0, a + b.take(t), y, b[t]) by {
                assert(!bubble::reach(gl(st), s0, a + b.take(t), y, b[t]));
            }
        }
        if forall|t: int| 0 <= t < b.len() ==> !#[trigger] query(st, n, s0, a + b.take(t), y, b[t]) {
            assert forall|t: int| 0 <= t < b.len() implies !#[trigger] bubble::reach(gl(st), s0, a + b.take(t), y, b[t]) by {
                assert(!query(st, n, s0, a + b.take(t), y, b[t]));
            }
        }
    }
}

/// End to end: for arbitrary permutations H1, H2 of duplicate-free labels, H1 ~I H2 iff bubble_dnf accepts; bubble_dnf
/// issues at most |H|^2 queries, each over a DNF of at most (2N+1)^3 terms.
pub proof fn thm_decide(st: spec_fn(int) -> polyk::Step, n: nat, s0: polyk::State, h1: Seq<int>, h2: Seq<int>)
    requires wf_table(st, n), bubble::perm(h1, h2),
    ensures
        bubble::sim(gl(st), s0, h1, h2) <==> bubble_dnf(st, n, s0, h1, h2),
        bubble::queries(h1, h2) <= h1.len() * h1.len(),
{
    bubble::thm_b2(gl(st), s0, h1, h2);
    lemma_bubble_eq(st, n, s0, h1, h2);
    bubble::thm_queries(h1, h2);
}

} // verus!

fn main() {}
