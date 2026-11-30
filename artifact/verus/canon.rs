// M11(c): spike M7's Canon Lemma (1-cell steps, per-cell Boolean predicates), the abstract statement.
// Scope: proven-over-model (binding disclosed). The model: N cells; for each cell c the set O(c) of pairs
// (p(F1_c(L)), p(F2_c(L))) over kept sets L, given abstractly as a predicate on bool x bool; the only property of O
// used is that it contains a diagonal pair (L = no step of c kept gives (p(init), p(init))). The binding from real
// 1-cell histories to O (cells evolve independently and their kept sets are chosen independently) is M7's paper
// argument, not checked here. F is an arbitrary Boolean function of the N predicate bits.
use vstd::prelude::*;

verus! {

pub type Pairs = spec_fn(int, bool, bool) -> bool;   // O(c, x, y)

pub open spec fn a_bit(o: Pairs, c: int, x: bool) -> bool { o(c, x, false) || o(c, x, true) }
pub open spec fn b_bit(o: Pairs, c: int, y: bool) -> bool { o(c, false, y) || o(c, true, y) }
pub open spec fn x_bit(o: Pairs, c: int) -> bool { o(c, true, false) || o(c, false, true) }

/// canon_c = {(a, b) : a in A, b in B, a = b or X}: built from five bits per cell only.
pub open spec fn canon(o: Pairs) -> Pairs {
    |c: int, x: bool, y: bool| a_bit(o, c, x) && b_bit(o, c, y) && (x == y || x_bit(o, c))
}

pub open spec fn has_diag(o: Pairs, n: int) -> bool {
    forall|c: int| 0 <= c < n ==> #[trigger] o(c, true, true) || o(c, false, false)
}

/// Cells j.. use p, cells < j use q.
pub open spec fn picks_from(o: Pairs, n: int, a: Seq<bool>, b: Seq<bool>) -> bool {
    a.len() == n && b.len() == n && forall|c: int| 0 <= c < n ==> #[trigger] o(c, a[c], b[c])
}

pub open spec fn mixed(o: Pairs, n: int, j: int, a: Seq<bool>, b: Seq<bool>) -> bool {
    a.len() == n && b.len() == n
        && (forall|c: int| 0 <= c < j && c < n ==> #[trigger] o(c, a[c], b[c]))
        && (forall|c: int| j <= c < n ==> #[trigger] canon(o)(c, a[c], b[c]))
}

pub open spec fn fails(o: Pairs, n: int, f: spec_fn(Seq<bool>) -> bool) -> bool {
    exists|a: Seq<bool>, b: Seq<bool>| picks_from(o, n, a, b) && #[trigger] f(a) != #[trigger] f(b)
}

/// One repair step: cell j moves from canon into O, the other cells keep their pairs, F still separates.
proof fn lemma_repair(o: Pairs, n: int, f: spec_fn(Seq<bool>) -> bool, j: int, a: Seq<bool>, b: Seq<bool>)
    requires 0 <= j < n, has_diag(o, n), mixed(o, n, j, a, b), f(a) != f(b),
    ensures exists|a2: Seq<bool>, b2: Seq<bool>| mixed(o, n, j + 1, a2, b2) && #[trigger] f(a2) != #[trigger] f(b2),
{
    let x = a[j];
    let y = b[j];
    assert(canon(o)(j, x, y));
    assert(o(j, true, true) || o(j, false, false));
    if o(j, x, y) {
        assert(mixed(o, n, j + 1, a, b));
    } else {
        // the three other pairs are all in O
        assert(o(j, x, !y));
        assert(o(j, !x, y));
        assert(o(j, !x, !y));
        let a1 = a.update(j, !x);
        let b1 = b.update(j, !y);
        assert forall|c: int| 0 <= c < n && c != j implies a1[c] == a[c] && b1[c] == b[c] by {}
        if f(b1) != f(a) {
            assert(mixed(o, n, j + 1, a, b1)) by {
                assert forall|c: int| 0 <= c < j + 1 && c < n implies #[trigger] o(c, a[c], b1[c]) by {
                    if c < j { assert(o(c, a[c], b[c])); }
                }
                assert forall|c: int| j + 1 <= c < n implies #[trigger] canon(o)(c, a[c], b1[c]) by {
                    assert(canon(o)(c, a[c], b[c]));
                }
            }
            assert(f(a) != f(b1));
        } else if f(a1) != f(b) {
            assert(mixed(o, n, j + 1, a1, b)) by {
                assert forall|c: int| 0 <= c < j + 1 && c < n implies #[trigger] o(c, a1[c], b[c]) by {
                    if c < j { assert(o(c, a[c], b[c])); }
                }
                assert forall|c: int| j + 1 <= c < n implies #[trigger] canon(o)(c, a1[c], b[c]) by {
                    assert(canon(o)(c, a[c], b[c]));
                }
            }
            assert(f(a1) != f(b));
        } else {
            assert(mixed(o, n, j + 1, a1, b1)) by {
                assert forall|c: int| 0 <= c < j + 1 && c < n implies #[trigger] o(c, a1[c], b1[c]) by {
                    if c < j { assert(o(c, a[c], b[c])); }
                }
                assert forall|c: int| j + 1 <= c < n implies #[trigger] canon(o)(c, a1[c], b1[c]) by {
                    assert(canon(o)(c, a[c], b[c]));
                }
            }
            assert(f(a1) != f(b1));
        }
    }
}

proof fn lemma_repair_upto(o: Pairs, n: int, f: spec_fn(Seq<bool>) -> bool, j: int)
    requires 0 <= j <= n, has_diag(o, n),
        exists|a: Seq<bool>, b: Seq<bool>| mixed(o, n, 0, a, b) && #[trigger] f(a) != #[trigger] f(b),
    ensures exists|a: Seq<bool>, b: Seq<bool>| mixed(o, n, j, a, b) && #[trigger] f(a) != #[trigger] f(b),
    decreases j,
{
    if j > 0 {
        lemma_repair_upto(o, n, f, j - 1);
        let (a, b) = choose|a: Seq<bool>, b: Seq<bool>| mixed(o, n, j - 1, a, b) && #[trigger] f(a) != #[trigger] f(b);
        lemma_repair(o, n, f, j - 1, a, b);
    }
}

/// Canon Lemma: for every Boolean F, the verdict on the true pair sets equals the verdict on canon.
pub proof fn thm_canon(o: Pairs, n: int, f: spec_fn(Seq<bool>) -> bool)
    requires n >= 0, has_diag(o, n),
    ensures fails(o, n, f) == fails(canon(o), n, f),
{
    if fails(o, n, f) {
        let (a, b) = choose|a: Seq<bool>, b: Seq<bool>| picks_from(o, n, a, b) && #[trigger] f(a) != #[trigger] f(b);
        assert forall|c: int| 0 <= c < n implies #[trigger] canon(o)(c, a[c], b[c]) by {
            assert(o(c, a[c], b[c]));
        }
        assert(picks_from(canon(o), n, a, b));
    }
    if fails(canon(o), n, f) {
        let (a, b) = choose|a: Seq<bool>, b: Seq<bool>| picks_from(canon(o), n, a, b) && #[trigger] f(a) != #[trigger] f(b);
        assert(mixed(o, n, 0, a, b));
        lemma_repair_upto(o, n, f, n);
        let (a2, b2) = choose|a2: Seq<bool>, b2: Seq<bool>| mixed(o, n, n, a2, b2) && #[trigger] f(a2) != #[trigger] f(b2);
        assert(picks_from(o, n, a2, b2));
    }
}

} // verus!

fn main() {}
