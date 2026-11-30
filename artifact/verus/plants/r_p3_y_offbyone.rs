// M11(b): correctness of spike M8's footprint-3 Boolean reduction (token chain): H1 ~I H2 iff phi is UNSAT.
// Scope: proven-over-model (binding disclosed). The model is the gadget itself: Boolean cell families v_i, c_k, t_k,
// w; each step below reads and writes only the cells named in its comment (footprint <= 3, checked by inspection of
// the update expressions, not by Verus); H1 = [T0, V_0..V_{nv-1}, L_0..L_{|occ|-1}, A_1..A_m, Y, Z] and H2 swaps Y, Z.
// A deletion set is a set of labels, given as one keep bit per step, read identically by H1 and H2.
// Polynomial size of the construction is a paper argument (|H| = 3 + nv + |occ| + m).
use vstd::prelude::*;

verus! {

pub struct St {
    pub v: spec_fn(int) -> bool,
    pub c: spec_fn(int) -> bool,
    pub t: spec_fn(int) -> bool,
    pub w: bool,
}

pub open spec fn upd(f: spec_fn(int) -> bool, i: int, x: bool) -> spec_fn(int) -> bool {
    |j: int| if j == i { x } else { f(j) }
}

pub open spec fn init() -> St { St { v: |j: int| false, c: |j: int| false, t: |j: int| false, w: false } }

/// A literal occurrence (clause k, variable i, negated?). The CNF is the list of occurrences plus m clauses.
pub type Occ = (int, int, bool);

pub open spec fn lit_true(o: Occ, a: spec_fn(int) -> bool) -> bool { if o.2 { !a(o.1) } else { a(o.1) } }

pub open spec fn clause_sat(occ: Seq<Occ>, k: int, a: spec_fn(int) -> bool) -> bool {
    exists|q: int| 0 <= q < occ.len() && (#[trigger] occ[q]).0 == k && lit_true(occ[q], a)
}

pub open spec fn sat_by(occ: Seq<Occ>, m: int, a: spec_fn(int) -> bool) -> bool {
    forall|k: int| 0 <= k < m ==> #[trigger] clause_sat(occ, k, a)
}

pub open spec fn sat(occ: Seq<Occ>, m: int) -> bool { exists|a: spec_fn(int) -> bool| #[trigger] sat_by(occ, m, a) }

pub open spec fn wf(nv: int, occ: Seq<Occ>, m: int) -> bool {
    &&& nv >= 0 && m >= 1
    &&& forall|q: int| 0 <= q < occ.len() ==> 0 <= (#[trigger] occ[q]).1 < nv
}

// ---- steps
/// T0: t_0 := 1                                  (1 cell)
pub open spec fn s_t0(s: St) -> St { St { t: upd(s.t, 0, true), ..s } }
/// V_i: v_i := 1                                 (1 cell)
pub open spec fn s_v(s: St, i: int) -> St { St { v: upd(s.v, i, true), ..s } }
/// L: c_k := c_k or lit(v_i)                     (2 cells)
pub open spec fn s_l(s: St, o: Occ) -> St { St { c: upd(s.c, o.0, (s.c)(o.0) || lit_true(o, s.v)), ..s } }
/// A_k: t_k := t_{k-1} and c_{k-1}               (3 cells)
pub open spec fn s_a(s: St, k: int) -> St { St { t: upd(s.t, k, (s.t)(k - 1) && (s.c)(k - 1)), ..s } }
/// Y: w := w or t_m                              (2 cells)
pub open spec fn s_y(s: St, m: int) -> St { St { w: s.w || (s.t)(m - 1), ..s } }
/// Z: w := 0                                     (1 cell)
pub open spec fn s_z(s: St) -> St { St { w: false, ..s } }

// ---- phases with keep bits
pub open spec fn vphase(s: St, kv: Seq<bool>, i: int) -> St
    decreases i,
{
    if i <= 0 { s } else { let s2 = vphase(s, kv, i - 1); if kv[i - 1] { s_v(s2, i - 1) } else { s2 } }
}

pub open spec fn lphase(s: St, occ: Seq<Occ>, kl: Seq<bool>, j: int) -> St
    decreases j,
{
    if j <= 0 { s } else { let s2 = lphase(s, occ, kl, j - 1); if kl[j - 1] { s_l(s2, occ[j - 1]) } else { s2 } }
}

pub open spec fn aphase(s: St, ka: Seq<bool>, k: int) -> St
    decreases k,
{
    if k <= 0 { s } else { let s2 = aphase(s, ka, k - 1); if ka[k - 1] { s_a(s2, k) } else { s2 } }
}

pub struct Mask { pub k0: bool, pub kv: Seq<bool>, pub kl: Seq<bool>, pub ka: Seq<bool>, pub ky: bool, pub kz: bool }

pub open spec fn mask_ok(nv: int, occ: Seq<Occ>, m: int, mk: Mask) -> bool {
    mk.kv.len() == nv && mk.kl.len() == occ.len() && mk.ka.len() == m
}

/// State after the shared prefix u = [T0, V.., L.., A..].
pub open spec fn prefix(nv: int, occ: Seq<Occ>, m: int, mk: Mask) -> St {
    let s0 = if mk.k0 { s_t0(init()) } else { init() };
    aphase(lphase(vphase(s0, mk.kv, nv), occ, mk.kl, occ.len() as int), mk.ka, m)
}

pub open spec fn fin1(nv: int, occ: Seq<Occ>, m: int, mk: Mask) -> St {
    let p = prefix(nv, occ, m, mk);
    let p1 = if mk.ky { s_y(p, m) } else { p };
    if mk.kz { s_z(p1) } else { p1 }
}

pub open spec fn fin2(nv: int, occ: Seq<Occ>, m: int, mk: Mask) -> St {
    let p = prefix(nv, occ, m, mk);
    let p1 = if mk.kz { s_z(p) } else { p };
    if mk.ky { s_y(p1, m) } else { p1 }
}

pub open spec fn st_eq(a: St, b: St) -> bool {
    (forall|j: int| #[trigger] (a.v)(j) == (b.v)(j)) && (forall|j: int| #[trigger] (a.c)(j) == (b.c)(j))
        && (forall|j: int| #[trigger] (a.t)(j) == (b.t)(j)) && a.w == b.w
}

/// Deletion-equivalence of H1 and H2, whole-state observation.
pub open spec fn sim_i(nv: int, occ: Seq<Occ>, m: int) -> bool {
    forall|mk: Mask| mask_ok(nv, occ, m, mk) ==> #[trigger] st_eq(fin1(nv, occ, m, mk), fin2(nv, occ, m, mk))
}

// ---- phase lemmas
proof fn lemma_vphase(s: St, kv: Seq<bool>, i: int)
    requires 0 <= i <= kv.len(),
    ensures
        forall|j: int| #[trigger] (vphase(s, kv, i).v)(j) == ((s.v)(j) || (0 <= j < i && kv[j])),
        vphase(s, kv, i).c == s.c, vphase(s, kv, i).t == s.t, vphase(s, kv, i).w == s.w,
    decreases i,
{
    if i > 0 { lemma_vphase(s, kv, i - 1); }
}

pub open spec fn c_after(s: St, occ: Seq<Occ>, kl: Seq<bool>, j: int, k: int) -> bool {
    (s.c)(k) || exists|q: int| 0 <= q < j && (#[trigger] occ[q]).0 == k && kl[q] && lit_true(occ[q], s.v)
}

proof fn lemma_lphase(s: St, occ: Seq<Occ>, kl: Seq<bool>, j: int)
    requires 0 <= j <= occ.len(), kl.len() == occ.len(),
    ensures
        forall|k: int| #[trigger] (lphase(s, occ, kl, j).c)(k) == c_after(s, occ, kl, j, k),
        lphase(s, occ, kl, j).v == s.v, lphase(s, occ, kl, j).t == s.t, lphase(s, occ, kl, j).w == s.w,
    decreases j,
{
    if j > 0 {
        lemma_lphase(s, occ, kl, j - 1);
        assert forall|k: int| #[trigger] (lphase(s, occ, kl, j).c)(k) == c_after(s, occ, kl, j, k) by {
            if c_after(s, occ, kl, j, k) && !(s.c)(k) {
                let q = choose|q: int| 0 <= q < j && (#[trigger] occ[q]).0 == k && kl[q] && lit_true(occ[q], s.v);
                if q < j - 1 { assert(c_after(s, occ, kl, j - 1, k)); }
            }
            if c_after(s, occ, kl, j - 1, k) && !(s.c)(k) {
                let q = choose|q: int| 0 <= q < j - 1 && (#[trigger] occ[q]).0 == k && kl[q] && lit_true(occ[q], s.v);
                assert(c_after(s, occ, kl, j, k));
            }
        }
    }
}

pub open spec fn all_ok(s: St, ka: Seq<bool>, i: int) -> bool {
    forall|q: int| #![trigger ka[q]] #![trigger (s.c)(q)] 0 <= q < i ==> ka[q] && (s.c)(q)
}
pub open spec fn chain(s: St, ka: Seq<bool>, i: int) -> bool { (s.t)(0) && all_ok(s, ka, i) }

proof fn lemma_aphase(s: St, ka: Seq<bool>, k: int)
    requires 0 <= k <= ka.len(), forall|i: int| i >= 1 ==> !(#[trigger] (s.t)(i)),
    ensures
        forall|i: int| 0 <= i <= k ==> #[trigger] (aphase(s, ka, k).t)(i) == chain(s, ka, i),
        forall|i: int| i > k ==> #[trigger] (aphase(s, ka, k).t)(i) == (s.t)(i),
        aphase(s, ka, k).c == s.c, aphase(s, ka, k).w == s.w,
    decreases k,
{
    if k > 0 {
        lemma_aphase(s, ka, k - 1);
        let s2 = aphase(s, ka, k - 1);
        assert((s2.t)(k) == (s.t)(k));
        assert((s2.t)(k - 1) == chain(s, ka, k - 1));
        assert forall|i: int| 0 <= i <= k implies #[trigger] (aphase(s, ka, k).t)(i) == chain(s, ka, i) by {
            if i == k {
                assert(chain(s, ka, k) == (chain(s, ka, k - 1) && ka[k - 1] && (s.c)(k - 1))) by {
                    if all_ok(s, ka, k - 1) && ka[k - 1] && (s.c)(k - 1) {
                        assert forall|q: int| 0 <= q < k implies (#[trigger] ka[q]) && (s.c)(q) by {
                            if q < k - 1 { assert(all_ok(s, ka, k - 1)); assert(ka[q] && (s.c)(q)); }
                        }
                        assert(all_ok(s, ka, k));
                    }
                    if all_ok(s, ka, k) {
                        assert forall|q: int| 0 <= q < k - 1 implies (#[trigger] ka[q]) && (s.c)(q) by {
                            assert(ka[q] && (s.c)(q));
                        }
                        assert(ka[k - 1] && (s.c)(k - 1));
                    }
                }
                if chain(s, ka, k) {
                    assert(ka[k - 1] && (s.c)(k - 1));
                    assert(chain(s, ka, k - 1));
                } else if chain(s, ka, k - 1) {
                    assert(!(ka[k - 1] && (s.c)(k - 1)));
                }
            }
        }
    }
}

/// t_m after the prefix: T0 kept, every A kept, every clause cell set, where clause cells are evaluated under the
/// assignment v_i = [V_i kept].
pub open spec fn good(sv: St, occ: Seq<Occ>, kl: Seq<bool>, ka: Seq<bool>, m: int) -> bool {
    forall|q: int| #![trigger ka[q]] #![trigger c_after(sv, occ, kl, occ.len() as int, q)] 0 <= q < m ==> ka[q] && c_after(sv, occ, kl, occ.len() as int, q)
}

proof fn lemma_good_intro(sv: St, occ: Seq<Occ>, kl: Seq<bool>, ka: Seq<bool>, m: int)
    requires forall|q: int| 0 <= q < m ==> (#[trigger] ka[q]) && c_after(sv, occ, kl, occ.len() as int, q),
    ensures good(sv, occ, kl, ka, m),
{
    assert forall|q: int| 0 <= q < m implies ka[q] && #[trigger] c_after(sv, occ, kl, occ.len() as int, q) by {
        assert(ka[q]);
    }
}

pub open spec fn asg(nv: int, kv: Seq<bool>) -> spec_fn(int) -> bool { |j: int| 0 <= j < nv && kv[j] }

proof fn lemma_prefix(nv: int, occ: Seq<Occ>, m: int, mk: Mask)
    requires wf(nv, occ, m), mask_ok(nv, occ, m, mk),
    ensures
        (prefix(nv, occ, m, mk).t)(m) == (mk.k0 && good(vphase(if mk.k0 { s_t0(init()) } else { init() }, mk.kv, nv), occ, mk.kl, mk.ka, m)),
        prefix(nv, occ, m, mk).w == false,
{
    let s0 = if mk.k0 { s_t0(init()) } else { init() };
    let sv = vphase(s0, mk.kv, nv);
    lemma_vphase(s0, mk.kv, nv);
    let sl = lphase(sv, occ, mk.kl, occ.len() as int);
    lemma_lphase(sv, occ, mk.kl, occ.len() as int);
    assert forall|i: int| i >= 1 implies !(#[trigger] (sl.t)(i)) by {}
    lemma_aphase(sl, mk.ka, m);
    assert((sl.t)(0) == mk.k0);
    let p = prefix(nv, occ, m, mk);
    assert((p.t)(m) == chain(sl, mk.ka, m));
    if (p.t)(m) {
        assert forall|q: int| 0 <= q < m implies (#[trigger] mk.ka[q]) && c_after(sv, occ, mk.kl, occ.len() as int, q) by {
            assert(mk.ka[q] && (sl.c)(q));
        }
    }
    if (p.t)(m) { assert(good(sv, occ, mk.kl, mk.ka, m)); }
    if mk.k0 && good(sv, occ, mk.kl, mk.ka, m) {
        assert forall|q: int| 0 <= q < m implies (#[trigger] mk.ka[q]) && (sl.c)(q) by {
            assert(mk.ka[q] && c_after(sv, occ, mk.kl, occ.len() as int, q));
        }
        assert(all_ok(sl, mk.ka, m));
    }
}

/// Some deletion set drives t_m to 1 iff phi is satisfiable.
pub proof fn thm_reach_iff_sat(nv: int, occ: Seq<Occ>, m: int)
    requires wf(nv, occ, m),
    ensures (exists|mk: Mask| mask_ok(nv, occ, m, mk) && #[trigger] (prefix(nv, occ, m, mk).t)(m)) == sat(occ, m),
{
    if exists|mk: Mask| mask_ok(nv, occ, m, mk) && #[trigger] (prefix(nv, occ, m, mk).t)(m) {
        let mk = choose|mk: Mask| mask_ok(nv, occ, m, mk) && #[trigger] (prefix(nv, occ, m, mk).t)(m);
        lemma_prefix(nv, occ, m, mk);
        let s0 = if mk.k0 { s_t0(init()) } else { init() };
        let sv = vphase(s0, mk.kv, nv);
        lemma_vphase(s0, mk.kv, nv);
        let a = asg(nv, mk.kv);
        assert(good(sv, occ, mk.kl, mk.ka, m));
        assert forall|k: int| 0 <= k < m implies #[trigger] clause_sat(occ, k, a) by {
            assert(mk.ka[k] && c_after(sv, occ, mk.kl, occ.len() as int, k));
            assert(!(sv.c)(k));
            let q = choose|q: int| 0 <= q < occ.len() && (#[trigger] occ[q]).0 == k && mk.kl[q] && lit_true(occ[q], sv.v);
            assert((sv.v)(occ[q].1) == a(occ[q].1));
        }
        assert(sat_by(occ, m, a));
    }
    if sat(occ, m) {
        let a = choose|a: spec_fn(int) -> bool| #[trigger] sat_by(occ, m, a);
        let mk = Mask {
            k0: true,
            kv: Seq::new(nv as nat, |j: int| a(j)),
            kl: Seq::new(occ.len(), |j: int| true),
            ka: Seq::new(m as nat, |j: int| true),
            ky: true,
            kz: true,
        };
        lemma_prefix(nv, occ, m, mk);
        let s0 = s_t0(init());
        let sv = vphase(s0, mk.kv, nv);
        lemma_vphase(s0, mk.kv, nv);
        assert forall|q: int| 0 <= q < m implies (#[trigger] mk.ka[q]) && c_after(sv, occ, mk.kl, occ.len() as int, q) by {
            assert(clause_sat(occ, q, a));
            let r = choose|r: int| 0 <= r < occ.len() && (#[trigger] occ[r]).0 == q && lit_true(occ[r], a);
            assert((sv.v)(occ[r].1) == a(occ[r].1));
            assert(lit_true(occ[r], sv.v));
            assert(mk.kl[r]);
            assert(c_after(sv, occ, mk.kl, occ.len() as int, q));
            assert(mk.ka[q]);
        }
        lemma_good_intro(sv, occ, mk.kl, mk.ka, m);
        assert((prefix(nv, occ, m, mk).t)(m));
    }
}

/// M8 section 3: H1 ~I H2 iff phi is unsatisfiable.
pub proof fn thm_red3(nv: int, occ: Seq<Occ>, m: int)
    requires wf(nv, occ, m),
    ensures sim_i(nv, occ, m) == !sat(occ, m),
{
    thm_reach_iff_sat(nv, occ, m);
    assert forall|mk: Mask| mask_ok(nv, occ, m, mk) implies
        (#[trigger] st_eq(fin1(nv, occ, m, mk), fin2(nv, occ, m, mk))) == !(mk.ky && mk.kz && (prefix(nv, occ, m, mk).t)(m)) by {
        lemma_prefix(nv, occ, m, mk);
    }
    if sat(occ, m) {
        let mk0 = choose|mk: Mask| mask_ok(nv, occ, m, mk) && #[trigger] (prefix(nv, occ, m, mk).t)(m);
        let mk = Mask { ky: true, kz: true, ..mk0 };
        assert(prefix(nv, occ, m, mk) == prefix(nv, occ, m, mk0));
        assert(!st_eq(fin1(nv, occ, m, mk), fin2(nv, occ, m, mk)));
    } else {
        assert forall|mk: Mask| mask_ok(nv, occ, m, mk) implies #[trigger] st_eq(fin1(nv, occ, m, mk), fin2(nv, occ, m, mk)) by {
            if (prefix(nv, occ, m, mk).t)(m) { assert(mask_ok(nv, occ, m, mk) && (prefix(nv, occ, m, mk).t)(m)); }
        }
    }
}

} // verus!

fn main() {}
