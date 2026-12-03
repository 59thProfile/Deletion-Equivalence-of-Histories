"""Bounded-contingency actual cause is W[1]-hard for EVERY non-affine Boolean two-cell map (CAUSE-NOTE.md, Theorem 9(c),
second construction: the token route). ac_budget_check.py B4 covers the 112 self-passing maps with a value
construction; this one routes the DIFFERENCE between the two lockstep runs instead, which a deletion can only stop.

A non-affine coordinate j of f, with the other position o at its active value a, maps its own cell by pi (identity or
negation); at the other value it writes the constant r. A *gate* on a self cell z with a fresh control temp:
    tmp := lit(src)  (copy),   f on (z, tmp) with z at position j:   z := (tmp == a) ? pi(z) : r.
Route gate P(z, carrier, cond): z := lit(x) first (z starts at a value with pi(z) = r), then a gate with the carrier in
the control. If the two runs differ in the control (one active, one not), z ends as pi(z) in one and r in the other:
the difference passes iff pi(z) != r, i.e. iff the condition on x holds.
Merge of a path output A into a stage cell C (C starts at not r): the gate with tmp := lit(A), twice (fresh temps).
A path that was stopped leaves A = r in both runs, mapped to active, and a doubled active gate is pi(pi(C)) = C.
Reduction from Multicoloured Independent Set, b = k: x_v (1), Q_v: x_v := 0 (deleting Q_v chooses v); e: T0 := not r;
colour stage i: for v in V_i a path P(z, carrier, x_v = 1) merged into C_i; edge stage uv: paths P(z, carrier, x_u = 0)
and P(z, carrier, x_w = 0) merged into C_uv; stages in series; observer = the last stage cell.
  B5  for all 192 non-affine maps, AC_k = yes iff the graph has a multicoloured independent set (pair frontier with a
      deletion counter, exact), on random 2-colour graphs and some 3-colour ones.
Plants:
  'single-merge'  each merge gate once instead of twice: B5 must go red on some negating map.
  'z-live'        z starts at a value with pi(z) != r, so a deleted condition copy passes the token: B5 must go red.
Scope: tested-not-proven (the proof is in CAUSE-NOTE.md).

  python3 -I ac_budget_token_check.py [--self-test]
"""
import itertools, os, random, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ac_budget_check as B  # noqa: E402
import ac_tractable_check as T  # noqa: E402

PLANT = None

def coord(f):
    for j in (0, 1):
        g = {x: f[x][j] for x in f}
        if B.affine2(g):
            continue
        o = 1 - j
        def at(xj, xo):
            x = [0, 0]; x[j] = xj; x[o] = xo; return g[tuple(x)]
        for a in (0, 1):
            if at(0, a) != at(1, a):
                pi = (at(0, a), at(1, a))          # pi(0), pi(1)
                return j, a, at(0, 1 - a), pi
    return None

def build(f, cj, classes, edges):
    j, a, r, pi = cj
    nr = 1 - r
    cells = []
    def cell(v):
        cells.append(v); return len(cells) - 1
    steps = {}; order = []
    def add(fp, fn):
        lab = len(order); steps[lab] = (tuple(fp), fn); order.append(lab); return lab
    def copy(src, dst, table):          # dst := table[src]
        add((src, dst), {y: (y[0], table[y[0]]) for y in B.PTS})
    def gate(z, src, table):
        tmp = cell(1 - a)               # a deleted copy leaves the control inactive: z := r in both runs
        copy(src, tmp, table)
        add((z, tmp) if j == 0 else (tmp, z), f)
    to_ctrl = {r: a, nr: 1 - a}         # r -> active
    zdead = [v for v in (0, 1) if pi[v] == r][0]
    zlive = 1 - zdead
    verts = [v for cl in classes for v in cl]
    x = {v: cell(1) for v in verts}
    for v in verts:
        add((x[v],), {(0,): (0,), (1,): (0,)})
    T0 = cell(r)
    e = add((T0,), {(0,): (nr,), (1,): (nr,)})
    def path(carrier, xv, want):
        z = cell(zlive if PLANT == 'z-live' else zdead)
        copy(xv, z, {want: zlive, 1 - want: zdead})   # pi(z) != r iff x_v == want
        gate(z, carrier, to_ctrl)
        return z
    def merge(C, A):
        for _ in range(1 if PLANT == 'single-merge' else 2):
            gate(C, A, to_ctrl)
    carrier = T0
    for cl in classes:
        C = cell(nr)
        outs = [path(carrier, x[v], 1) for v in cl]
        for A in outs:
            merge(C, A)
        carrier = C
    for (u, w) in edges:
        C = cell(nr)
        outs = [path(carrier, x[u], 0), path(carrier, x[w], 0)]
        for A in outs:
            merge(C, A)
        carrier = C
    return steps, order, e, tuple(cells), carrier

def decide(steps, order, e, s0, o, b):
    fr = {(s0, s0): 0}
    for lab in order:
        st = steps[lab]; nf = {}
        for (p, q), c in fr.items():
            opts = [((T.apply(st, p), q), c)] if lab == e else \
                   [((T.apply(st, p), T.apply(st, q)), c), ((p, q), c + 1)]
            for key, cc in opts:
                if cc <= b and nf.get(key, 1 << 30) > cc:
                    nf[key] = cc
        fr = nf
    best = [c for (p, q), c in fr.items() if p[o] != q[o]]
    return (min(best) if best else None), len(fr)

def main():
    rng = random.Random(120102)
    maps = [f for f in B.all_maps() if coord(f)]
    bad = {'B5': 0}; tally = [0, 0]; fmax = 0; neg_bad = 0; ran = 0; nneg = 0
    for idx, f in enumerate(maps):
        cj = coord(f); neg = B.self_passing(f) is None; nneg += neg
        trials = [(2, (2, 3))] * 2 + ([(3, (1, 2))] if idx % 12 == 0 else [])
        for k, per in trials:
            classes, edges = B.rand_graph(rng, k, per)
            steps, order, e, s0, o = build(f, cj, classes, edges)
            got, fsz = decide(steps, order, e, s0, o, k)
            truth = B.mis_exists(classes, edges)
            tally[truth] += 1; fmax = max(fmax, fsz); ran += 1
            if (got is not None) != truth:
                bad['B5'] += 1; neg_bad += neg
    print("B5 token route:", ran, "instances over", len(maps), "maps (" + str(nneg), "with no self-passing coordinate) (no, yes) =", tally,
          "| largest pair frontier", fmax)
    print("mismatches:", bad, "of which on maps with no self-passing coordinate", neg_bad)
    if len(maps) != 192 or nneg != 80:
        print("classification drifted"); return 1, bad
    if PLANT is None and min(tally) == 0:
        print("sampler blind"); return 2, bad
    return (1 if any(bad.values()) else 0), bad

if __name__ == '__main__':
    if '--self-test' in sys.argv:
        ok = True
        for plant in ('single-merge', 'z-live'):
            PLANT = plant
            rc, bad = main()
            print("plant", plant + ": rc", rc, "(expected 1)")
            ok &= rc == 1
        PLANT = None
        rc0, _ = main()
        sys.exit(0 if ok and rc0 == 0 else 1)
    sys.exit(main()[0])
