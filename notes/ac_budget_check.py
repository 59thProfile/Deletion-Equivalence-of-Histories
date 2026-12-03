"""Actual cause with a bounded contingency (CAUSE-NOTE.md, Theorem 9; open item (c) of section 3).

AC_b(H, e, obs): some G, e not in G, |G| <= b, has obs(run(H - G)) != obs(run(H - G - e)).
mincon(H, e, obs): the least |G| for which that holds (None if AC fails).

  B1  unary steps over a 3-valued domain: Theorem 1's cylinder pipeline with a budget counter (the skip branch moves
      one unit of budget) returns mincon exactly, against brute force over all G.
  B2  affine steps over GF(2): the span pipeline with the same counter returns mincon exactly, against brute force.
  B3  classification: of the 192 non-affine Boolean two-cell maps, count those with a SELF-PASSING non-affine
      coordinate (g = f_j reads both inputs, is not affine, and with the other input at its active value g is the
      identity on its own cell's old value). Printed: the count, and that every self-passing coordinate is a
      conditional reset "t := (control active) ? t : r".
  B4  hardness: for every self-passing map f, the reduction from Multicoloured Independent Set (k colours, b = k)
      built from f plus unary maps (one-cell constant x := 0, copies and negated copies on two-cell footprints) has
      AC_k = yes iff the graph has a multicoloured independent set. Decided by a forward search with a deletion
      counter (state -> least deletions), compared with brute force over the graph.
Plants:
  'free-skip'     the skip branch costs no budget: B1 and B2 must go red (mincon collapses to 0 or 1).
  'one-copy'      one gate per check cell instead of k+1: B4 must go red (a skipped check passes for one deletion).
  'temp-inactive' each gate's control temp starts INACTIVE: deleting the copy then resets instead of skipping; B4
                  must go red.
  'non-self'      the construction is built from a non-affine map whose coordinates are not self-passing
                  (x := not(x and y) type): B4 must go red. This shows the hypothesis is load-bearing for the
                  construction, not that the problem is easy for those maps (it is open).
Scope: tested-not-proven (small random instances, counts printed; the proofs are in CAUSE-NOTE.md).

  python3 -I ac_budget_check.py [--self-test]
"""
import itertools, os, random, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ac_tractable_check as T  # noqa: E402  (same directory; standard library only)

PLANT = None

# ---------------- brute force: least |G| ----------------

def brute_min(steps, order, e, s0, o):
    """pair frontier (a, b) -> least number of deletions"""
    fr = {(s0, s0): 0}
    for lab in order:
        st = steps[lab]
        nf = {}
        if lab == e:
            for (a, b), c in fr.items():
                key = (T.apply(st, a), b)
                if nf.get(key, 1 << 30) > c:
                    nf[key] = c
        else:
            for (a, b), c in fr.items():
                for key, cc in (((T.apply(st, a), T.apply(st, b)), c), ((a, b), c + 1)):
                    if nf.get(key, 1 << 30) > cc:
                        nf[key] = cc
        fr = nf
    best = [c for (a, b), c in fr.items() if a[o] != b[o]]
    return min(best) if best else None

# ---------------- budgeted cylinder pipeline (unary) ----------------

def cost():
    return 0 if PLANT == 'free-skip' else 1

def bstep(Rs, apply_fn, skip=True):
    """Rs[c] = states from which some kept set with at most c deletions (in the rest) reaches the target"""
    out = []
    for c in range(len(Rs)):
        new = set(apply_fn(Rs[c]))
        if skip:
            src = c - cost()
            if src >= 0:
                new |= set(Rs[src])
        out.append(new)
    return out

def cyl_min(steps, order, e, s0, o, N, d, bmax):
    D = {tuple(sorted({o: a, N + o: b}.items())) for a in range(d) for b in range(d) if a != b}
    Rs = [set(D) for _ in range(bmax + 1)]
    ie = order.index(e); u, v = order[:ie], order[ie + 1:]
    for lab in reversed(v):
        fp, f = steps[lab]
        fp2 = tuple(fp) + tuple(c + N for c in fp)
        k = len(fp)
        f2 = {y: f[y[:k]] + f[y[k:]] for y in itertools.product(range(d), repeat=2 * k)}
        Rs = bstep(Rs, lambda R: T.regress(R, fp2, f2, d, skip=False))
    fp, f = steps[e]
    Rs = bstep(Rs, lambda R: T.regress(R, tuple(fp), f, d, skip=False), skip=False)
    nd = []
    for R in Rs:
        diag = set()
        for cyl in R:
            m = {}; ok = True
            for cell, val in cyl:
                cc = cell % N
                if cc in m and m[cc] != val:
                    ok = False; break
                m[cc] = val
            if ok:
                diag.add(tuple(sorted(m.items())))
        nd.append(diag)
    Rs = nd
    for lab in reversed(u):
        fp, f = steps[lab]
        Rs = bstep(Rs, lambda R: T.regress(R, tuple(fp), f, d, skip=False))
    for c, R in enumerate(Rs):
        if any(all(s0[cell] == val for cell, val in cyl) for cyl in R):
            return c
    return None

# ---------------- budgeted span pipeline (affine GF(2)) ----------------

def span_min(asteps, order, e, s0, o, N, bmax):
    U0 = T.basis([frozenset([frozenset([o]), frozenset([N + o])])])
    Us = [list(U0) for _ in range(bmax + 1)]
    ie = order.index(e); u, v = order[:ie], order[ie + 1:]

    def advance(Us, sub, skip=True):
        out = []
        for c in range(len(Us)):
            new = [T.compose(p, sub) for p in Us[c]]
            if skip and c - cost() >= 0:
                new += Us[c - cost()]
            out.append(T.basis(new))
        return out
    for lab in reversed(v):
        fp, A, b = asteps[lab]
        sub = T.affine_sub(fp, A, b); sub.update(T.affine_sub(fp, A, b, N))
        Us = advance(Us, sub)
    fp, A, b = asteps[e]
    Us = advance(Us, T.affine_sub(fp, A, b), skip=False)
    Us = advance(Us, {c + N: frozenset([frozenset([c])]) for c in range(N)}, skip=False)
    for lab in reversed(u):
        fp, A, b = asteps[lab]
        Us = advance(Us, T.affine_sub(fp, A, b))
    ev = lambda p: sum(all(s0[c] for c in m) for m in p) % 2
    for c, U in enumerate(Us):
        if any(ev(p) for p in U):
            return c
    return None

# ---------------- classification and the MIS reduction ----------------

PTS = list(itertools.product((0, 1), repeat=2))

def all_maps():
    for outs in itertools.product(PTS, repeat=4):
        yield dict(zip(PTS, outs))

def affine2(g):
    return all(g[(p, q)] ^ g[(0, 0)] ^ g[(p, 0)] ^ g[(0, q)] == 0 for p in (0, 1) for q in (0, 1))

def coord_info(f, j):
    """for coordinate j (written to position j, reading positions j and o = 1-j): None if affine; else
    (self_passing, active value a_o of position o, reset value r)."""
    g = {x: f[x][j] for x in f}
    if affine2(g):
        return None
    o = 1 - j
    def at(xj, xo):
        x = [0, 0]; x[j] = xj; x[o] = xo; return g[tuple(x)]
    for a in (0, 1):
        if at(0, a) != at(1, a):
            ident = at(0, a) == 0 and at(1, a) == 1
            r = at(0, 1 - a)
            assert at(1, 1 - a) == r  # non-affine: the other value of o makes g constant in position j
            return ident, a, r
    raise ValueError

def self_passing(f):
    for j in (0, 1):
        ci = coord_info(f, j)
        if ci and ci[0]:
            return j, ci[1], ci[2]
    return None

def non_self(f):
    """a non-affine coordinate that passes by negation (not self-passing), if every non-affine coordinate is so"""
    infos = [(j, coord_info(f, j)) for j in (0, 1)]
    if any(ci and ci[0] for _, ci in infos):
        return None
    for j, ci in infos:
        if ci:
            return j, ci[1], ci[2]
    return None

def build_mis(f, jar, classes, edges):
    """f, (j, a, r): the gate is f with the target cell at position j and a fresh control temp at position o.
    Gate semantics when self-passing: t := (temp == a) ? t : r.  Returns (steps dict, order, e, s0, obs cell)."""
    j, a, r = jar
    k = len(classes)
    copies = 1 if PLANT == 'one-copy' else k + 1
    cells = {}; init = []
    def cell(name, v):
        cells[name] = len(init); init.append(v); return cells[name]
    verts = [v for cl in classes for v in cl]
    x = {v: cell(('x', v), 1) for v in verts}
    steps = {}; order = []
    def add(fp, fn):
        lab = len(order); steps[lab] = (tuple(fp), fn); order.append(lab); return lab
    def copy(src, dst, neg):
        fn = {(p,): None for p in (0, 1)}
        fn = {y: (y[0], y[0] ^ neg) for y in PTS}
        add((src, dst), fn)
    def gate(tcell, src, want):
        """apply the gate to tcell with condition [src == want] mapped to [temp == a]"""
        tmp = cell(('tmp', len(init)), (1 - a) if PLANT == 'temp-inactive' else a)
        copy(src, tmp, neg=(want ^ a))  # temp = src ^ neg; temp == a  iff  src == want
        fp = (tcell, tmp) if j == 0 else (tmp, tcell)
        add(fp, f)
    for v in verts:
        add((x[v],), {(0,): (0,), (1,): (0,)})          # Q_v: x_v := 0 (deleting it selects v)
    # r = 0: gates are t := t AND cond, checks are 'n' cells (1 = bad), target t = 1.
    # r = 1: gates are t := t OR not cond, checks are positive cells (0 = bad), target s = 0.
    good = 1 if r == 0 else 0                           # initial value of a check cell and of the target
    col = [cell(('col', i), good) for i in range(k)]
    for i, cl in enumerate(classes):
        for v in cl:
            gate(col[i], x[v], 0)                       # stays iff x_v = 0; otherwise reset to r (colour i covered)
    ed = []
    for (u, v) in edges:
        c = cell(('e', u, v), good)
        gate(c, x[u], 1)                                # stays iff x_u = 1 (u chosen); otherwise reset to r
        gate(c, x[v], 1)
        ed.append(c)
    t = cell('t', good)
    for gm in col + ed:                                 # the check is passed when gm == r (it was reset)
        for _ in range(copies):
            gate(t, gm, r)                              # stays iff the check passed; otherwise reset (bad)
    w = cell('w', 0)
    e = len(order)
    copy(t, w, neg=(0 if good == 1 else 1))             # e: w := t (r = 0) or w := not s (r = 1)
    return steps, order, e, tuple(init), w

def decide_budget(steps, order, e, s0, o, b):
    """least deletions (<= b) of a G (e not in G) making obs differ between the runs with and without e;
    e is the last step, so this is a single-run forward search on the state with a counter."""
    assert order[-1] == e
    fr = {s0: 0}
    for lab in order[:-1]:
        st = steps[lab]; nf = {}
        for s, c in fr.items():
            for key, cc in ((T.apply(st, s), c), (s, c + 1)):
                if cc <= b and nf.get(key, 1 << 30) > cc:
                    nf[key] = cc
        fr = nf
    best = [c for s, c in fr.items() if T.apply(steps[e], s)[o] != s[o]]
    return (min(best) if best else None), len(fr)

def mis_exists(classes, edges):
    es = {frozenset(x) for x in edges}
    for pick in itertools.product(*classes):
        if all(frozenset((p, q)) not in es for p, q in itertools.combinations(pick, 2)):
            return True
    return False

def rand_graph(rng, k, per):
    classes = []; n = 0
    for i in range(k):
        m = rng.choice(per); classes.append(list(range(n, n + m))); n += m
    cand = [(p, q) for i, j in itertools.combinations(range(k), 2) for p in classes[i] for q in classes[j]]
    m = rng.randint(max(1, len(cand) // 2), len(cand))   # dense, so that both answers occur
    return classes, sorted(rng.sample(cand, m))

# ---------------- main ----------------

def main():
    rng = random.Random(120101)
    bad = {'B1': 0, 'B2': 0, 'B3': 0, 'B4': 0}
    t1 = {}; t2 = {}
    for _ in range(300):
        N = rng.choice((3, 4)); d = 3; n = rng.choice((4, 5, 6))
        steps = {l: T.rand_unary(rng, N, d) for l in range(n)}
        order = list(range(n)); rng.shuffle(order)
        e = rng.choice(order); s0 = tuple(rng.randrange(d) for _ in range(N)); o = rng.randrange(N)
        bf = brute_min(steps, order, e, s0, o)
        got = cyl_min(steps, order, e, s0, o, N, d, n)
        t1[bf] = t1.get(bf, 0) + 1
        if got != bf:
            bad['B1'] += 1
    for _ in range(300):
        N = rng.choice((3, 4)); n = rng.choice((4, 5, 6))
        pair = {l: T.rand_affine(rng, N) for l in range(n)}
        asteps = {l: pair[l][0] for l in pair}; steps = {l: pair[l][1] for l in pair}
        order = list(range(n)); rng.shuffle(order)
        e = rng.choice(order); s0 = tuple(rng.randrange(2) for _ in range(N)); o = rng.randrange(N)
        bf = brute_min(steps, order, e, s0, o)
        got = span_min(asteps, order, e, s0, o, N, n)
        t2[bf] = t2.get(bf, 0) + 1
        if got != bf:
            bad['B2'] += 1
    key = lambda kv: (kv[0] is None, kv[0] or 0)
    print("B1 unary d=3, brute mincon histogram", dict(sorted(t1.items(), key=key)))
    print("B2 affine GF(2), brute mincon histogram", dict(sorted(t2.items(), key=key)))

    maps = list(all_maps())
    nonaff = [f for f in maps if coord_info(f, 0) or coord_info(f, 1)]
    sp = [f for f in nonaff if self_passing(f)]
    ns = [f for f in nonaff if not self_passing(f)]
    by_r = {0: 0, 1: 0}
    for f in sp:
        j, a, r = self_passing(f)
        g = {x: f[x][j] for x in f}
        for xj in (0, 1):
            for xo in (0, 1):
                x = [0, 0]; x[j] = xj; x[1 - j] = xo
                want = xj if xo == a else r
                if g[tuple(x)] != want:
                    bad['B3'] += 1
        by_r[r] += 1
    if len(nonaff) != 192:
        bad['B3'] += 1
    print("B3 non-affine maps", len(nonaff), "| self-passing", len(sp), "(reset value r=0:", by_r[0], "r=1:",
          str(by_r[1]) + ") | not self-passing", len(ns))

    built = ns if PLANT == 'non-self' else sp
    tally = [0, 0]; fmax = 0; ran = 0
    for idx, f in enumerate(built):
        jar = non_self(f) if PLANT == 'non-self' else self_passing(f)
        trials = [(2, (2, 3))] * 3 + ([(3, (1, 2))] if idx % 8 == 0 else [])
        for k, per in trials:
            classes, edges = rand_graph(rng, k, per)
            steps, order, e, s0, o = build_mis(f, jar, classes, edges)
            got, fsz = decide_budget(steps, order, e, s0, o, k)
            truth = mis_exists(classes, edges)
            tally[truth] += 1; fmax = max(fmax, fsz); ran += 1
            if (got is not None) != truth:
                bad['B4'] += 1
    print("B4 MIS reduction:", ran, "instances over", len(built), "maps (no, yes) =", tally,
          "| largest frontier", fmax)
    print("mismatches:", bad)
    if PLANT is None and (min(tally) == 0 or len([c for c in t1 if c]) < 2 or len([c for c in t2 if c]) < 2):
        print("sampler blind"); return 2, bad
    return (1 if any(bad.values()) else 0), bad

if __name__ == '__main__':
    if '--self-test' in sys.argv:
        ok = True
        for plant, want in (('free-skip', ['B1', 'B2']), ('one-copy', ['B4']), ('temp-inactive', ['B4']),
                            ('non-self', ['B4'])):
            PLANT = plant
            rc, bad = main()
            red = sorted(k for k, v in bad.items() if v)
            print("plant", plant + ": red", red, "(expected", str(want) + ")")
            ok &= red == want
        PLANT = None
        rc0, _ = main()
        sys.exit(0 if ok and rc0 == 0 else 1)
    sys.exit(main()[0])
