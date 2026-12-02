"""Original Halpern-Pearl cause by deletion is in P for unary steps and for affine steps over GF(2) (CAUSE-NOTE.md,
Theorem 7, tractable side). Same pipelines as ac_tractable_check.py (Theorem 1), started from the original-HP target
  Diff_HP = { (a, b) : obs(a) = o*, obs(b) != o* }    (run A keeps e, run B deletes it; o* = the actual outcome)
instead of { obs(a) != obs(b) }. For unary steps Diff_HP is a union of width-2 cylinders; over GF(2) its indicator
(a_o + o* + 1)(b_o + o*) has degree 2, inside Theorem 1(ii)'s bound 2w(p-1) = 2.
  Q1  unary, 3-valued: cylinder pipeline = brute force; widest cylinder <= 2
  Q2  affine GF(2): span pipeline = brute force; degree <= 2
Brute force is the pair frontier with the final test a[o] = o* and b[o] != o*.
Plant 'no-skip' (regression without the skip branch) must turn Q1 and Q2 red.
  python3 -I hp_tractable_check.py [--self-test]
"""
import os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import ac_tractable_check as T

def run(steps, order, s0):
    s = s0
    for l in order:
        s = T.apply(steps[l], s)
    return s

def brute_hp(steps, order, e, s0, o, ostar):
    fr = {(s0, s0)}
    for lab in order:
        st = steps[lab]
        fr = {(T.apply(st, a), b) for a, b in fr} if lab == e else fr | {(T.apply(st, a), T.apply(st, b)) for a, b in fr}
    return any(a[o] == ostar and b[o] != ostar for a, b in fr)

def cyl_hp(steps, order, e, s0, o, N, d, ostar):
    import itertools
    R = {tuple(sorted({o: ostar, N + o: b}.items())) for b in range(d) if b != ostar}
    ie = order.index(e); u, v = order[:ie], order[ie + 1:]; widest = 2
    for lab in reversed(v):
        fp, f = steps[lab]; fp2 = tuple(fp) + tuple(c + N for c in fp); k = len(fp)
        f2 = {y: f[y[:k]] + f[y[k:]] for y in itertools.product(range(d), repeat=len(fp2))}
        R = T.regress(R, fp2, f2, d); widest = max([widest] + [len(c) for c in R])
    fp, f = steps[e]; R = T.regress(R, tuple(fp), f, d, skip=False)
    diag = set()
    for c in R:
        m = {}; ok = True
        for cell, val in c:
            if cell % N in m and m[cell % N] != val:
                ok = False; break
            m[cell % N] = val
        if ok:
            diag.add(tuple(sorted(m.items())))
    R = diag
    for lab in reversed(u):
        fp, f = steps[lab]; R = T.regress(R, tuple(fp), f, d); widest = max([widest] + [len(c) for c in R])
    return any(all(s0[c] == val for c, val in cy) for cy in R), widest

def span_hp(asteps, order, e, s0, o, N, ostar):
    one = frozenset([frozenset()])
    la = frozenset([frozenset([o])] + ([] if ostar else [frozenset()]))          # a_o + o* + 1
    lb = frozenset([frozenset([N + o])] + ([frozenset()] if ostar else []))      # b_o + o*
    U = T.basis([T.pmul(la, lb)])
    ie = order.index(e); u, v = order[:ie], order[ie + 1:]; deg = 2
    for lab in reversed(v):
        fp, A, b = asteps[lab]; sub = T.affine_sub(fp, A, b); sub.update(T.affine_sub(fp, A, b, N))
        U = T.basis((U if T.PLANT != 'no-skip' else []) + [T.compose(p, sub) for p in U])
        deg = max([deg] + [len(m) for p in U for m in p])
    fp, A, b = asteps[e]
    U = T.basis([T.compose(p, T.affine_sub(fp, A, b)) for p in U])
    U = T.basis([T.compose(p, {c + N: frozenset([frozenset([c])]) for c in range(N)}) for p in U])
    for lab in reversed(u):
        fp, A, b = asteps[lab]
        U = T.basis((U if T.PLANT != 'no-skip' else []) + [T.compose(p, T.affine_sub(fp, A, b)) for p in U])
        deg = max([deg] + [len(m) for p in U for m in p])
    ev = lambda p: sum(all(s0[c] for c in m) for m in p) % 2
    return any(ev(p) for p in U), deg

def main():
    rng = random.Random(113002)
    bad = {'Q1': 0, 'Q2': 0}; tally = {'Q1': [0, 0], 'Q2': [0, 0]}; wmax = dmax = 0
    for _ in range(400):
        N = rng.choice((3, 4)); d = 3; n = rng.choice((4, 5, 6))
        steps = {l: T.rand_unary(rng, N, d) for l in range(n)}
        order = list(range(n)); rng.shuffle(order)
        e = rng.choice(order); s0 = tuple(rng.randrange(d) for _ in range(N)); o = rng.randrange(N)
        ostar = run(steps, order, s0)[o]
        bf = brute_hp(steps, order, e, s0, o, ostar); ans, w = cyl_hp(steps, order, e, s0, o, N, d, ostar)
        tally['Q1'][bf] += 1; wmax = max(wmax, w); bad['Q1'] += (ans != bf or w > 2)
    for _ in range(400):
        N = rng.choice((3, 4)); n = rng.choice((4, 5, 6))
        pair = {l: T.rand_affine(rng, N) for l in range(n)}
        asteps = {l: pair[l][0] for l in pair}; steps = {l: pair[l][1] for l in pair}
        order = list(range(n)); rng.shuffle(order)
        e = rng.choice(order); s0 = tuple(rng.randrange(2) for _ in range(N)); o = rng.randrange(N)
        ostar = run(steps, order, s0)[o]
        bf = brute_hp(steps, order, e, s0, o, ostar); ans, dg = span_hp(asteps, order, e, s0, o, N, ostar)
        tally['Q2'][bf] += 1; dmax = max(dmax, dg); bad['Q2'] += (ans != bf or dg > 2)
    print("Q1 unary d=3 (no, yes)", tally['Q1'], "widest", wmax, "| Q2 affine (no, yes)", tally['Q2'], "max degree", dmax)
    print("mismatches:", bad)
    if T.PLANT is None and min(tally['Q1'] + tally['Q2']) == 0:
        print("sampler blind"); return 2, bad
    return (1 if any(bad.values()) else 0), bad

if __name__ == '__main__':
    if '--self-test' in sys.argv:
        T.PLANT = 'no-skip'; rc, bad = main(); red = sorted(k for k, v in bad.items() if v)
        print("plant no-skip: red", red, "(expected Q1, Q2)"); T.PLANT = None
        rc0, _ = main(); sys.exit(0 if red == ['Q1', 'Q2'] and rc0 == 0 else 1)
    sys.exit(main()[0])
