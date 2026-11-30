"""Actual cause by deletion is in P for unary steps (any domain) and for affine steps over GF(2) (CAUSE-NOTE.md,
Theorem 1). This checks the two algorithms of that theorem against brute force.

AC(H, e, obs): some G with e not in G has obs(run(H - G)) != obs(run(H - G - e)).  Write H = u e v. Both runs agree
up to e (they delete the same labels of u), so AC holds iff some s in CFS(s0, u) has Reach((e(s), s), v, Diff) in the
lockstep pair system, where every label of v acts as sigma x sigma and Diff = { obs_A != obs_B }.
The algorithm: regress Diff along v in the pair system (skip-or-apply), then pull back through e x id (apply only,
e is never deleted), restrict to the diagonal (copy B's cell c := copy A's cell c), then regress along u in the single
system, and test s0.
  T1  unary steps over a 3-valued domain, cylinder regression with narrowest covers: the answer equals brute force,
      and no cylinder is ever wider than 2 (the width of Diff for a one-cell observer) -- W-NOTE Theorem 4(a) applied
      to the product, which is W because unary maps are product-closed (product_unary_check.py U4).
  T2  affine steps over GF(2), span of multilinear polynomials (paper Theorem "Affine steps"): the answer equals
      brute force, and the degree never exceeds 1 (x_oA + x_oB has degree 1; affine substitution and the diagonal keep degree).
Plants: 'no-skip' (regression without the skip branch) must turn T1 and T2 red.
Scope: tested-not-proven (random small instances, counts printed).

  python3 -I ac_tractable_check.py [--self-test]
"""
import itertools, random, sys

PLANT = None

# ---------------- brute force ----------------

def apply(step, s):
    fp, f = step
    out = list(s)
    for c, v in zip(fp, f[tuple(s[c] for c in fp)]):
        out[c] = v
    return tuple(out)

def brute(steps, order, e, s0, o):
    fr = {(s0, s0)}
    for lab in order:
        st = steps[lab]
        if lab == e:
            fr = {(apply(st, a), b) for a, b in fr}
        else:
            fr = fr | {(apply(st, a), apply(st, b)) for a, b in fr}
    return any(a[o] != b[o] for a, b in fr)

# ---------------- cylinder pipeline (unary) ----------------

def local_preimage_cover(fp, f, pi, d):
    """cylinders (as dicts) covering { s : step(s) in [pi] }, split as pi outside fp plus narrowest local covers"""
    outside = {c: v for c, v in pi.items() if c not in fp}
    inside = {j: pi[c] for j, c in enumerate(fp) if c in pi}
    pts = list(itertools.product(range(d), repeat=len(fp)))
    Q = [y for y in pts if all(f[y][j] == v for j, v in inside.items())]
    Qs = set(Q); covers = set()
    for y in Q:
        for r in range(len(fp) + 1):
            done = False
            for sub in itertools.combinations(range(len(fp)), r):
                if all(z in Qs for z in pts if all(z[j] == y[j] for j in sub)):
                    covers.add(tuple((j, y[j]) for j in sub)); done = True; break
            if done:
                break
    out = []
    for cov in covers:
        cyl = dict(outside); ok = True
        for j, v in cov:
            c = fp[j]
            if c in cyl and cyl[c] != v:
                ok = False; break
            cyl[c] = v
        if ok:
            out.append(cyl)
    return out

def norm(R):
    return {tuple(sorted(c.items())) for c in R}

def regress(R, fp, f, d, skip=True):
    out = set(R) if (skip and PLANT != 'no-skip') else set()
    for c in R:
        out |= norm(local_preimage_cover(fp, f, dict(c), d))
    return out

def cyl_pipeline(steps, order, e, s0, o, N, d):
    R = {tuple(sorted({o: a, N + o: b}.items())) for a in range(d) for b in range(d) if a != b}
    ie = order.index(e); u, v = order[:ie], order[ie + 1:]
    widest = 2
    for lab in reversed(v):
        fp, f = steps[lab]
        fp2 = tuple(fp) + tuple(c + N for c in fp)
        pts = list(itertools.product(range(d), repeat=len(fp2)))
        k = len(fp)
        f2 = {y: f[y[:k]] + f[y[k:]] for y in pts}
        R = regress(R, fp2, f2, d)
        widest = max([widest] + [len(c) for c in R])
    fp, f = steps[e]
    R = regress(R, tuple(fp), f, d, skip=False)       # e x id: apply only
    diag = set()
    for c in R:
        m = {}; ok = True
        for cell, val in c:
            cc = cell % N
            if cc in m and m[cc] != val:
                ok = False; break
            m[cc] = val
        if ok:
            diag.add(tuple(sorted(m.items())))
    R = diag
    for lab in reversed(u):
        fp, f = steps[lab]
        R = regress(R, tuple(fp), f, d)
        widest = max([widest] + [len(c) for c in R])
    return any(all(s0[c] == val for c, val in cyl) for cyl in R), widest

# ---------------- span pipeline (affine over GF(2)) ----------------
# a polynomial is a frozenset of monomials; a monomial is a frozenset of variable indices (multilinear, GF(2))

def pmul(p, q):
    out = set()
    for a in p:
        for b in q:
            m = a | b
            out ^= {m}
    return frozenset(out)

def compose(poly, sub):
    """substitute variable c by polynomial sub[c] (variables not in sub stay)"""
    out = frozenset()
    for mono in poly:
        term = frozenset([frozenset()])
        for c in mono:
            term = pmul(term, sub.get(c, frozenset([frozenset([c])])))
        out = frozenset(set(out) ^ set(term))
    return out

def affine_sub(fp, A, b, offset=0):
    """step x_S := A x_S + b; returns substitution {cell: polynomial}"""
    sub = {}
    for j, c in enumerate(fp):
        terms = set()
        for i, c2 in enumerate(fp):
            if A[j][i]:
                terms ^= {frozenset([c2 + offset])}
        if b[j]:
            terms ^= {frozenset()}
        sub[c + offset] = frozenset(terms)
    return sub

def basis(polys):
    rows = []
    for p in polys:
        p = set(p)
        for piv, r in rows:
            if piv in p:
                p ^= r
        if p:
            piv = max(p, key=lambda m: (len(m), sorted(m)))
            rows = [(pv, (r ^ p) if piv in r else r) for pv, r in rows]
            rows.append((piv, p))
    return [frozenset(r) for _, r in rows]

def span_pipeline(asteps, order, e, s0, o, N):
    U = basis([frozenset([frozenset([o]), frozenset([N + o])])])
    ie = order.index(e); u, v = order[:ie], order[ie + 1:]
    deg = 1
    for lab in reversed(v):
        fp, A, b = asteps[lab]
        sub = affine_sub(fp, A, b); sub.update(affine_sub(fp, A, b, N))
        new = [compose(p, sub) for p in U]
        U = basis((U if PLANT != 'no-skip' else []) + new)
        deg = max([deg] + [len(m) for p in U for m in p])
    fp, A, b = asteps[e]
    U = basis([compose(p, affine_sub(fp, A, b)) for p in U])
    U = basis([compose(p, {c + N: frozenset([frozenset([c])]) for c in range(N)}) for p in U])
    for lab in reversed(u):
        fp, A, b = asteps[lab]
        new = [compose(p, affine_sub(fp, A, b)) for p in U]
        U = basis((U if PLANT != 'no-skip' else []) + new)
        deg = max([deg] + [len(m) for p in U for m in p])
    ev = lambda p: sum(all(s0[c] for c in m) for m in p) % 2
    return any(ev(p) for p in U), deg

# ---------------- instances ----------------

def rand_unary(rng, N, d):
    k = rng.choice((1, 2)); fp = tuple(rng.sample(range(N), k))
    src = [rng.randrange(k) for _ in range(k)]
    h = [[rng.randrange(d) for _ in range(d)] for _ in range(k)]
    pts = itertools.product(range(d), repeat=k)
    return fp, {y: tuple(h[j][y[src[j]]] for j in range(k)) for y in pts}

def rand_affine(rng, N):
    k = rng.choice((1, 2)); fp = tuple(rng.sample(range(N), k))
    A = [[rng.randrange(2) for _ in range(k)] for _ in range(k)]
    b = [rng.randrange(2) for _ in range(k)]
    f = {}
    for y in itertools.product((0, 1), repeat=k):
        f[y] = tuple((sum(A[j][i] * y[i] for i in range(k)) + b[j]) % 2 for j in range(k))
    return (fp, A, b), (fp, f)

def main():
    rng = random.Random(112901)
    bad = {'T1': 0, 'T2': 0}; tally = {'T1': [0, 0], 'T2': [0, 0]}; wmax = 0; dmax = 0
    for _ in range(400):
        N = rng.choice((3, 4)); d = 3; n = rng.choice((4, 5, 6))
        steps = {l: rand_unary(rng, N, d) for l in range(n)}
        order = list(range(n)); rng.shuffle(order)
        e = rng.choice(order); s0 = tuple(rng.randrange(d) for _ in range(N)); o = rng.randrange(N)
        bf = brute(steps, order, e, s0, o)
        ans, w = cyl_pipeline(steps, order, e, s0, o, N, d)
        tally['T1'][bf] += 1; wmax = max(wmax, w)
        if ans != bf or w > 2:
            bad['T1'] += 1
    for _ in range(400):
        N = rng.choice((3, 4)); n = rng.choice((4, 5, 6))
        pair = {l: rand_affine(rng, N) for l in range(n)}
        asteps = {l: pair[l][0] for l in pair}; steps = {l: pair[l][1] for l in pair}
        order = list(range(n)); rng.shuffle(order)
        e = rng.choice(order); s0 = tuple(rng.randrange(2) for _ in range(N)); o = rng.randrange(N)
        bf = brute(steps, order, e, s0, o)
        ans, dg = span_pipeline(asteps, order, e, s0, o, N)
        tally['T2'][bf] += 1; dmax = max(dmax, dg)
        if ans != bf or dg > 1:
            bad['T2'] += 1
    print("T1 unary d=3: instances (no, yes)", tally['T1'], "widest cylinder", wmax, "| T2 affine GF(2):",
          tally['T2'], "max degree", dmax)
    print("mismatches:", bad)
    if PLANT is None and min(tally['T1'] + tally['T2']) == 0:
        print("sampler blind"); return 2, bad
    return (1 if any(bad.values()) else 0), bad

if __name__ == '__main__':
    if '--self-test' in sys.argv:
        PLANT = 'no-skip'
        rc, bad = main()
        red = sorted(k for k, v in bad.items() if v)
        print("plant no-skip: red", red, "(expected T1, T2)")
        PLANT = None
        rc0, _ = main()
        sys.exit(0 if red == ['T1', 'T2'] and rc0 == 0 else 1)
    sys.exit(main()[0])
