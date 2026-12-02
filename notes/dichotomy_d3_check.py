"""Actual cause by deletion over domains of three or more values: the dichotomy for footprint <= 2 with all unary
maps (CAUSE-NOTE.md, Theorem 8).

Domain D = {0..d-1}, d >= 2. A step map of footprint <= 2 has output coordinates g_j(p, q). A coordinate is
  unary      if it reads at most one input;
  XOR form   if it reads both, takes exactly two values {s, t}, and [g = s] = alpha(p) xor beta(q) for Boolean
             alpha, beta on D.
Theorem 8. For a class C of maps of footprint <= 2 over D that contains every unary map, AC is in P when every
coordinate of every map in C is unary or XOR form, and NP-complete otherwise.

Claims checked here:
  R0  exhaustive at d = 3 over all 3^9 two-input coordinates, sampled at d = 4: a coordinate is "one-hot affine"
      (every value indicator [g = w] equals A_w(p) xor B_w(q)) iff it is unary or XOR form.
  R3  same sets: a coordinate that reads both inputs admits conditional passing (carrier p, control q; see below)
      iff it is not XOR form. At d = 2 the XOR-form coordinates are exactly the non-unary affine ones.
  R1  (P side) the one-hot span algorithm equals brute force on random d = 3 histories whose steps are unary maps
      and two-cell maps with unary or XOR-form coordinates, and the degree never exceeds 2.
  R2  (NP side) for random maps at d = 3 and d = 4 with a coordinate that is neither unary nor XOR form, the
      gadget of CAUSE-NOTE.md section 3 (Theorem 8 proof) has AC = SAT on random small CNFs.
Conditional passing for g(p, q): values a != b of p, c (active) and c' (inactive) of q, and a map h: D -> D with
h(g(a,c)) != h(g(b,c)) and h(g(a,c')) = h(g(b,c')).
Plants (each must turn its claim red): 'onehot-p-only' (one-hot affine read as "a function of p": R0), 'h-id'
(conditional passing with h the identity only: R3), 'no-skip' (span regression without the skip branch: R1), 'no-h' (the
gadget reads Y raw instead of h(Y): R2), 'output-on-carrier' (the gate's output lands on the carrier: R2).
Scope: tested-not-proven (the proofs are in CAUSE-NOTE.md; this catches errors on small instances).

  python3 -I dichotomy_d3_check.py [--self-test]
"""
import itertools, random, sys

PLANT = None

# ---------------- coordinate classification ----------------

def reads(g, d):
    rp = any(g[(p, q)] != g[(0, q)] for p in range(d) for q in range(d))
    rq = any(g[(p, q)] != g[(p, 0)] for p in range(d) for q in range(d))
    return rp, rq

def onehot_affine_ind(M, d):
    """M[p][q] in {0,1}; returns (A, B) with M = A(p) xor B(q), or None"""
    B = [M[0][q] for q in range(d)]
    A = [M[p][0] ^ B[0] for p in range(d)]
    if all(M[p][q] == A[p] ^ B[q] for p in range(d) for q in range(d)):
        return A, B
    return None

def onehot_affine(g, d):
    if PLANT == 'onehot-p-only':
        return all(len({g[(p, q)] for q in range(d)}) == 1 for p in range(d))
    return all(onehot_affine_ind([[int(g[(p, q)] == w) for q in range(d)] for p in range(d)], d) is not None
               for w in range(d))

def xor_form(g, d):
    rp, rq = reads(g, d)
    vals = sorted(set(g.values()))
    if not (rp and rq) or len(vals) != 2:
        return False
    return onehot_affine_ind([[int(g[(p, q)] == vals[0]) for q in range(d)] for p in range(d)], d) is not None

def cond_pass(g, d):
    """(a, b, c, c', h) with carrier p and control q, or None"""
    for a, b in itertools.permutations(range(d), 2):
        for c in range(d):
            s1, s2 = g[(a, c)], g[(b, c)]
            if s1 == s2:
                continue
            for c2 in range(d):
                m1, m2 = g[(a, c2)], g[(b, c2)]
                if m1 == m2:
                    h = list(range(d))
                elif {m1, m2} != {s1, s2} and PLANT != 'h-id':
                    h = [0 if x in (m1, m2) else 1 if x == s1 else 2 for x in range(d)]
                else:
                    continue
                if h[s1] != h[s2] and h[m1] == h[m2]:
                    return a, b, c, c2, h
                raise AssertionError("h construction failed")
    return None

def rand_xor(rng, d):
    s, t = rng.sample(range(d), 2)
    al = [rng.randrange(2) for _ in range(d)]; be = [rng.randrange(2) for _ in range(d)]
    if len(set(al)) < 2: al[rng.randrange(d)] ^= 1
    if len(set(be)) < 2: be[rng.randrange(d)] ^= 1
    return {(p, q): (s if al[p] ^ be[q] else t) for p in range(d) for q in range(d)}

def r0_r3():
    bad = {'R0': 0, 'R3': 0}; tally = {}
    pts3 = [(p, q) for p in range(3) for q in range(3)]
    def judge(g, d):
        rp, rq = reads(g, d)
        un = not (rp and rq); xf = xor_form(g, d)
        key = 'unary' if un else ('xor' if xf else 'hard')
        tally[(d, key)] = tally.get((d, key), 0) + 1
        if onehot_affine(g, d) != (un or xf):
            bad['R0'] += 1
        if not un and (cond_pass(g, d) is None) != xf:
            bad['R3'] += 1
    for outs in itertools.product(range(3), repeat=9):
        judge(dict(zip(pts3, outs)), 3)
    rng = random.Random(1130)
    for _ in range(6000):
        d = 4
        r = rng.random()
        if r < 0.3:
            g = rand_xor(rng, d)
        elif r < 0.5:
            g = rand_xor(rng, d); k = (rng.randrange(d), rng.randrange(d)); g[k] = rng.randrange(d)
        elif r < 0.6:
            h = [rng.randrange(d) for _ in range(d)]; g = {(p, q): h[p] for p in range(d) for q in range(d)}
        else:
            g = {(p, q): rng.randrange(rng.choice((2, d))) for p in range(d) for q in range(d)}
        judge(g, d)
    # d = 2: XOR form == non-unary affine
    d2bad = 0
    pts2 = [(p, q) for p in range(2) for q in range(2)]
    for outs in itertools.product(range(2), repeat=4):
        g = dict(zip(pts2, outs)); rp, rq = reads(g, 2)
        aff = all(g[(p, q)] ^ g[(0, 0)] ^ g[(p, 0)] ^ g[(0, q)] == 0 for p, q in pts2)
        if (rp and rq) and xor_form(g, 2) != aff:
            d2bad += 1
    bad['R3'] += d2bad
    return bad, tally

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

# ---------------- one-hot span pipeline (P side) ----------------
# variable (cell, value) -> cell * d + value; copy B cells are N..2N-1. Polynomials: frozensets of monomials
# (frozensets of variables), multilinear over GF(2), reduced on one-hot points (two values of one cell -> 0).

class Ring:
    def __init__(self, d):
        self.d = d
    def ok(self, m):
        cells = [v // self.d for v in m]
        return len(cells) == len(set(cells))
    def mul(self, p, q):
        out = set()
        for a in p:
            for b in q:
                m = a | b
                if self.ok(m):
                    out ^= {m}
        return frozenset(out)
    def compose(self, poly, sub):
        out = set()
        for mono in poly:
            term = frozenset([frozenset()])
            for v in mono:
                term = self.mul(term, sub.get(v, frozenset([frozenset([v])])))
            out ^= set(term)
        return frozenset(out)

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

def step_sub(fp, f, d, offset):
    """substitution {var: degree-<=1 polynomial} for one step, from the one-hot affine form of each coordinate"""
    var = lambda c, v: (c + offset) * d + v
    sub = {}
    for j, c in enumerate(fp):
        for w in range(d):
            if len(fp) == 1:
                terms = {frozenset([var(fp[0], p)]) for p in range(d) if f[(p,)][0] == w}
            else:
                M = [[int(f[(p, q)][j] == w) for q in range(d)] for p in range(d)]
                AB = onehot_affine_ind(M, d)
                if AB is None:
                    raise ValueError("coordinate not one-hot affine")
                A, B = AB; terms = set()
                for p in range(d):
                    if A[p]: terms ^= {frozenset([var(fp[0], p)])}
                for q in range(d):
                    if B[q]: terms ^= {frozenset([var(fp[1], q)])}
            sub[var(c, w)] = frozenset(terms)
    return sub

def span_pipeline(steps, order, e, s0, o, N, d):
    R = Ring(d)
    diff = {frozenset()} | {frozenset([o * d + v, (N + o) * d + v]) for v in range(d)}
    U = basis([frozenset(diff)])
    ie = order.index(e); u, v = order[:ie], order[ie + 1:]
    deg = 2
    for lab in reversed(v):
        fp, f = steps[lab]
        sub = step_sub(fp, f, d, 0); sub.update(step_sub(fp, f, d, N))
        new = [R.compose(p, sub) for p in U]
        U = basis((U if PLANT != 'no-skip' else []) + new)
        deg = max([deg] + [len(m) for p in U for m in p])
    fp, f = steps[e]
    U = basis([R.compose(p, step_sub(fp, f, d, 0)) for p in U])
    U = basis([R.compose(p, {(N + c) * d + w: frozenset([frozenset([c * d + w])])
                             for c in range(N) for w in range(d)}) for p in U])
    for lab in reversed(u):
        fp, f = steps[lab]
        new = [R.compose(p, step_sub(fp, f, d, 0)) for p in U]
        U = basis((U if PLANT != 'no-skip' else []) + new)
        deg = max([deg] + [len(m) for p in U for m in p])
    on = {c * d + s0[c] for c in range(N)}
    ev = lambda p: sum(m <= on for m in p) % 2
    return any(ev(p) for p in U), deg

def rand_p_step(rng, N, d, stats):
    r = rng.random()
    if r < 0.2:
        c = rng.randrange(N); h = [rng.randrange(d) for _ in range(d)]
        return (c,), {(p,): (h[p],) for p in range(d)}
    fp = tuple(rng.sample(range(N), 2)); coords = []
    for j in range(2):
        if rng.random() < 0.55:
            g = rand_xor(rng, d); stats['xor'] += 1
        else:
            src = rng.randrange(2); h = [rng.randrange(d) for _ in range(d)]
            g = {(p, q): h[(p, q)[src]] for p in range(d) for q in range(d)}
        coords.append(g)
    return fp, {(p, q): (coords[0][(p, q)], coords[1][(p, q)]) for p in range(d) for q in range(d)}

def r1():
    rng = random.Random(113001)
    bad = 0; tally = [0, 0]; dmax = 0; stats = {'xor': 0}
    for _ in range(300):
        N = rng.choice((3, 4)); d = 3; n = rng.choice((4, 5, 6))
        steps = {l: rand_p_step(rng, N, d, stats) for l in range(n)}
        order = list(range(n)); rng.shuffle(order)
        e = rng.choice(order); s0 = tuple(rng.randrange(d) for _ in range(N)); o = rng.randrange(N)
        bf = brute(steps, order, e, s0, o)
        ans, dg = span_pipeline(steps, order, e, s0, o, N, d)
        tally[bf] += 1; dmax = max(dmax, dg)
        if ans != bf or dg > 2:
            bad += 1
    return bad, tally, dmax, stats['xor']

# ---------------- the gadget (NP side) ----------------

def hard_coord(f, d):
    """(j, G, witness) with G(carrier, control) = f_j, carrier at position 1-j, control and output at position j"""
    for j in (0, 1):
        def G(p, q, j=j):
            x = [0, 0]; x[1 - j] = p; x[j] = q
            return f[tuple(x)][j]
        g = {(p, q): G(p, q) for p in range(d) for q in range(d)}
        rp, rq = reads(g, d)
        if rp and rq and not xor_form(g, d):
            w = cond_pass(g, d)
            assert w is not None
            return j, G, w
    return None

def build(f, d, cnf, n):
    j, G, (a, b, c, c2, h) = hard_coord(f, d)
    o = 1 - j
    if PLANT == 'no-h':
        h = list(range(d))
    cells = {}
    def cell(name, init):
        cells[name] = (len(cells), init); return cells[name][0]
    for i in range(n):
        cell(f'x{i}', 0)
    cell('T0', a)
    for C in range(1, len(cnf) + 1):
        cell(f'T{C}', c)
    def unary(src, dst, mp):        # (src, dst) := (src, mp[src])
        return (src, dst), {(p, q): (p, mp[p]) for p in range(d) for q in range(d)}
    def sep(u0, u1):                # map into {a, b} with u0 -> a, u1 -> b
        return [b if x == u1 else a for x in range(d)]
    steps = []
    for i in range(n):
        steps.append(((cells[f'x{i}'][0],), {(p,): (1,) for p in range(d)}))
    steps.append(((cells['T0'][0],), {(p,): (b,) for p in range(d)}))
    e = len(steps) - 1
    hc = [h[G(a, c)], h[G(b, c)]]
    for C, clause in enumerate(cnf, start=1):
        prev = cells[f'T{C-1}'][0]; T = cells[f'T{C}'][0]
        phi = sep(a, b) if C == 1 else sep(G(a, c), G(b, c))
        for t, lit in enumerate(clause):
            var, pos = abs(lit) - 1, lit > 0
            X = cell(f'X{C}.{t}', a); Y = cell(f'Y{C}.{t}', c2)
            W = cell(f'W{C}.{t}', 0); W2 = cell(f'V{C}.{t}', a)
            steps.append(unary(prev, X, phi))
            psi = [c2] * d; psi[1 if pos else 0] = c
            steps.append(unary(cells[f'x{var}'][0], Y, psi))
            fp = [None, None]
            if PLANT == 'output-on-carrier':
                fp[j], fp[o] = X, Y
            else:
                fp[o], fp[j] = X, Y
            steps.append((tuple(fp), f))
            steps.append(unary(Y if PLANT != 'output-on-carrier' else X, W, h))
            steps.append(unary(W, W2, sep(hc[0], hc[1])))
            fp2 = [None, None]; fp2[o] = W2; fp2[j] = T
            steps.append((tuple(fp2), f))
    s0 = [0] * len(cells)
    for name, (idx, init) in cells.items():
        s0[idx] = init
    return cells, tuple(s0), steps, e

def decide_ac(s0, steps, e, obs):
    last = {}
    for i, (fp, _) in enumerate(steps):
        for c in fp:
            last[c] = i
    last[obs] = len(steps)
    frontier = {(s0, s0)}; peak = 1
    for i, st in enumerate(steps):
        if i == e:
            nxt = {(apply(st, x), y) for x, y in frontier}
        else:
            nxt = set(frontier) | {(apply(st, x), apply(st, y)) for x, y in frontier}
        dead = [c for c, l in last.items() if l == i]
        if dead:
            def kill(s):
                s = list(s)
                for c in dead:
                    s[c] = 0
                return tuple(s)
            nxt = {(kill(x), kill(y)) for x, y in nxt}
        frontier = nxt; peak = max(peak, len(frontier))
    return any(x[obs] != y[obs] for x, y in frontier), peak

def sat(cnf, n):
    return any(all(any((asg[abs(l) - 1] == 1) == (l > 0) for l in cl) for cl in cnf)
               for asg in itertools.product((0, 1), repeat=n))

def rand_map(rng, d):
    r = rng.random()
    pts = [(p, q) for p in range(d) for q in range(d)]
    if r < 0.5:
        return {x: (rng.randrange(d), rng.randrange(d)) for x in pts}
    # near-XOR coordinates: often need a non-identity h
    g0 = rand_xor(rng, d); g1 = rand_xor(rng, d)
    for _ in range(rng.choice((1, 2))):
        k = rng.choice(pts); g0[k] = rng.randrange(d)
        k = rng.choice(pts); g1[k] = rng.randrange(d)
    return {x: (g0[x], g1[x]) for x in pts}

def r2():
    rng = random.Random(113002)
    bad = 0; tally = {True: 0, False: 0}; widest = 0; maps = {3: 0, 4: 0}; hnontriv = 0
    while sum(maps.values()) < 160:
        d = 3 if maps[3] < 100 else 4
        f = rand_map(rng, d)
        hc = hard_coord(f, d)
        if hc is None:
            continue
        maps[d] += 1
        if hc[2][4] != list(range(d)):
            hnontriv += 1
        for _ in range(3):
            n = rng.choice((2, 3)); m = rng.choice((2, 3))
            cnf = [[rng.choice((1, -1)) * rng.randrange(1, n + 1) for _ in range(rng.choice((1, 2)))]
                   for _ in range(m)]
            cells, s0, steps, e = build(f, d, cnf, n)
            ac, size = decide_ac(s0, steps, e, cells[f'T{m}'][0])
            widest = max(widest, size)
            s = sat(cnf, n); tally[s] += 1
            if ac != s:
                bad += 1
    return bad, tally, widest, maps, hnontriv

def main(which=('R0', 'R1', 'R2', 'R3')):
    res = {}
    if 'R0' in which or 'R3' in which:
        bad, tally = r0_r3()
        bad = {k: v for k, v in bad.items() if k in which}
        print("coordinates by class:", {f"d={k[0]} {k[1]}": v for k, v in sorted(tally.items())})
        print("mismatches (R0: one-hot affine != unary or XOR form; R3: conditional passing != not XOR form,"
              " plus the d=2 affine check):", bad)
        res.update(bad)
    if 'R1' in which:
        bad, tally, dmax, nx = r1()
        print(f"R1 span vs brute force, d=3: instances (no, yes) {tally}, XOR-form coordinates drawn {nx}, "
              f"max degree {dmax}, mismatches {bad}")
        res['R1'] = bad
        if PLANT is None and min(tally) == 0:
            print("R1 sampler blind"); return 2, res
    if 'R2' in which:
        bad, tally, widest, maps, hn = r2()
        print(f"R2 gadget: hard maps {maps} (non-identity h needed for {hn}); CNFs (sat {tally[True]}, unsat "
              f"{tally[False]}); largest pair frontier {widest}; AC != SAT on {bad}")
        res['R2'] = bad
        if PLANT is None and min(tally.values()) == 0:
            print("R2 sampler blind"); return 2, res
    return (1 if any(res.values()) else 0), res

if __name__ == '__main__':
    if '--self-test' in sys.argv:
        ok = True
        for plant, claim in (('onehot-p-only', 'R0'), ('h-id', 'R3'), ('no-skip', 'R1'), ('no-h', 'R2'), ('output-on-carrier', 'R2')):
            PLANT = plant
            _, res = main((claim,))
            print(f"plant {plant}: {claim} mismatches {res[claim]} (must be > 0)")
            ok &= res[claim] > 0
        PLANT = None
        rc0, _ = main()
        sys.exit(0 if ok and rc0 == 0 else 1)
    sys.exit(main()[0])
