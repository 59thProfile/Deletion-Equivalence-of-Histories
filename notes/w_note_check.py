"""Checks for W-NOTE.md (criterion W, the closure theorem, Lemma K, the relative closure theorem).

Every finite claim of the note that a small computer search can test is tested here, exhaustively where the note says
exhaustive. Scope: tested-not-proven (it catches mistakes in the note and its proofs on small instances; it proves
nothing for large N).

  python3 -I w_note_check.py              # exit 0 all claims hold, 1 a claim fails
  python3 -I w_note_check.py --self-test  # each plant must turn exactly its own claim red; exit 0 if so

Claims (numbering follows W-NOTE.md section 6):
  K1  every map {0,1}^2 -> {0,1}^2 satisfies W (all 256), and the proof's case split gives a valid cylinder each time
  K2  over a 3-valued domain some two-cell map fails W (Lemma K needs the Boolean pin)
  C1  closure (a): for Boolean k=2 maps on N=3 cells, psi maps every D_1 predicate into D_1 (all 256 maps, every
      footprint, every predicate of D_1)
  C2  closure (a) and (b) for Boolean k=3 maps on N=4, w=2: W(f) iff psi(D_2) is in D_2, on a random sample of maps
      and predicates, and the paper's witness predicate refutes closure whenever W fails
  B   Proposition B counts: min certificate width of B(y,z) over all 65,536 pairs is 0,1,2,3 for
      11,616 / 29,216 / 21,632 / 3,072 pairs
  R1  relative closure: on random reachable sets Sigma with U = projections of Sigma, cylinder regression computed
      relative to U is exact on Sigma for every map, W or not
  R2  relative width bound: if every step is W relative to U, no regressed cylinder is wider than the target's widest
  R3  the bound is not vacuous: some instance with a step that is not relatively W exceeds it
"""
import itertools, random, sys

PLANT = None  # set by --self-test

# ---------- predicates on D^N, cylinders, certificate width ----------

def states(N, dom):
    return list(itertools.product(*([range(dom)] * N)))

def cyl_ok(c, x):
    return all(x[i] == v for i, v in c)

def cylinders_of(x, cells, w):
    # every cylinder of width <= w over the given cells that contains x, by increasing width
    for r in range(0, w + 1):
        for sub in itertools.combinations(cells, r):
            yield tuple((i, x[i]) for i in sub)

def cert_width(x, P, universe, cells):
    """smallest width of a cylinder on `cells` containing x whose points in `universe` all lie in P"""
    for c in cylinders_of(x, cells, len(cells)):
        if all((not cyl_ok(c, y)) or (y in P) for y in universe):
            return len(c)
    return 10 ** 9

def in_Dw(P, universe, cells, w):
    return all(cert_width(x, P, universe, cells) <= w for x in P)

# ---------- criterion W on a local map (dict point -> point) relative to a universe U of points ----------

def W_holds(f, k, U, dom_vals):
    cells = list(range(k))
    for r in range(1, k):
        for A in itertools.combinations(cells, r):
            for alpha in itertools.product(*[sorted({x[a] for x in U}) for a in A]):
                Q = {x for x in U if all(x[a] == alpha[j] for j, a in enumerate(A)) or
                     all(f[x][a] == alpha[j] for j, a in enumerate(A))}
                lim = r + (1 if PLANT == 'W-off-by-one' else 0)
                for x in Q:
                    if cert_width(x, Q, U, cells) > lim:
                        return False
    return True

def all_maps(k, dom):
    pts = states(k, dom)
    for outs in itertools.product(pts, repeat=len(pts)):
        yield dict(zip(pts, outs))

# ---------- K1, K2 ----------

def check_K1():
    pts = states(2, 2); n = 0; bad = 0
    for f in all_maps(2, 2):
        n += 1
        if not W_holds(f, 2, pts, 2):
            bad += 1; continue
        # the proof's case split, literally: A = {a}, value v, x in Q
        for a, b in ((0, 1), (1, 0)):
            for v in (0, 1):
                Q = {x for x in pts if x[a] == v or f[x][a] == v}
                for x in Q:
                    g = lambda xb: f[tuple((1 - v) if i == a else xb for i in range(2))][a]
                    if x[a] == v and PLANT != 'K1-drop-first-case':
                        c = ((a, v),)
                    elif all(g(t) == v for t in (0, 1)):
                        c = ((a, 1 - v),)
                    else:
                        c = ((b, x[b]),)
                    if not cyl_ok(c, x) or not all((not cyl_ok(c, y)) or y in Q for y in pts):
                        bad += 1
    return n == 256 and bad == 0, f"K1: {n} maps, {bad} failures"

def check_K2():
    rng = random.Random(7); pts = states(2, 3); fails = 0; example = None
    for _ in range(3000):
        f = {x: (rng.randrange(3), rng.randrange(3)) for x in pts}
        if not W_holds(f, 2, pts, 3):
            fails += 1; example = example or f
    ok = fails > 0
    ex = None if example is None else {''.join(map(str, x)): ''.join(map(str, y)) for x, y in sorted(example.items())}
    return ok, f"K2: {fails} of 3000 random ternary two-cell maps fail W; first: {ex}"

# ---------- steps on N cells, regression psi ----------

def apply(step, s):
    S, f = step
    loc = tuple(s[c] for c in S)
    out = list(s)
    for j, c in enumerate(S):
        out[c] = f[loc][j]
    return tuple(out)

def psi(step, P, universe):
    if PLANT == 'psi-no-skip':
        return {s for s in universe if apply(step, s) in P}
    return {s for s in universe if s in P or apply(step, s) in P}

def check_C1():
    N = 3; univ = states(N, 2); cells = list(range(N))
    lits = [((i, v),) for i in cells for v in (0, 1)]
    preds = set()
    for r in range(len(lits) + 1):
        for combo in itertools.combinations(lits, r):
            preds.add(frozenset(x for x in univ if any(cyl_ok(c, x) for c in combo)))
    preds.add(frozenset(univ))
    bad = 0; tested = 0
    for f in all_maps(2, 2):
        for S in itertools.permutations(cells, 2):
            step = (S, f)
            for P in preds:
                tested += 1
                if not in_Dw(psi(step, P, univ), univ, cells, 1):
                    bad += 1
    return bad == 0, f"C1: {tested} (map, footprint, D_1 predicate) triples, {bad} not closed"

def rand_Dw(rng, univ, cells, w, m):
    cs = []
    for _ in range(m):
        r = rng.randrange(0, w + 1); sub = rng.sample(cells, r)
        cs.append(tuple((i, rng.randrange(2)) for i in sub))
    return frozenset(x for x in univ if any(cyl_ok(c, x) for c in cs))

def check_C2():
    rng = random.Random(11); N = 4; k = 3; w = 2; univ = states(N, 2); cells = list(range(N)); pl = states(k, 2)
    agree = 0; disagree = 0; nW = 0; witness_bad = 0; S = (0, 1, 2)
    for t in range(150):
        if t % 2:   # single-write maps (one cell rewritten, two kept), so both sides of W are well represented
            j = rng.randrange(k); g = {x: rng.randrange(2) for x in pl}
            f = {x: tuple(g[x] if i == j else x[i] for i in range(k)) for x in pl}
        else:
            f = {x: tuple(rng.randrange(2) for _ in range(k)) for x in pl}
        wf = W_holds(f, k, pl, 2); nW += wf
        closed = True
        for _ in range(60):
            P = rand_Dw(rng, univ, cells, w, rng.randrange(1, 5))
            if not in_Dw(psi((S, f), P, univ), univ, cells, w):
                closed = False; break
        if not wf:
            # the paper's witness (proof of (b)/(c)): a failing (A, alpha) gives P = [alpha on A] padded to width w
            found = False
            for r in range(1, k):
                for A in itertools.combinations(range(k), r):
                    for alpha in itertools.product((0, 1), repeat=r):
                        base = [(S[a], alpha[j]) for j, a in enumerate(A)]
                        pad = [] if PLANT == 'C2-no-pad' else [(3, 0)] * (w - r)
                        P = frozenset(x for x in univ if cyl_ok(tuple(base + pad), x))
                        if not in_Dw(psi((S, f), P, univ), univ, cells, w):
                            found = True
            if not found:
                witness_bad += 1
            closed = False if found else closed
        if closed == wf:
            agree += 1
        else:
            disagree += 1
    ok = disagree == 0 and witness_bad == 0 and 0 < nW < 150
    return ok, f"C2: 150 maps ({nW} W), W iff closed on {agree}, mismatches {disagree}, witness failures {witness_bad}"

def check_B():
    univ = states(3, 2); cells = [0, 1, 2]; counts = [0, 0, 0, 0]
    maps = list(all_maps(2, 2))
    for fy in maps:
        for fz in maps:
            y = ((0, 1), fy); z = ((1, 2), fz)
            B = {s for s in univ if apply(z, apply(y, s)) != apply(y, apply(z, s))}
            if PLANT == 'B-drop-point' and B:
                B = set(sorted(B)[1:])
            wmax = max((cert_width(x, B, univ, cells) for x in B), default=0)
            counts[wmax] += 1
    want = [11616, 29216, 21632, 3072]
    return counts == want, f"B: counts {counts}, paper {want}"

# ---------- relative closure on reachable sets ----------

def reachable(steps, s0):
    seen = {s0}; frontier = [s0]
    while frontier:
        s = frontier.pop()
        for st in steps:
            t = apply(st, s)
            if t not in seen:
                seen.add(t); frontier.append(t)
    return seen

def regress_rel(step, cyls, U_S, Sigma_check=None):
    """cylinder regression relative to U_S (points of the footprint), narrowest cover per hit point.
    Returns (cylinders, max width)."""
    S, f = step; out = set(); width = 0
    k = len(S)
    for pi in cyls:
        out.add(pi); width = max(width, len(pi))
        L = [(j, c) for j, c in enumerate(S) if any(c == i for i, _ in pi)]
        if not L:
            continue
        pid = dict(pi); rho = tuple((i, v) for i, v in pi if i not in S)
        Q = {x for x in U_S if all(x[j] == pid[c] for j, c in L) or all(f[x][j] == pid[c] for j, c in L)}
        hit = [x for x in U_S if all(f[x][j] == pid[c] for j, c in L)]
        for x in hit:
            order = list(cylinders_of(x, list(range(k)), k))
            if PLANT == 'R-widest-cover':
                order.reverse()
            for c in order:
                if all((not cyl_ok(c, y)) or y in Q for y in U_S):
                    t = tuple(sorted(rho + tuple((S[j], v) for j, v in c)))
                    out.add(t); width = max(width, len(t)); break
    return out, width

def subseq_reach(steps, s0, target):
    n = len(steps)
    for r in range(n + 1):
        for keep in itertools.combinations(range(n), r):
            s = s0
            for i in keep:
                s = apply(steps[i], s)
            if s in target:
                return True
    return False

def check_R(rng_seed=5, trials=600):
    rng = random.Random(rng_seed)
    exact_bad = 0; width_bad = 0; nonW_exceed = 0; allW = 0; tested = 0
    for _ in range(trials):
        N = rng.choice([3, 4]); dom = rng.choice([2, 3]); k = 2; nsteps = rng.randrange(3, 6)
        steps = []
        for _ in range(nsteps):
            S = tuple(rng.sample(range(N), k))
            pts = states(k, dom)
            # sparse maps keep Sigma small, so the relative notions differ from the product ones
            f = {x: (x if rng.random() < 0.4 else tuple(rng.randrange(dom) for _ in range(k))) for x in pts}
            steps.append((S, f))
        s0 = tuple(rng.randrange(dom) for _ in range(N))
        Sigma = reachable(steps, s0)
        proj = lambda S: {tuple(s[c] for c in S) for s in Sigma}
        relW = [W_holds(f, k, proj(S), dom) for S, f in steps]
        # one swap: y, z = last two steps, prefix u = the rest; target B(y,z) on S_y | S_z as full assignments
        y, z = steps[-2], steps[-1]; u = steps[:-2]
        T = sorted(set(y[0]) | set(z[0]))
        B = {s for s in Sigma if apply(z, apply(y, s)) != apply(y, apply(z, s))}
        target = {tuple((c, s[c]) for c in T) for s in B}
        w0 = max((len(t) for t in target), default=0)
        R = set(target); wmax = w0
        for st in reversed(u):
            U_S = proj(st[0])
            if PLANT == 'R-universe-short' and len(U_S) > 1:
                U_S = set(sorted(U_S)[:-1])
            R, wd = regress_rel(st, R, U_S)
            wmax = max(wmax, wd)
        model = any(all(s0[i] == v for i, v in c) for c in R)
        truth = subseq_reach(u, s0, B)
        tested += 1
        if model != truth:
            exact_bad += 1
        if all(relW[:-2]):
            allW += 1
            if wmax > w0:
                width_bad += 1
        elif wmax > w0:
            nonW_exceed += 1
    return exact_bad, width_bad, nonW_exceed, allW, tested

def check_R1():
    e, _, _, _, t = check_R()
    return e == 0, f"R1: {t} random instances, {e} where relative regression disagrees with brute force"

def check_R2():
    _, wb, _, aw, t = check_R()
    return wb == 0 and aw > 0, f"R2: {aw} all-relative-W prefixes, {wb} exceed the target width"

def check_R3():
    _, _, ne, _, t = check_R(rng_seed=9, trials=1500)
    return ne > 0, f"R3: {ne} instances with a non-W step exceed the target width"

CHECKS = [('K1', check_K1), ('K2', check_K2), ('C1', check_C1), ('C2', check_C2), ('B', check_B),
          ('R1', check_R1), ('R2', check_R2), ('R3', check_R3)]

def run_all(only=None):
    res = {}
    for name, fn in CHECKS:
        if only and name not in only:
            continue
        ok, msg = fn(); res[name] = ok
        print(("PASS " if ok else "FAIL ") + msg)
    return res

PLANTS = {  # plant -> the claims it must turn red
    'K1-drop-first-case': {'K1'},
    'W-off-by-one': {'K2'},
    'psi-no-skip': {'C1'},
    'B-drop-point': {'B'},
    'R-universe-short': {'R1'},
    'R-widest-cover': {'R2'},
    'C2-no-pad': {'C2'},
}

if __name__ == '__main__':
    if '--self-test' in sys.argv:
        good = True
        for p, expect in PLANTS.items():
            PLANT = p
            res = run_all(only=expect)
            red = {k for k, v in res.items() if not v}
            print(f"plant {p}: red {sorted(red)}, expected {sorted(expect)}")
            good &= red == expect
        PLANT = None
        sys.exit(0 if good else 1)
    res = run_all()
    sys.exit(0 if all(res.values()) else 1)
