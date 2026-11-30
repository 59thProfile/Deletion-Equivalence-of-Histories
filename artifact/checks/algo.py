# Independent brute-force checks of: the one-swap lemma + bubble lift + cylinder regression (Thm main),
# the AND-witness reduction, the 3-cell Boolean token chain, and the budgeted (MIS) reduction.
# Own code; nothing imported from the spike directories.  Usage: python3 -I algo.py <seed> <what>
import itertools, random, sys

# ---------------------------------------------------------------- model
def apply(step, s):
    S, f = step
    loc = tuple(s[c] for c in S)
    out = f[loc]
    s = list(s)
    for c, v in zip(S, out): s[c] = v
    return tuple(s)

def run(H, keep, steps, s0):
    s = s0
    for l in H:
        if l in keep: s = apply(steps[l], s)
    return s

def equiv_brute(H1, H2, steps, s0, budget=None):
    labels = sorted(H1)
    n = len(labels)
    sizes = range(n + 1) if budget is None else range(min(budget, n) + 1)
    for r in sizes:                       # r = number of deleted labels
        for D in itertools.combinations(labels, r):
            K = set(labels) - set(D)
            if run(H1, K, steps, s0) != run(H2, K, steps, s0): return False
    return True

# ---------------------------------------------------------------- regression
def local_cyls(k, d, maxw):
    out = []
    for r in range(maxw + 1):
        for T in itertools.combinations(range(k), r):
            for vals in itertools.product(range(d), repeat=r):
                out.append(tuple(zip(T, vals)))
    return out

class Regressor:
    def __init__(self, d, skip=True):
        self.d = d; self.skip = skip; self.cache = {}; self.escapes = 0
    def covers(self, step, Lpos, alpha):
        S, f = step
        key = (id(f), len(S), Lpos, alpha, self.skip)
        if key in self.cache: return self.cache[key]
        k = len(S); d = self.d
        pts = list(itertools.product(range(d), repeat=k))
        if self.skip:
            Q = {x for x in pts if all(x[p] == a for p, a in zip(Lpos, alpha)) or all(f[x][p] == a for p, a in zip(Lpos, alpha))}
            w = len(Lpos)
        else:   # planted defect: apply branch only
            Q = {x for x in pts if all(f[x][p] == a for p, a in zip(Lpos, alpha))}
            w = k
        pis = [pi for pi in local_cyls(k, d, w) if all(z in Q for z in pts if all(z[i] == v for i, v in pi))]
        covered = {z for pi in pis for z in pts if all(z[i] == v for i, v in pi)}
        esc = covered != Q
        self.cache[key] = (pis, esc)
        return pis, esc
    def regress(self, term, step):
        S, f = step
        pos = {c: i for i, c in enumerate(S)}
        L = [(pos[c], v) for c, v in term if c in pos]
        if not L and self.skip: return {term}
        R = tuple((c, v) for c, v in term if c not in pos)
        Lpos = tuple(p for p, _ in L); alpha = tuple(v for _, v in L)
        pis, esc = self.covers(step, Lpos, alpha)
        if esc: self.escapes += 1
        return {tuple(sorted(R + tuple((S[i], v) for i, v in pi))) for pi in pis}
    def reach(self, s0, u, steps, terms):
        P = set(terms)
        for l in reversed(u):
            P = set().union(*[self.regress(t, steps[l]) for t in P]) if P else set()
        return any(all(s0[c] == v for c, v in t) for t in P)

def bad_terms(y, z, steps, d, N):
    cells = sorted(set(steps[y][0]) | set(steps[z][0]))
    if not set(steps[y][0]) & set(steps[z][0]): return []
    out = []
    for vals in itertools.product(range(d), repeat=len(cells)):
        s = [0] * N
        for c, v in zip(cells, vals): s[c] = v
        s = tuple(s)
        if apply(steps[z], apply(steps[y], s)) != apply(steps[y], apply(steps[z], s)):
            out.append(tuple(zip(cells, vals)))
    return out

def bubble(H1, H2, steps, s0, d, N, reg):
    H1 = list(H1); H2 = list(H2); queries = 0
    if sorted(H1) != sorted(H2): return False, 0
    while H1:
        y = H2[-1]; i = H1.index(y)
        while i < len(H1) - 1:
            b = H1[i + 1]; queries += 1
            if reg.reach(s0, H1[:i], steps, bad_terms(y, b, steps, d, N)): return False, queries
            H1[i], H1[i + 1] = H1[i + 1], H1[i]; i += 1
        H1.pop(); H2.pop()
    return True, queries

# ---------------------------------------------------------------- random programs
def rand_map(k, d, rng, coordpool=None):
    pts = list(itertools.product(range(d), repeat=k))
    if coordpool is None:
        return {x: tuple(rng.randrange(d) for _ in range(k)) for x in pts}
    gs = [rng.choice(coordpool[a]) for a in range(k)]
    return {x: tuple(gs[a][x] for a in range(k)) for x in pts}

def W_ok(f, k, d):
    pts = list(itertools.product(range(d), repeat=k))
    for r in range(1, k):
        for A in itertools.combinations(range(k), r):
            for al in itertools.product(range(d), repeat=r):
                Q = {x for x in pts if all(x[a] == v for a, v in zip(A, al)) or all(f[x][a] == v for a, v in zip(A, al))}
                for x in Q:
                    ok = False
                    for rr in range(r + 1):
                        for T in itertools.combinations(range(k), rr):
                            if all(z in Q for z in pts if all(z[i] == x[i] for i in T)): ok = True; break
                        if ok: break
                    if not ok: return False
    return True

def coord_pool(k, d):
    pts = list(itertools.product(range(d), repeat=k))
    def c1_le1(Q):
        for x in Q:
            if all(z in Q for z in pts): continue
            if not any(all(z in Q for z in pts if z[i] == x[i]) for i in range(k)): return False
        return True
    pool = {}
    for a in range(k):
        L = []
        for vals in itertools.product(range(d), repeat=len(pts)):
            g = dict(zip(pts, vals))
            if all(c1_le1({x for x in pts if x[a] == v or g[x] == v}) for v in range(d)): L.append(g)
        pool[a] = L
    return pool

def main_check(seed, cls, count, plant=False):
    rng = random.Random(seed)
    agree = wrong = esc_inst = equivs = 0
    pool = None
    if cls == 'd3k2': d, kmax = 3, 2; pool = coord_pool(2, 3)
    elif cls in ('b3', 'b3any'): d, kmax = 2, 3
    else: d, kmax = 2, 2
    for _ in range(count):
        N = rng.randint(3, 5); n = rng.randint(3, 9)
        steps = {}
        for l in range(n):
            k = rng.randint(1, kmax)
            S = tuple(rng.sample(range(N), k))
            if cls == 'b3any' and k == 3:
                f = rand_map(3, 2, rng)
            elif cls == 'b3' and k == 3:
                while True:
                    f = rand_map(3, 2, rng)
                    if W_ok(f, 3, 2): break
            elif cls == 'd3k2' and k == 2:
                f = rand_map(2, 3, rng, pool)
            else:
                f = rand_map(k, d, rng)
            steps[l] = (S, f)
        s0 = tuple(rng.randrange(d) for _ in range(N))
        H1 = list(range(n)); rng.shuffle(H1)
        mode = rng.random()
        if mode < 0.5:
            H2 = H1[:]; i = rng.randrange(n - 1); H2[i], H2[i + 1] = H2[i + 1], H2[i]
        else:
            H2 = H1[:]; rng.shuffle(H2)
        reg = Regressor(d, skip=not plant)
        alg, q = bubble(H1, H2, steps, s0, d, N, reg)
        br = equiv_brute(H1, H2, steps, s0)
        equivs += br
        if alg == br: agree += 1
        else: wrong += 1
        if reg.escapes: esc_inst += 1
    return dict(cls=cls, plant=plant, instances=count, agree=agree, wrong=wrong, equivalent=equivs, escape_instances=esc_inst)

# ---------------------------------------------------------------- reductions
UNSAT_BIAS = False
def rand_cnf(rng, nv, m):
    if UNSAT_BIAS:
        return [[(rng.randrange(nv), rng.random() < 0.5) for _ in range(1 if rng.random() < 0.8 else 2)] for _ in range(m)]
    return [[(rng.randrange(nv), rng.random() < 0.5) for _ in range(rng.randint(1, 2))] for _ in range(m)]

def sat(cnf, nv):
    return any(all(any(a[i] == pos for i, pos in cl) for cl in cnf) for a in itertools.product([False, True], repeat=nv))

def find_and_witness(f, a, d, k):
    for x in itertools.product(range(d), repeat=k):
        v = f[x][a]
        if x[a] == v: continue
        for p, q in itertools.combinations(range(k), 2):
            for pp in range(d):
                for qq in range(d):
                    if pp == x[p] or qq == x[q]: continue
                    ys = []
                    for sp, sq in [(1, 0), (0, 1), (1, 1)]:
                        y = list(x)
                        if sp: y[p] = pp
                        if sq: y[q] = qq
                        ys.append(tuple(y))
                    if all(f[y][a] != v and y[a] != v for y in ys): return x, p, q, pp, qq, v
    return None

def cset(d, src_val, dst_val):
    # 2-cell conditional set on (src, dst): if src == src_val then dst := dst_val
    return {(s, t): (s, dst_val if s == src_val else t) for s in range(d) for t in range(d)}

def set1(d, val):
    return {(s,): (val,) for s in range(d)}

def andwit_instance(f, k, d, a, cnf, nv, plant=False):
    x, p, q, pp, qq, v = find_and_witness(f, a, d, k)
    cells = 0; s0 = []
    def new(val):
        nonlocal cells; s0.append(val); cells += 1; return cells - 1
    V = [new(0) for _ in range(nv)]      # Boolean-valued variable cells inside domain d (0/1)
    copies = []
    for kk in range(len(cnf)):
        S = []
        for j in range(k):
            init = x[j]
            if j == p and not plant: init = pp
            if j == q: init = qq
            S.append(new(init))
        copies.append(S)
    w = new(0)
    steps = {}; H = []
    def add(st):
        l = len(steps); steps[l] = st; H.append(l)
    for i in range(nv): add(((V[i],), set1(d, 1)))
    for kk, cl in enumerate(cnf):
        for (i, pos) in cl:
            add(((V[i], copies[kk][p]), cset(d, 1 if pos else 0, x[p])))
    for kk in range(len(cnf)):
        if kk == 0: add(((copies[0][q],), set1(d, x[q])))
        else: add(((copies[kk - 1][a], copies[kk][q]), cset(d, v, x[q])))
        add((tuple(copies[kk]), f))
    Y = len(steps); add(((copies[-1][a], w), cset(d, v, 1)))
    Z = len(steps); add(((w,), set1(d, 0)))
    H2 = H[:-2] + [Z, Y]
    return H, H2, steps, tuple(s0)

def check_andwit(seed, fname, count, plant=False):
    rng = random.Random(seed)
    if fname == 'and3':      # a := b AND c on (a,b,c), Boolean
        d, k = 2, 3; f = {x: (x[1] & x[2], x[1], x[2]) for x in itertools.product(range(2), repeat=3)}
    elif fname == 'gate3':   # domain 3: c := 2 if (t=1 and c=1) else 0, on (t, c)
        d, k = 3, 2; f = {(t, c): (t, 2 if (t == 1 and c == 1) else 0) for t in range(3) for c in range(3)}
    elif fname == 'add3':    # a := a + b mod 3 on (a, b)
        d, k = 3, 2; f = {(a_, b): ((a_ + b) % 3, b) for a_ in range(3) for b in range(3)}
    a = 0 if fname != 'gate3' else 1
    ok = wrong = sats = 0; uns = 0
    for _ in range(count):
        nv = rng.randint(1, 2) if UNSAT_BIAS else rng.randint(2, 3); m = rng.randint(2, 4) if UNSAT_BIAS else rng.randint(1, 3)
        cnf = rand_cnf(rng, nv, m)
        H1, H2, steps, s0 = andwit_instance(f, k, d, a, cnf, nv, plant)
        if len(H1) > 16: continue
        s = sat(cnf, nv); sats += s; uns += (not s)
        e = equiv_brute(H1, H2, steps, s0)
        if e == (not s): ok += 1
        else: wrong += 1
    return dict(f=fname, plant=plant, correct=ok, wrong=wrong, sat=sats, unsat=uns)

def check_red3(seed, count, plant=False):
    # t0:=1; V_i: v_i:=1; L: c_k := c_k OR lit; A_k: t_k := t_{k-1} AND c_k; Y: w := w OR t_m; Z: w := 0
    rng = random.Random(seed); ok = wrong = 0; uns = 0
    for _ in range(count):
        nv = rng.randint(1, 2) if UNSAT_BIAS else rng.randint(2, 3); m = rng.randint(2, 4) if UNSAT_BIAS else rng.randint(1, 3); cnf = rand_cnf(rng, nv, m)
        V = list(range(nv)); C = list(range(nv, nv + m)); T = list(range(nv + m, nv + 2 * m + 1)); w = nv + 2 * m + 1
        N = w + 1; s0 = tuple([0] * N); steps = {}; H = []
        def add(st):
            l = len(steps); steps[l] = st; H.append(l)
        add(((T[0],), {(0,): (1,), (1,): (1,)}))
        for i in V: add(((i,), {(0,): (1,), (1,): (1,)}))
        for kk, cl in enumerate(cnf):
            for (i, pos) in cl:
                add(((V[i], C[kk]), {(vv, c): (vv, c | (vv if pos else 1 - vv)) for vv in range(2) for c in range(2)}))
        for kk in range(m):
            if plant: g = {(t, c, o): (t, c, c) for t in range(2) for c in range(2) for o in range(2)}
            else: g = {(t, c, o): (t, c, t & c) for t in range(2) for c in range(2) for o in range(2)}
            add(((T[kk], C[kk], T[kk + 1]), g))
        add(((T[m], w), {(t, ww): (t, ww | t) for t in range(2) for ww in range(2)}))
        add(((w,), {(0,): (0,), (1,): (0,)}))
        H2 = H[:-2] + [H[-1], H[-2]]
        if len(H) > 17: continue
        s = sat(cnf, nv); uns += (not s)
        e = equiv_brute(H, H2, steps, s0)
        if e == (not s): ok += 1
        else: wrong += 1
    return dict(red='3-cell Boolean', plant=plant, correct=ok, wrong=wrong, unsat=uns)

def mis_exists(colours, edges):
    for pick in itertools.product(*colours):
        if all(not (u in pick and v in pick) for u, v in edges): return True
    return False

def check_mis(seed, count, plant=False):
    rng = random.Random(seed); ok = wrong = yes = 0
    for _ in range(count):
        k = rng.randint(2, 3); per = 2
        colours = [list(range(i * per, (i + 1) * per)) for i in range(k)]
        nvx = k * per
        alle = [(u, v) for u in range(nvx) for v in range(u + 1, nvx) if u // per != v // per]
        edges = [e for e in alle if rng.random() < 0.55]
        X = list(range(nvx)); col = list(range(nvx, nvx + k)); E = list(range(nvx + k, nvx + k + len(edges)))
        t = nvx + k + len(edges); w = t + 1; N = w + 1
        s0 = [0] * N
        for c in X: s0[c] = 1
        s0[t] = 1; s0 = tuple(s0)
        steps = {}; H = []
        def add(st):
            l = len(steps); steps[l] = st; H.append(l)
        B2 = list(itertools.product(range(2), repeat=2))
        for vx in X: add(((vx,), {(0,): (0,), (1,): (0,)}))
        for i in range(k):
            for vx in colours[i]: add(((col[i], vx), {(c, xx): (c | xx, xx) for c, xx in B2}))
        for j, (u, v) in enumerate(edges):
            add(((E[j], u), {(e, xx): (e | (1 - xx), xx) for e, xx in B2}))
            add(((E[j], v), {(e, xx): (e | (1 - xx), xx) for e, xx in B2}))
        copies = 1 if plant else k + 1
        for cell in col + E:
            for _ in range(copies): add(((t, cell), {(tt, c): (tt & c, c) for tt, c in B2}))
        add(((t, w), {(tt, ww): (tt, ww | tt) for tt, ww in B2}))
        add(((w,), {(0,): (0,), (1,): (0,)}))
        H2 = H[:-2] + [H[-1], H[-2]]
        exp = not mis_exists(colours, edges); yes += (not exp)
        e = equiv_brute(H, H2, steps, s0, budget=k)
        if e == exp: ok += 1
        else: wrong += 1
    return dict(red='MIS budget', plant=plant, correct=ok, wrong=wrong, mis_yes=yes)

if __name__ == '__main__':
    seed = int(sys.argv[1]); what = sys.argv[2]
    if len(sys.argv) > 4 and sys.argv[4] == 'unsat': UNSAT_BIAS = True
    if what == 'nonw':
        print(main_check(seed, 'b3any', int(sys.argv[3])), flush=True)
    if what == 'main':
        for cls in ['b2', 'd3k2', 'b3']:
            print(main_check(seed, cls, int(sys.argv[3])), flush=True)
            print(main_check(seed + 100, cls, int(sys.argv[3]) // 2, plant=True), flush=True)
    elif what == 'andwit':
        for fn in ['and3', 'gate3', 'add3']:
            print(check_andwit(seed, fn, int(sys.argv[3])), flush=True)
            print(check_andwit(seed, fn, int(sys.argv[3]), plant=True), flush=True)
    elif what == 'red3':
        print(check_red3(seed, int(sys.argv[3]))); print(check_red3(seed, int(sys.argv[3]), plant=True))
    elif what == 'mis':
        print(check_mis(seed, int(sys.argv[3]))); print(check_mis(seed, int(sys.argv[3]), plant=True))
