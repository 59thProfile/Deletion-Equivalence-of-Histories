"""S4: blame. See PREREG.md (committed 75feb6e before this file existed; addendum 1 in 2c1de98).

  python3 -I s4-blame/run.py              the preregistered run, writes results/s4.json
  python3 -I s4-blame/run.py --self-test  the plants, 60 logs per class
Exit 0 pass, 1 a finding (FAIL verdict or a plant that stayed green), 2 could not measure.

The cylinder (CYL) and span (SPAN) algorithms are copied from ac_tractable_check.py in the D+T repository (research
lane, 889cc8df86), with one change that does not alter the result: the local preimage cover is memoized per step.
"""
import itertools, os, random, statistics, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'common'))
import guard

PLANT = None

class Capped(Exception):
    pass

# ---------------- steps: (fp, f) with f a dict local-tuple -> local-tuple ----------------

def apply(step, s):
    fp, f = step
    out = list(s)
    for c, v in zip(fp, f[tuple(s[c] for c in fp)]):
        out[c] = v
    return tuple(out)

def run(steps, order, s0):
    s = s0
    for lab in order:
        s = apply(steps[lab], s)
    return s

# ---------------- BF: brute force over contingencies ----------------

def bf(steps, order, e, s0, o):
    others = [l for l in order if l != e]
    if PLANT == 'BF-prefix-only':
        others = order[:order.index(e)]
    elif PLANT == 'BF-with-e':
        others = list(order)
    for r in range(len(others) + 1):
        for G in itertools.combinations(others, r):
            Gs = set(G)
            a = run(steps, [l for l in order if l not in Gs], s0)
            b = run(steps, [l for l in order if l not in Gs and l != e], s0)
            if a[o] != b[o]:
                return True
    return False

# ---------------- PF: pair frontier ----------------

def pf(steps, order, e, s0, o, cap=None, deadline=None):
    fr = {(s0, s0)}; peak = 1
    for lab in order:
        st = steps[lab]
        if lab == e:
            fr = {(apply(st, a), b) for a, b in fr}
        else:
            nxt = {(apply(st, a), apply(st, b)) for a, b in fr}
            fr = nxt if PLANT == 'PF-noskip' else (fr | nxt)
        peak = max(peak, len(fr))
        if cap and len(fr) > cap:
            raise Capped(f'frontier {len(fr)}')
        if deadline and time.time() > deadline:
            raise Capped('time')
    return any(a[o] != b[o] for a, b in fr), peak

# ---------------- CYL: cylinder regression (unary) ----------------

def local_cover(fp, f, inside_items, d):
    """narrowest local covers of { y : f(y)[j] = v for (j, v) in inside_items }, as tuples of (j, value)"""
    inside = dict(inside_items)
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
    return covers

def regress(R, fp, f, d, memo, skip=True, deadline=None):
    out = set(R) if (skip and PLANT != 'CYL-noskip') else set()
    pos = {c: j for j, c in enumerate(fp)}
    for cyl in R:
        if deadline and time.time() > deadline:
            raise Capped('time')
        pi = dict(cyl)
        key = tuple(sorted((pos[c], v) for c, v in pi.items() if c in pos))
        covs = memo.get(key)
        if covs is None:
            covs = memo[key] = local_cover(fp, f, key, d)
        outside = {c: v for c, v in pi.items() if c not in pos}
        for cov in covs:
            new = dict(outside); ok = True
            for j, v in cov:
                c = fp[j]
                if c in new and new[c] != v:
                    ok = False; break
                new[c] = v
            if ok:
                out.add(tuple(sorted(new.items())))
    return out

def cyl(steps, order, e, s0, o, N, d, deadline=None):
    R = {tuple(sorted({o: a, N + o: b}.items())) for a in range(d) for b in range(d) if a != b}
    ie = order.index(e); u, v = order[:ie], order[ie + 1:]
    widest = 2; peak = len(R)
    for lab in reversed(v):
        fp, f = steps[lab]
        fp2 = tuple(fp) + tuple(c + N for c in fp)
        k = len(fp)
        f2 = {y: f[y[:k]] + f[y[k:]] for y in itertools.product(range(d), repeat=len(fp2))}
        R = regress(R, fp2, f2, d, {}, deadline=deadline)
        widest = max([widest] + [len(c) for c in R]); peak = max(peak, len(R))
    fp, f = steps[e]
    R = regress(R, tuple(fp), f, d, {}, skip=False, deadline=deadline)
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
        R = regress(R, tuple(fp), f, d, {}, deadline=deadline)
        widest = max([widest] + [len(c) for c in R]); peak = max(peak, len(R))
    return any(all(s0[c] == val for c, val in cy) for cy in R), widest, peak

# ---------------- SPAN: affine over GF(2) ----------------

def pmul(p, q):
    out = set()
    for a in p:
        for b in q:
            out ^= {a | b}
    return frozenset(out)

def compose(poly, sub):
    out = frozenset()
    for mono in poly:
        term = frozenset([frozenset()])
        for c in mono:
            term = pmul(term, sub.get(c, frozenset([frozenset([c])])))
        out = frozenset(set(out) ^ set(term))
    return out

def affine_sub(fp, A, b, offset=0):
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

def span(asteps, order, e, s0, o, N):
    U = basis([frozenset([frozenset([o]), frozenset([N + o])])])
    ie = order.index(e); u, v = order[:ie], order[ie + 1:]
    for lab in reversed(v):
        fp, A, b = asteps[lab]
        sub = affine_sub(fp, A, b); sub.update(affine_sub(fp, A, b, N))
        U = basis(U + [compose(p, sub) for p in U])
    fp, A, b = asteps[e]
    U = basis([compose(p, affine_sub(fp, A, b)) for p in U])
    U = basis([compose(p, {c + N: frozenset([frozenset([c])]) for c in range(N)}) for p in U])
    for lab in reversed(u):
        fp, A, b = asteps[lab]
        U = basis(U + [compose(p, affine_sub(fp, A, b)) for p in U])
    ev = lambda p: sum(all(s0[c] for c in m) for m in p) % 2
    return any(ev(p) for p in U)

# ---------------- log generators ----------------

def rand_unary(rng, N, d):
    k = rng.choice((1, 2)); fp = tuple(rng.sample(range(N), k))
    src = [rng.randrange(k) for _ in range(k)]
    h = [[rng.randrange(d) for _ in range(d)] for _ in range(k)]
    return fp, {y: tuple(h[j][y[src[j]]] for j in range(k)) for y in itertools.product(range(d), repeat=k)}

def rand_affine(rng, N):
    k = rng.choice((1, 2)); fp = tuple(rng.sample(range(N), k))
    A = [[rng.randrange(2) for _ in range(k)] for _ in range(k)]
    b = [rng.randrange(2) for _ in range(k)]
    f = {y: tuple((sum(A[j][i] * y[i] for i in range(k)) + b[j]) % 2 for j in range(k))
         for y in itertools.product((0, 1), repeat=k)}
    return (fp, A, b), (fp, f)

def rand_andgate(rng, N):
    if rng.random() < 0.5:
        kind = rng.choice(('const', 'copy', 'neg'))
        if kind == 'const':
            c = rng.randrange(N); v = rng.randrange(2); return (c,), {(x,): (v,) for x in (0, 1)}
        a, b = rng.sample(range(N), 2)
        return (a, b), {(x, y): (x, x if kind == 'copy' else 1 - x) for x in (0, 1) for y in (0, 1)}
    a, b, c = rng.sample(range(N), 3); op = rng.choice(('and', 'or'))
    return (a, b, c), {(x, y, z): (x, y, (x & y) if op == 'and' else (x | y)) for x in (0, 1) for y in (0, 1) for z in (0, 1)}

def make_log(rng, cls, N, n):
    if cls == 'unary':
        return {i: rand_unary(rng, N, 3) for i in range(n)}, None, 3
    if cls == 'affine':
        a = {}; s = {}
        for i in range(n):
            a[i], s[i] = rand_affine(rng, N)
        return s, a, 2
    return {i: rand_andgate(rng, N) for i in range(n)}, None, 2

# ---------------- part A ----------------

def part_a(cls, logs):
    rng = random.Random('s4:' + cls)
    N, n = 6, 12; s0 = (0,) * N; o = 0
    q = yes = 0; dis_pf = dis_alg = 0; but_miss = 0; but_bad = 0
    for _ in range(logs):
        steps, asteps, d = make_log(rng, cls, N, n)
        order = list(range(n))
        base = run(steps, order, s0)[o]
        for e in order:
            q += 1
            t = bf(steps, order, e, s0, o)
            p, _ = pf(steps, order, e, s0, o)
            dis_pf += (p != t)
            if cls == 'unary':
                dis_alg += (cyl(steps, order, e, s0, o, N, d)[0] != t)
            elif cls == 'affine':
                dis_alg += (span(asteps, order, e, s0, o, N) != t)
            but = run(steps, [l for l in order if l != e], s0)[o] != base
            yes += t; but_miss += (t and not but); but_bad += (but and not t)
    return {'questions': q, 'causes': yes, 'PF_ne_BF': dis_pf, 'ALG_ne_BF': dis_alg, 'butfor_yes_bf_no': but_bad,
            'butfor_misses': but_miss, 'pct_causes_butfor_misses': round(100 * but_miss / max(1, yes), 2),
            'blind_ok': 10 <= 100 * yes / q <= 90}

# ---------------- part B ----------------

def part_b():
    out = {}
    for cls in ('unary', 'andgate'):
        rng = random.Random('s4:B:' + cls)
        for N in (6, 9, 12):
            for n in (20, 40, 80):
                s0 = (0,) * N; tpf = []; tcyl = []; capped_pf = capped_cyl = 0; peaks = []; cyl_peaks = []; agree = 0; both = 0
                for _ in range(30):
                    steps, _, d = make_log(rng, cls, N, n); order = list(range(n)); e = n // 4
                    t = time.time()
                    try:
                        p, pk = pf(steps, order, e, s0, 0, cap=2_000_000, deadline=t + 10)
                        tpf.append(time.time() - t); peaks.append(pk)
                    except Capped:
                        capped_pf += 1; p = None
                    if cls == 'unary':
                        t = time.time()
                        try:
                            c, _, cpk = cyl(steps, order, e, s0, 0, N, d, deadline=t + 10)
                            tcyl.append(time.time() - t); cyl_peaks.append(cpk)
                        except Capped:
                            capped_cyl += 1; c = None
                        if p is not None and c is not None:
                            both += 1; agree += (p == c)
                med = lambda xs: round(statistics.median(xs), 5) if xs else None
                out[f'{cls} N={N} n={n}'] = {'pf_median_s': med(tpf), 'pf_capped': capped_pf, 'pf_peak_median': med(peaks),
                                             'pf_peak_max': max(peaks) if peaks else None,
                                             'cyl_median_s': med(tcyl), 'cyl_capped': capped_cyl,
                                             'cyl_peak_median': med(cyl_peaks), 'pf_cyl_agree': [agree, both]}
                print(f'  {cls} N={N} n={n}: {out[f"{cls} N={N} n={n}"]}', flush=True)
    return out

def verdict(a, b):
    if any(x['PF_ne_BF'] or x['ALG_ne_BF'] or x['butfor_yes_bf_no'] for x in a.values()):
        return 'FAIL'
    if any(r['pf_cyl_agree'][0] != r['pf_cyl_agree'][1] for r in b.values()):
        return 'FAIL'
    top = b['unary N=12 n=80']
    if top['cyl_capped'] == 0 and (top['pf_capped'] >= 6 or (top['pf_median_s'] and top['cyl_median_s'] is not None
                                                          and top['cyl_median_s'] <= top['pf_median_s'] / 10)):
        return 'WIN'
    slower_everywhere = all(r['cyl_median_s'] is not None and r['pf_median_s'] is not None and r['cyl_median_s'] > r['pf_median_s']
                            for k, r in b.items() if k.startswith('unary'))
    return 'KILL' if slower_everywhere else 'MARGINAL'

def main():
    global PLANT
    sha = guard.head(); print(f's4-blame on {sha}', flush=True)
    if '--self-test' not in sys.argv:
        t = time.time()
        a = {c: part_a(c, 300) for c in ('unary', 'affine', 'andgate')}
        for c, r in a.items():
            print(f'part A {c}: {r}', flush=True)
        print('part B:', flush=True); b = part_b()
        v = verdict(a, b); print(f'verdict: {v}  ({time.time() - t:.0f} s)')
        guard.write(HERE, 's4.json', {'sha': sha, 'verdict': v, 'part_a': a, 'part_b': b, 'seconds': round(time.time() - t)})
        sys.exit(1 if v == 'FAIL' else 0)
    rc = 0
    clean = {c: part_a(c, 60) for c in ('unary', 'affine', 'andgate')}
    if any(x['PF_ne_BF'] or x['ALG_ne_BF'] for x in clean.values()):
        print('clean self-test run disagrees:', clean); sys.exit(1)
    plants = {
        'CYL-noskip': lambda r: r['unary']['ALG_ne_BF'] > 0,
        'PF-noskip': lambda r: any(x['PF_ne_BF'] for x in r.values()),
        'BF-prefix-only': lambda r: any(x['PF_ne_BF'] for x in r.values()),
        'BF-with-e': lambda r: any(x['PF_ne_BF'] for x in r.values()),
    }
    for name, red in plants.items():
        PLANT = name; r = {c: part_a(c, 60) for c in ('unary', 'affine', 'andgate')}; PLANT = None
        ok = red(r)
        expect = name != 'BF-with-e'   # addendum 1: this plant cannot land
        print(f"plant {name}: {'RED' if ok else 'GREEN'}{'' if ok == expect else '  (unexpected)'}")
        rc |= 0 if ok == expect else 1
    print('self-test: ' + ('PASS, 3 plants red, BF-with-e green as addendum 1 expects' if rc == 0 else 'FAIL')); sys.exit(rc)

if __name__ == '__main__':
    main()
