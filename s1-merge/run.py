"""S1: merge check. See PREREG.md (committed 75feb6e before this file existed).

  python3 -I s1-merge/run.py              the preregistered run, writes results/s1.json
  python3 -I s1-merge/run.py --self-test  the four plants, 500 instances per mix, each must turn its metric red
Exit 0 pass, 1 a finding (FAIL verdict or a plant that stayed green), 2 could not measure.
"""
import itertools, os, random, statistics, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'common'))
import guard

NC, D = 4, 4
S0 = (0,) * NC
ALL = list(itertools.product(range(D), repeat=NC))
PLANT = None
COST = [0]  # step applications, counted for D and B separately by the caller

# ---------------- steps ----------------

class Step:
    __slots__ = ('label', 'kind', 'args', 'R', 'W')
    def __init__(self, label, kind, args, R, W):
        self.label, self.kind, self.args, self.R, self.W = label, kind, args, frozenset(R), frozenset(W)
    def __repr__(self):
        return f'{self.label}:{self.kind}{self.args}'

def apply(st, s):
    COST[0] += 1
    k, a = st.kind, st.args
    s = list(s)
    if k == 'set':
        s[a[0]] = a[1]
    elif k == 'inc':
        s[a[0]] = (s[a[0]] + 1) % D
    elif k == 'max':
        s[a[0]] = max(s[a[0]], a[1])
    elif k == 'or':
        s[a[0]] |= a[1]
    elif k == 'copy':
        s[a[1]] = s[a[0]]
    elif k == 'gset':
        if s[a[0]] != 0: s[a[1]] = a[2]
    elif k == 'aset':
        if s[a[0]] != 0 and s[a[1]] != 0: s[a[2]] = a[3]
    elif k == 'ginc':
        if s[a[0]] == a[1]: s[a[2]] = (s[a[2]] + 1) % D
    return tuple(s)

def run(word, s):
    for st in word:
        s = apply(st, s)
    return s

MIXES = {
    'flags': {'set': 30, 'gset': 40, 'max': 15, 'or': 15},
    'counters': {'inc': 40, 'max': 20, 'or': 20, 'set': 20},
    'andgates': {'aset': 40, 'set': 20, 'inc': 20, 'gset': 20},
    'uniform': {k: 1 for k in ('set', 'inc', 'max', 'or', 'copy', 'gset', 'aset', 'ginc')},
}

def rand_step(rng, mix, label):
    kinds = list(MIXES[mix]); k = rng.choices(kinds, weights=[MIXES[mix][x] for x in kinds])[0]
    v = lambda: rng.randrange(D)
    if k == 'set':
        c = rng.randrange(NC); return Step(label, k, (c, v()), [], [c])
    if k in ('inc',):
        c = rng.randrange(NC); return Step(label, k, (c,), [c], [c])
    if k == 'max':
        c = rng.randrange(NC); return Step(label, k, (c, v()), [c], [c])
    if k == 'or':
        c = rng.randrange(NC); return Step(label, k, (c, rng.randrange(1, D)), [c], [c])
    if k == 'copy':
        a, b = rng.sample(range(NC), 2); return Step(label, k, (a, b), [a], [b])
    if k == 'gset':
        g, c = rng.sample(range(NC), 2); return Step(label, k, (g, c, v()), [g], [c])
    if k == 'aset':
        g, h, c = rng.sample(range(NC), 3); return Step(label, k, (g, h, c, v()), [g, h], [c])
    if k == 'ginc':
        g, c = rng.sample(range(NC), 2); return Step(label, k, (g, v(), c), [g, c], [c])
    raise ValueError(k)

def instance(rng, mix):
    u = [rand_step(rng, mix, f'u{i}') for i in range(6)]
    h1 = [rand_step(rng, mix, f'h{i}') for i in range(5)]
    h2 = list(h1)
    while [x.label for x in h2] == [x.label for x in h1]:
        rng.shuffle(h2)
    return u, h1, h2

def inverted_pairs(h1, h2):
    p2 = {st.label: i for i, st in enumerate(h2)}
    return [(h1[i], h1[j]) for i in range(len(h1)) for j in range(i + 1, len(h1)) if p2[h1[i].label] > p2[h1[j].label]]

# ---------------- methods ----------------

def method_C(u, h1, h2):
    return run(u + h1, S0) == run(u + h2, S0)

def method_F(u, h1, h2):
    for y, z in inverted_pairs(h1, h2):
        if PLANT == 'F-noread':
            if y.W & z.W: return False
        elif (y.W & (z.R | z.W)) or (z.W & y.R):
            return False
    return True

_gcache = {}
def commute_global(y, z, rng=None):
    if PLANT == 'G-sample':
        states = rng.sample(ALL, 8)
    else:
        states = ALL
    for s in states:
        if apply(z, apply(y, s)) != apply(y, apply(z, s)):
            return False
    return True

def method_G(u, h1, h2, rng):
    return all(commute_global(y, z, rng) for y, z in inverted_pairs(h1, h2))

def reach_with_paths(word):
    """states reached from S0 by subsequences of word, each with one subsequence (list of steps) reaching it"""
    if PLANT == 'D-noclosure':
        return {run(word, S0): list(word)}
    R = {S0: []}
    for st in word:
        for s, path in list(R.items()):
            t = apply(st, s)
            if t not in R:
                R[t] = path + [st]
    return R

def method_D(u, h1, h2):
    """returns (accept, failing (y, z, sigma) or None)"""
    pos = {st.label: i for i, st in enumerate(h1)}
    cur = list(h2)
    changed = True
    while changed:
        changed = False
        for i in range(len(cur) - 1):
            y, z = cur[i], cur[i + 1]
            if pos[y.label] > pos[z.label]:
                R = reach_with_paths(u + cur[:i])
                for s, path in R.items():
                    if apply(z, apply(y, s)) != apply(y, apply(z, s)):
                        return False, (y, z, path)
                cur[i], cur[i + 1] = z, y
                changed = True
    return True, None

def prefix_states(u):
    if PLANT == 'B-noprefix':
        return {run(u, S0)}
    R = {S0}
    for st in u:
        R |= {apply(st, s) for s in R}
    return R

def method_B(u, h1, h2):
    R = prefix_states(u)
    labels = [st.label for st in h1]
    for r in range(len(labels) + 1):
        for keep in itertools.combinations(labels, r):
            K = set(keep)
            w1 = [st for st in h1 if st.label in K]; w2 = [st for st in h2 if st.label in K]
            for s in R:
                if run(w1, s) != run(w2, s):
                    return False
    return True

def method_Bn(u, h1, h2):
    allst = u + h1
    for r in range(len(allst) + 1):
        for keep in itertools.combinations([st.label for st in allst], r):
            K = set(keep)
            if run([st for st in u + h1 if st.label in K], S0) != run([st for st in u + h2 if st.label in K], S0):
                return False
    return True

def witness_valid(u, h1, h2, y, z, path):
    K = {st.label for st in path} | {y.label, z.label}
    return run([st for st in u + h1 if st.label in K], S0) != run([st for st in u + h2 if st.label in K], S0)

# ---------------- driver ----------------

def pct(xs, q):
    xs = sorted(xs); return xs[min(len(xs) - 1, int(q * len(xs)))]

def run_mix(mix, n, naive_n):
    rng = random.Random('s1:' + mix)
    grng = random.Random('s1-gsample:' + mix)
    acc = {m: 0 for m in 'CFGDB'}
    fa = {m: 0 for m in 'CFGD'}
    d_ne_b = 0; b_ne_bn = 0; naive_done = 0
    costD, costB = [], []
    wit_ok = wit_n = 0
    for i in range(n):
        u, h1, h2 = instance(rng, mix)
        c = method_C(u, h1, h2); f = method_F(u, h1, h2); g = method_G(u, h1, h2, grng)
        COST[0] = 0; d, fail = method_D(u, h1, h2); costD.append(COST[0])
        COST[0] = 0; b = method_B(u, h1, h2); costB.append(COST[0])
        for m, v in zip('CFGDB', (c, f, g, d, b)):
            acc[m] += v
        for m, v in zip('CFGD', (c, f, g, d)):
            fa[m] += (v and not b)
        d_ne_b += (d != b)
        if i < naive_n:
            naive_done += 1; b_ne_bn += (b != method_Bn(u, h1, h2))
        if not d and fail is not None:
            wit_n += 1; wit_ok += witness_valid(u, h1, h2, *fail)
    rate = {m: round(100 * acc[m] / n, 2) for m in acc}
    return {
        'n': n, 'accept_pct': rate, 'false_accepts': fa, 'D_ne_B': d_ne_b,
        'B_vs_Bn_checked': naive_done, 'B_ne_Bn': b_ne_bn,
        'gain_D_minus_G_pts': round(rate['D'] - rate['G'], 2),
        'cost_D': {'median': statistics.median(costD), 'p90': pct(costD, 0.9), 'max': max(costD)},
        'cost_B': {'median': statistics.median(costB), 'p90': pct(costB, 0.9), 'max': max(costB)},
        'witness_valid': [wit_ok, wit_n],
        'blind_ok': 5 <= rate['B'] <= 95,
    }

def verdict(res):
    if any(r['false_accepts'][m] for r in res.values() for m in 'FGD') or any(r['D_ne_B'] for r in res.values()) \
            or any(r['B_ne_Bn'] for r in res.values()):
        return 'FAIL'
    informative = {k: r for k, r in res.items() if r['blind_ok']}
    if not informative:
        return 'UNINFORMATIVE'
    if any(r['gain_D_minus_G_pts'] >= 10 for r in informative.values()):
        return 'WIN'
    if all(r['gain_D_minus_G_pts'] < 2 for r in informative.values()):
        return 'KILL'
    return 'MARGINAL'

def table(res):
    print(f"{'mix':10} {'C':>6} {'F':>6} {'G':>6} {'D':>6} {'B':>6}  {'D-G':>6}  C-false  F/G/D-false  D!=B  B!=Bn  costD med/max  costB med/max  witness")
    for k, r in res.items():
        a = r['accept_pct']; f = r['false_accepts']
        print(f"{k:10} {a['C']:6} {a['F']:6} {a['G']:6} {a['D']:6} {a['B']:6}  {r['gain_D_minus_G_pts']:6}  "
              f"{f['C']:7}  {f['F']}/{f['G']}/{f['D']:<9} {r['D_ne_B']:4}  {r['B_ne_Bn']:3}/{r['B_vs_Bn_checked']}  "
              f"{r['cost_D']['median']}/{r['cost_D']['max']:<8} {r['cost_B']['median']}/{r['cost_B']['max']:<8} "
              f"{r['witness_valid'][0]}/{r['witness_valid'][1]}" + ('' if r['blind_ok'] else '  UNINFORMATIVE'))

def main():
    global PLANT
    sha = guard.head()
    print(f's1-merge on {sha}')
    if '--self-test' not in sys.argv:
        t = time.time()
        res = {m: run_mix(m, 2000, 200) for m in MIXES}
        v = verdict(res); table(res)
        print(f'verdict: {v}  ({time.time() - t:.0f} s)')
        guard.write(HERE, 's1.json', {'sha': sha, 'verdict': v, 'mixes': res, 'seconds': round(time.time() - t)})
        sys.exit(1 if v == 'FAIL' else 0)
    rc = 0
    # the clean run at self-test size must itself be green on soundness
    PLANT = None
    clean = {m: run_mix(m, 500, 100) for m in MIXES}
    if verdict(clean) == 'FAIL':
        print('clean self-test run FAILS soundness'); sys.exit(1)
    checks = {
        'F-noread': lambda r: any(x['false_accepts']['F'] for x in r.values()),
        'D-noclosure': lambda r: any(x['D_ne_B'] for x in r.values()),
        'G-sample': lambda r: any(x['false_accepts']['G'] for x in r.values()),
        'B-noprefix': lambda r: any(x['B_ne_Bn'] for x in r.values()),
    }
    for name, red in checks.items():
        PLANT = name
        r = {m: run_mix(m, 500, 100) for m in MIXES}
        ok = red(r)
        print(f"plant {name}: {'RED' if ok else 'GREEN (missed)'}  "
              + ' '.join(f"{k}:F{x['false_accepts']['F']}/G{x['false_accepts']['G']}/D!=B{x['D_ne_B']}/B!=Bn{x['B_ne_Bn']}" for k, x in r.items()))
        rc |= 0 if ok else 1
    PLANT = None
    print('self-test: ' + ('PASS, 4 plants red' if rc == 0 else 'FAIL'))
    sys.exit(rc)

if __name__ == '__main__':
    main()
