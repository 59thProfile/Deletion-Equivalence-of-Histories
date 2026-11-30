"""S2: transaction backout. See PREREG.md (committed 75feb6e before this file existed).

  python3 -I s2-backout/run.py              the preregistered run, writes results/s2.json
  python3 -I s2-backout/run.py --self-test  the three plants, 200 logs per part
Exit 0 pass, 1 a finding (FAIL verdict or a plant that stayed green), 2 could not measure.
"""
import itertools, os, random, statistics, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'common'))
import guard

NA, CAP = 5, 15
S0 = (8,) * NA
PLANT = None
COST = [0]
KINDS = {'dep': 30, 'wd': 25, 'xfer': 25, 'int': 10, 'audit': 10}

def rand_txn(rng):
    k = rng.choices(list(KINDS), weights=list(KINDS.values()))[0]
    if k == 'dep': return (k, rng.randrange(NA), rng.randint(1, 3))
    if k == 'wd': return (k, rng.randrange(NA), rng.randint(1, 4))
    if k == 'xfer':
        a, b = rng.sample(range(NA), 2); return (k, a, b, rng.randint(1, 4))
    return (k, rng.randrange(NA))

def static_fp(t):
    k = t[0]
    if k == 'xfer': return {t[1], t[2]}, {t[1], t[2]}
    if k == 'audit': return {t[1]}, set()
    return {t[1]}, {t[1]}

def step(t, s):
    """returns (new state, outcome, actual R, actual W)"""
    COST[0] += 1
    k = t[0]; s = list(s)
    if k == 'dep':
        a = t[1]; old = s[a]; s[a] = min(CAP, old + t[2]); return tuple(s), ('ok', ((a, s[a] - old),)), {a}, {a}
    if k == 'wd':
        a = t[1]
        if s[a] >= t[2]:
            s[a] -= t[2]; return tuple(s), ('ok', ((a, -t[2]),)), {a}, {a}
        return tuple(s), ('declined', ()), {a}, set()
    if k == 'xfer':
        a, b, x = t[1], t[2], t[3]
        if s[a] >= x:
            ob = s[b]; s[a] -= x; s[b] = min(CAP, ob + x)
            return tuple(s), ('ok', ((a, -x), (b, s[b] - ob))), {a, b}, {a, b}
        return tuple(s), ('declined', ()), {a}, set()
    if k == 'int':
        a = t[1]; old = s[a]; s[a] = min(CAP, old + old // 4); return tuple(s), ('ok', ((a, s[a] - old),)), {a}, {a}
    if k == 'audit':
        a = t[1]; return tuple(s), ('flag' if s[a] < 5 else 'ok', ()), {a}, set()
    raise ValueError(k)

def outcome_key(o):
    return o[0] if PLANT == 'exact-decision-only' else o

def replay(log, skip=frozenset()):
    """outcomes by index (None for skipped), actual footprints, final state"""
    s = S0; outs = {}; fps = {}
    for i, t in enumerate(log):
        if i in skip: continue
        s, o, R, W = step(t, s); outs[i] = o; fps[i] = (R, W)
    return outs, fps, s

# ---------------- part A ----------------

def exact_affected(log, k, base):
    alt, _, _ = replay(log, {k})
    return {j for j in range(k + 1, len(log)) if outcome_key(alt[j]) != outcome_key(base[j])}

def correct_affected(log, k, base):
    alt, _, _ = replay(log, {k})
    return {j for j in range(k + 1, len(log)) if alt[j] != base[j]}

def rw_cascade(log, k, fps):
    tainted = set(fps[k][1]); flagged = set()
    for j in range(k + 1, len(log)):
        R, W = fps[j]
        if (R | W) & tainted:
            flagged.add(j)
            if PLANT != 'RW-nontransitive':
                tainted |= W
    return flagged

def part_a(n):
    rng = random.Random('s2:A')
    viol = 0; rw_sizes = []; ex_sizes = []; rw_only = 0; flagged_tot = 0; flagged_real = 0; ex_nonempty = 0
    decision_only_diff = 0; viol_examples = []
    for _ in range(n):
        log = [rand_txn(rng) for _ in range(40)]
        k = rng.randrange(20)
        base, fps, _ = replay(log)
        ex = exact_affected(log, k, base); rw = rw_cascade(log, k, fps)
        decision_only_diff += (ex != correct_affected(log, k, base))
        if not ex <= rw:
            viol += 1
            if len(viol_examples) < 3: viol_examples.append({'k': k, 'missed': sorted(ex - rw), 'log': log})
        rw_sizes.append(len(rw)); ex_sizes.append(len(ex))
        rw_only += (bool(rw) and not ex); ex_nonempty += bool(ex)
        flagged_tot += len(rw); flagged_real += len(rw & ex)
    return {
        'n': n, 'O_A1_violations': viol, 'violation_examples': viol_examples,
        'rw_median': statistics.median(rw_sizes), 'rw_mean': round(statistics.mean(rw_sizes), 2),
        'exact_median': statistics.median(ex_sizes), 'exact_mean': round(statistics.mean(ex_sizes), 2),
        'pct_rw_flags_but_exact_none': round(100 * rw_only / n, 2),
        'pct_rw_flagged_that_change': round(100 * flagged_real / max(1, flagged_tot), 2),
        'pct_exact_nonempty': round(100 * ex_nonempty / n, 2),
        'exact_ne_correct': decision_only_diff,
    }

# ---------------- part B ----------------

def brute_robust(log, S):
    outs = {}
    for r in range(len(S) + 1):
        for G in itertools.combinations(S, r):
            o, _, _ = replay(log, set(G))
            for j, v in o.items():
                outs.setdefault(j, set()).add(v)
    return outs

def m_robust(log, S, cone=None):
    """set-walk; with cone, states are projected (non-cone cells pinned to S0) and steps not writing the cone skipped"""
    def proj(s):
        return s if cone is None else tuple(v if c in cone else S0[c] for c, v in enumerate(s))
    states = {proj(S0)}; outs = {}
    Sset = set(S)
    for i, t in enumerate(log):
        R, W = static_fp(t)
        record = cone is None or i == cone_j[0]
        if cone is not None and not (W & cone) and not record:
            continue
        nxt = set(); seen = set()
        for s in states:
            s2, o, _, _ = step(t, s)
            if record: seen.add(o)
            nxt.add(proj(s2))
        if record:
            outs[i] = seen
        states = (states | nxt) if i in Sset else nxt
        if cone is not None and i == cone_j[0]:
            break
    return outs

cone_j = [None]

def cone_of(log, j):
    C = set(static_fp(log[j])[0])
    if PLANT == 'Mc-directcone':
        return C
    changed = True
    while changed:
        changed = False
        for i in range(j):
            R, W = static_fp(log[i])
            if (W & C) and not R <= C:
                C |= R; changed = True
    return C

def part_b(n, k, rng):
    dis_m = dis_mc = 0; robust = nonrobust = 0; ratios_mc = []; ratios_m = []
    for _ in range(n):
        log = [rand_txn(rng) for _ in range(40)]
        S = sorted(rng.sample(range(20), k))
        COST[0] = 0; bo = brute_robust(log, S); cb = COST[0]
        COST[0] = 0; mo = m_robust(log, S); cm = COST[0]
        COST[0] = 0
        targets = [j for j in range(S[0] + 1, len(log)) if j not in S]
        for j in targets:
            b = len(bo[j]) == 1
            robust += b; nonrobust += (not b)
            dis_m += ((len(mo[j]) == 1) != b) or (mo[j] != bo[j])
            cone_j[0] = j
            mc = m_robust(log, S, cone_of(log, j))
            dis_mc += ((len(mc[j]) == 1) != b)
        cmc = COST[0]
        ratios_mc.append(cb / max(1, cmc)); ratios_m.append(cb / max(1, cm))
    return {'n': n, 'k': k, 'M_disagree': dis_m, 'Mc_disagree': dis_mc, 'robust': robust, 'nonrobust': nonrobust,
            'ratio_brute_over_Mc_median': round(statistics.median(ratios_mc), 3),
            'ratio_brute_over_M_median': round(statistics.median(ratios_m), 3),
            'ratio_brute_over_Mc_p10_p90': [round(sorted(ratios_mc)[len(ratios_mc) // 10], 3), round(sorted(ratios_mc)[9 * len(ratios_mc) // 10], 3)]}

def verdict(a, b4, b6):
    if a['O_A1_violations'] or b4['M_disagree'] or b4['Mc_disagree'] or b6['M_disagree'] or b6['Mc_disagree']:
        return 'FAIL'
    r = b6['ratio_brute_over_Mc_median']
    return 'WIN' if r >= 2 else ('KILL' if r < 1.2 else 'MARGINAL')

def blind(a, b4, b6):
    ok_a = 10 <= a['pct_exact_nonempty'] <= 90
    ok_b = all(5 <= 100 * b['robust'] / (b['robust'] + b['nonrobust']) <= 95 for b in (b4, b6))
    return ok_a, ok_b

def main():
    global PLANT
    sha = guard.head(); print(f's2-backout on {sha}')
    if '--self-test' not in sys.argv:
        t = time.time()
        a = part_a(1000); rb = random.Random('s2:B'); b4 = part_b(300, 4, rb); b6 = part_b(300, 6, rb)
        v = verdict(a, b4, b6); ba, bb = blind(a, b4, b6)
        print('part A:', {x: y for x, y in a.items() if x != 'violation_examples'})
        for e in a['violation_examples']:
            print('  violation example:', e)
        print('part B k=4:', b4); print('part B k=6:', b6)
        print(f'blindness control: part A {"ok" if ba else "UNINFORMATIVE"}, part B {"ok" if bb else "UNINFORMATIVE"}')
        print(f'verdict: {v}  ({time.time() - t:.0f} s)')
        guard.write(HERE, 's2.json', {'sha': sha, 'verdict': v, 'part_a': a, 'part_b_k4': b4, 'part_b_k6': b6,
                                      'blind_ok': [ba, bb], 'seconds': round(time.time() - t)})
        sys.exit(1 if v == 'FAIL' else 0)
    rc = 0
    PLANT = None
    a = part_a(200); b = part_b(60, 6, random.Random('s2:B'))
    print(f"clean: O-A1 violations {a['O_A1_violations']}, Mc disagreements {b['Mc_disagree']}, exact!=correct {a['exact_ne_correct']}")
    for name, red in {
        'RW-nontransitive': lambda: part_a(200)['O_A1_violations'] > 0,
        'Mc-directcone': lambda: part_b(60, 6, random.Random('s2:B'))['Mc_disagree'] > 0,
        'exact-decision-only': lambda: part_a(200)['exact_ne_correct'] > 0,
    }.items():
        PLANT = name; ok = red(); PLANT = None
        print(f"plant {name}: {'RED' if ok else 'GREEN (missed)'}"); rc |= 0 if ok else 1
    print('self-test: ' + ('PASS, 3 plants red' if rc == 0 else 'FAIL'))
    sys.exit(rc)

if __name__ == '__main__':
    main()
