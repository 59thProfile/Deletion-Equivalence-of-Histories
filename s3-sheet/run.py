"""S3: spreadsheet selective undo. See PREREG.md (committed 75feb6e before this file existed).

  python3 -I s3-sheet/run.py                 the preregistered run, writes results/s3.json
  python3 -I s3-sheet/run.py --self-test     the two plants
  python3 -I s3-sheet/run.py --export N      print N sessions with Python's answers as JSON (for the page check)
Exit 0 pass, 1 a finding, 2 could not measure.
"""
import json, os, random, statistics, sys, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'common'))
import guard

START = [10, 20, 30, 40, 50, 60]
CELLS = 'ABCDEF'
PLANT = None

def rand_session(rng):
    out = []
    for _ in range(20):
        who = rng.randrange(3)
        k = rng.choices(['set', 'add', 'paste'], weights=[40, 35, 25])[0]
        if k == 'set': out.append([who, 'set', rng.randrange(6), rng.randrange(100)])
        elif k == 'add': out.append([who, 'add', rng.randrange(6), rng.choice([x for x in range(-10, 11) if x])])
        else:
            a, b = rng.sample(range(6), 2); out.append([who, 'paste', a, b])
    return out

def target(ed):
    return ed[3] if ed[1] == 'paste' else ed[2]

def apply(ed, s):
    """returns the value written (the edit's effect); mutates s"""
    k = ed[1]
    if k == 'set': s[ed[2]] = ed[3]
    elif k == 'add': s[ed[2]] += ed[3]
    else: s[ed[3]] = s[ed[2]]
    return s[target(ed)]

def replay_without(edits, e):
    s = list(START); eff = {}
    for i, ed in enumerate(edits):
        if i == e: continue
        if PLANT == 'X-skip-later' and e >= 0 and i > e: break
        eff[i] = apply(ed, s)
    return s, eff

def replay_independent(edits, skip):
    # written separately from replay_without, on purpose: a dict sheet and an explicit branch per kind
    sheet = dict(zip(CELLS, START))
    for i, (who, kind, x, y) in enumerate(edits):
        if i == skip: continue
        if kind == 'set': sheet[CELLS[x]] = y
        elif kind == 'add': sheet[CELLS[x]] = sheet[CELLS[x]] + y
        elif kind == 'paste': sheet[CELLS[y]] = sheet[CELLS[x]]
    return [sheet[c] for c in CELLS]

def policies(edits, e):
    full, eff_full = replay_without(edits, -1)
    before = list(START)
    for ed in edits[:e]: apply(ed, before)
    X, eff_x = replay_without(edits, e)
    conflicts = [i for i in range(e + 1, len(edits)) if eff_x.get(i) != eff_full[i]]
    L = before
    lost = sum(1 for ed in edits[e + 1:] if ed[0] != edits[e][0])
    if PLANT == 'N-is-X':
        N = list(X)
    else:
        N = list(full); ed = edits[e]
        if ed[1] == 'add': N[ed[2]] -= ed[3]
        else: N[target(ed)] = before[target(ed)]
    return {'X': X, 'N': N, 'L': L, 'conflicts': conflicts, 'lost': lost}

def measure(n):
    rng = random.Random('s3')
    o1 = 0; n_wrong = 0; lost = []; clean = 0; nconf = []; n_right_but_conf = 0
    for _ in range(n):
        ed = rand_session(rng); e = rng.randrange(15)
        p = policies(ed, e)
        o1 += p['X'] != replay_independent(ed, e)
        wrong = p['N'] != p['X']; n_wrong += wrong
        lost.append(p['lost'])
        if p['conflicts']: nconf.append(len(p['conflicts']))
        else: clean += 1
        n_right_but_conf += (not wrong) and bool(p['conflicts'])
    return {'n': n, 'O1_failures': o1, 'pct_N_wrong': round(100 * n_wrong / n, 2),
            'mean_other_edits_L_drops': round(statistics.mean(lost), 2),
            'pct_X_conflict_free': round(100 * clean / n, 2),
            'mean_conflicts_when_any': round(statistics.mean(nconf), 2) if nconf else 0,
            'pct_N_right_but_conflicts': round(100 * n_right_but_conf / n, 2)}

def main():
    global PLANT
    if '--export' in sys.argv:
        n = int(sys.argv[sys.argv.index('--export') + 1]); rng = random.Random('s3:export'); out = []
        for _ in range(n):
            ed = rand_session(rng); e = rng.randrange(15); out.append({'edits': ed, 'e': e, 'py': policies(ed, e)})
        print(json.dumps(out)); return
    sha = guard.head(); print(f's3-sheet on {sha}')
    if '--self-test' not in sys.argv:
        t = time.time(); r = measure(2000); print(r)
        guard.write(HERE, 's3.json', {'sha': sha, **r, 'seconds': round(time.time() - t)})
        sys.exit(1 if r['O1_failures'] else 0)
    rc = 0; base = measure(500)
    if base['O1_failures'] or base['pct_N_wrong'] == 0:
        print('clean run not green:', base); sys.exit(1)
    PLANT = 'X-skip-later'; ok = measure(500)['O1_failures'] > 0; print('plant X-skip-later:', 'RED' if ok else 'GREEN (missed)'); rc |= not ok
    PLANT = 'N-is-X'; ok = measure(500)['pct_N_wrong'] == 0; print('plant N-is-X:', 'RED' if ok else 'GREEN (missed)'); rc |= not ok
    PLANT = None; print('self-test: ' + ('PASS, 2 plants red' if rc == 0 else 'FAIL')); sys.exit(rc)

if __name__ == '__main__':
    main()
