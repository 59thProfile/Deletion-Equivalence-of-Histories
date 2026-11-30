"""S2 post hoc (NOT preregistered; written after the run in 97b501f showed actual-footprint cascades miss changes).
Same 1000 part-A logs (same RNG stream). Compares a cascade built from STATIC footprints (every cell a transaction
could read or write on any branch) with the exact set, and counts how often a decision flips in the counterfactual.
  python3 -I s2-backout/posthoc.py
"""
import os, random, statistics, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE); sys.path.insert(0, os.path.join(HERE, '..', 'common'))
import guard, run as R

def static_cascade(log, k):
    tainted = set(R.static_fp(log[k])[1]); flagged = set()
    for j in range(k + 1, len(log)):
        Rs, Ws = R.static_fp(log[j])
        if (Rs | Ws) & tainted:
            flagged.add(j); tainted |= Ws
    return flagged

sha = guard.head(); print(f's2 posthoc on {sha}')
rng = random.Random('s2:A'); viol = 0; sizes = []; ex_sizes = []; flips = 0; real = tot = 0
for _ in range(1000):
    log = [R.rand_txn(rng) for _ in range(40)]; k = rng.randrange(20)
    base, fps, _ = R.replay(log); alt, _, _ = R.replay(log, {k})
    ex = {j for j in range(k + 1, 40) if alt[j] != base[j]}
    st = static_cascade(log, k)
    viol += not ex <= st; sizes.append(len(st)); ex_sizes.append(len(ex))
    flips += any(alt[j][0] != base[j][0] for j in range(k + 1, 40))
    tot += len(st); real += len(st & ex)
out = {'sha': sha, 'static_cascade_misses': viol, 'static_median': statistics.median(sizes),
       'static_mean': round(statistics.mean(sizes), 2), 'exact_median': statistics.median(ex_sizes),
       'pct_static_flagged_that_change': round(100 * real / tot, 2), 'pct_backouts_with_a_decision_flip': flips / 10}
print(out); guard.write(HERE, 's2-posthoc.json', out)
