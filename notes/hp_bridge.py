"""Bridge check: deletion-equivalence vs agreement of every deletion-contingency cause verdict.

For a history H (a sequence of step labels over a finite state), a set of labels D, and an observer obs,
verdict(H, e, G) := obs(run(H minus G)) != obs(run(H minus (G | {e}))) for e not in G.
Claim A (any observer): H1 =del H2  implies  verdicts agree for every (e, G).
Claim B (two-valued observer): verdicts agree for every (e, G)  implies  H1 =del H2.
Claim C: B fails for some three-valued observer (a counterexample is printed).
Exhaustive over random small instances; tested-not-proven.
Usage: python3 -I hp_bridge.py [--self-test]
"""
import itertools, random, sys

def run(order, steps, deleted, s0):
    s = s0
    for lab in order:
        if lab not in deleted:
            s = steps[lab][s]
    return s

def subsets(labels):
    for r in range(len(labels) + 1):
        for c in itertools.combinations(labels, r):
            yield frozenset(c)

def deq(o1, o2, steps, s0, obs):
    return all(obs[run(o1, steps, D, s0)] == obs[run(o2, steps, D, s0)] for D in subsets(o1))

def verdicts_agree(o1, o2, steps, s0, obs):
    for G in subsets(o1):
        for e in o1:
            if e in G:
                continue
            v1 = obs[run(o1, steps, G, s0)] != obs[run(o1, steps, G | {e}, s0)]
            v2 = obs[run(o2, steps, G, s0)] != obs[run(o2, steps, G | {e}, s0)]
            if v1 != v2:
                return False
    return True

def trial(rng, nstates, nsteps, nobs, plant=False):
    steps = {i: [rng.randrange(nstates) for _ in range(nstates)] for i in range(nsteps)}
    o1 = list(range(nsteps)); o2 = o1[:]; rng.shuffle(o2)
    s0 = rng.randrange(nstates)
    obs = [rng.randrange(nobs) for _ in range(nstates)]
    a = deq(o1, o2, steps, s0, obs)
    b = verdicts_agree(o1, o2, steps, s0, obs)
    if plant:
        b = not b if rng.random() < 0.5 else b  # a broken verdict test
    return a, b, (steps, o1, o2, s0, obs)

def main(plant=False):
    rng = random.Random(20261128)
    bad = 0; counts = {}
    for nobs in (2, 3):
        for _ in range(4000):
            a, b, inst = trial(rng, rng.randrange(2, 5), rng.randrange(2, 5), nobs, plant)
            counts[(nobs, a, b)] = counts.get((nobs, a, b), 0) + 1
            if a and not b:
                bad += 1  # claim A violated
            if nobs == 2 and b and not a:
                bad += 1  # claim B violated
    c_witness = counts.get((3, False, True), 0)
    print("counts (obs-values, deq, verdicts-agree):", dict(sorted(counts.items())))
    print("claim A/B violations:", bad, "| claim C witnesses (3-valued, not deq, verdicts agree):", c_witness)
    # liveness floor: both outcomes of deq must occur, or the sampler is blind
    live = all(counts.get((n, x, x), 0) > 0 for n in (2, 3) for x in (True, False))
    if not live:
        print("sampler blind: some outcome never occurred"); return 2
    if bad or c_witness == 0:
        return 1
    return 0

if __name__ == "__main__":
    if "--self-test" in sys.argv:
        rc = main(plant=True)
        print("self-test: planted verdict test must be caught; exit", rc)
        sys.exit(0 if rc == 1 else 1)
    sys.exit(main())
