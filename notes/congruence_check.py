"""Checks for CONGRUENCE.md: is deletion-equivalence a congruence, and what composes.

Scope: tested-not-proven. Random small instances, exhaustive over all pairs of orders of each instance.
Steps are random local maps on random footprints of 1 or 2 Boolean cells over N in {2, 3} cells, so that
commuting and non-commuting pairs both occur.

Notation (CONGRUENCE.md section 1):
  deq_X(H1, H2)   for every start state s in X and every kept set K, run(H1, K, s) == run(H2, K, s)
  X . H           the deletion closure { run(H, K, s) : s in X, K a kept set }  (= CFS from X)
  M_I(H1, H2)     Mazurkiewicz equivalence of two orders of distinct labels for the static independence I:
                  every pair the two orders invert is in I

Claims:
  G1  deq over ALL start states equals M_I with I = { (y, z) : y and z commute at every state }
  G2  left context law: deq_{s0}(u H1, u H2) iff deq_{s0 . u}(H1, H2)
  G3  right congruence: deq_X(H1, H2) implies deq_X(H1 v, H2 v)
  G4  deq_{s0} is not a left congruence: a witness with deq_{s0}(H1, H2) and not deq_{s0}(u H1, u H2) exists
  G6  the deletion-closure automaton satisfies Droste's INVERSE CUBE axiom: for every context X and labels a, b, c,
      a |_X c, b |_{X.a} c and a |_{X.c} b imply a |_X b, b |_X c and a |_{X.b} c   (y |_X z: commute on all of X)
  G7  it does NOT satisfy the CUBE axiom (the converse implication): a witness exists
  G5  composition: deq_X(H1, H1') implies X . H1 == X . H1', and with deq_{X . H1}(H2, H2') gives
      deq_X(H1 H2, H1' H2')  (the quotient category of section 3 is well defined)

  python3 -I congruence_check.py              # exit 0 all hold, 1 a claim fails, 2 the sampler is blind
  python3 -I congruence_check.py --self-test  # each plant must turn exactly its own claim red
"""
import itertools, random, sys

PLANT = None

def mk_instance(rng, N, nlab):
    states = list(itertools.product((0, 1), repeat=N))
    steps = {}
    for lab in range(nlab):
        k = rng.choice((1, 2))
        S = rng.sample(range(N), k)
        pts = list(itertools.product((0, 1), repeat=k))
        f = {p: rng.choice(pts) for p in pts}
        table = {}
        for s in states:
            out = list(s)
            for j, c in enumerate(S):
                out[c] = f[tuple(s[c2] for c2 in S)][j]
            table[s] = tuple(out)
        steps[lab] = table
    return states, steps

def run(order, steps, kept, s):
    for lab in order:
        if lab in kept:
            s = steps[lab][s]
    return s

def subsets(labels):
    labels = list(labels)
    for r in range(len(labels) + 1):
        for c in itertools.combinations(labels, r):
            yield frozenset(c)

def deq(X, H1, H2, steps):
    return all(run(H1, steps, K, s) == run(H2, steps, K, s) for s in X for K in subsets(H1))

def closure(X, u, steps, plantable=False):
    out = set(X)
    for lab in u:
        out |= {steps[lab][s] for s in out}
    if plantable and PLANT == 'G2-runs-not-closure':   # only the run that keeps all of u and the one that keeps none
        out = set(X) | {run(u, steps, set(u), s) for s in X}
    return out

def commute_everywhere(y, z, steps, states):
    if PLANT == 'G1-commute-at-s0':
        states = states[:1]
    return all(steps[z][steps[y][s]] == steps[y][steps[z][s]] for s in states)

def inverted_pairs(H1, H2):
    pos = {l: i for i, l in enumerate(H2)}
    return [(H1[i], H1[j]) for i in range(len(H1)) for j in range(i + 1, len(H1)) if pos[H1[i]] > pos[H1[j]]]

def main():
    rng = random.Random(20261129)
    fail = {g: 0 for g in ('G1', 'G2', 'G3', 'G4', 'G5', 'G6', 'G7')}
    seen = {'G1t': 0, 'G1f': 0, 'G2t': 0, 'G2f': 0, 'G3': 0, 'G4': 0, 'G5': 0}
    for _ in range(250):
        N = rng.choice((2, 3)); n = rng.choice((3, 4))
        states, steps = mk_instance(rng, N, n)
        labs = list(range(n))
        perms = list(itertools.permutations(labs))
        # G1
        for H1 in perms[:1]:
            for H2 in perms:
                a = deq(states, H1, H2, steps)
                b = all(commute_everywhere(y, z, steps, states) for y, z in inverted_pairs(H1, H2))
                seen['G1t' if a else 'G1f'] += 1
                if a != b:
                    fail['G1'] += 1
        s0 = rng.choice(states)
        # G2 and G4: split the labels into a prefix u and a block
        u = labs[:1] if n == 3 else labs[:2]
        rest = [l for l in labs if l not in u]
        for H1 in itertools.permutations(rest):
            for H2 in itertools.permutations(rest):
                lhs = deq([s0], list(u) + list(H1), list(u) + list(H2), steps)
                rhs = deq(sorted(closure([s0], u, steps, plantable=True)), H1, H2, steps)
                seen['G2t' if lhs else 'G2f'] += 1
                if lhs != rhs:
                    fail['G2'] += 1
                if deq([s0], H1, H2, steps) and not lhs:
                    seen['G4'] += 1
        # G3: block then suffix v
        v = labs[-1:]; blk = labs[:-1]
        for H1 in itertools.permutations(blk):
            for H2 in itertools.permutations(blk):
                if deq([s0], H1, H2, steps):
                    seen['G3'] += 1
                    if not deq([s0], list(H1) + v, list(H2) + v, steps):
                        fail['G3'] += 1
        # G5: X = {s0}, H1/H1' over the first two labels, H2/H2' over the rest
        a_, b_ = labs[:2], labs[2:]
        for H1 in itertools.permutations(a_):
            for H1p in itertools.permutations(a_):
                if not deq([s0], H1, H1p, steps):
                    continue
                X1 = closure([s0], H1, steps)
                if X1 != closure([s0], H1p, steps):
                    fail['G5'] += 1
                ctx = sorted(X1) if PLANT != 'G5-start-context' else [s0]
                for H2 in itertools.permutations(b_):
                    for H2p in itertools.permutations(b_):
                        if deq(ctx, H2, H2p, steps):
                            seen['G5'] += 1
                            if not deq([s0], list(H1) + list(H2), list(H1p) + list(H2p), steps):
                                fail['G5'] += 1
    if seen['G4'] == 0:
        fail['G4'] = 1
    prem, viol = cube_axioms()
    print("Droste axioms on the deletion-closure automaton: premises", prem, "violations", viol)
    fail['G6'] = viol['inv']
    fail['G7'] = 0 if viol['cube'] > 0 else 1
    print("instances 250; seen:", seen)
    print("failures per claim:", fail)
    if min(seen['G1t'], seen['G1f'], seen['G2t'], seen['G2f'], seen['G3'], seen['G5']) == 0:
        print("sampler blind: some outcome never occurred"); return 2, fail
    return (1 if any(fail.values()) else 0), fail

def comm(a, b, X, steps):
    return all(steps[a][steps[b][s]] == steps[b][steps[a][s]] for s in X)

def dot(X, a, steps):
    if PLANT == 'G7-static':
        return set(X)
    return set(X) | {steps[a][s] for s in X}

def cube_axioms():
    rng = random.Random(7); prem = {'cube': 0, 'inv': 0}; viol = {'cube': 0, 'inv': 0}
    for _ in range(3000):
        N = rng.choice((2, 3)); states, steps = mk_instance(rng, N, 3)
        s0 = rng.choice(states)
        for X in ({s0}, set(rng.sample(states, rng.randrange(1, len(states) + 1)))):
            for a, b, c in itertools.permutations(range(3)):
                Xb = dot(X, b, steps)
                if PLANT == 'G6-wide':
                    Xb = dot(Xb, c, steps)
                L = comm(a, b, X, steps) and comm(b, c, X, steps) and comm(a, c, Xb, steps)
                R = comm(a, c, X, steps) and comm(b, c, dot(X, a, steps), steps) and comm(a, b, dot(X, c, steps), steps)
                prem['cube'] += L; prem['inv'] += R
                viol['cube'] += L and not R; viol['inv'] += R and not L
    return prem, viol

PLANTS = {'G6-wide': 'G6', 'G7-static': 'G7', 'G1-commute-at-s0': 'G1', 'G2-runs-not-closure': 'G2', 'G5-start-context': 'G5'}

if __name__ == '__main__':
    if '--self-test' in sys.argv:
        ok = True
        for p, claim in PLANTS.items():
            PLANT = p
            rc, fail = main()
            red = sorted(g for g, v in fail.items() if v)
            hit = rc == 1 and red == [claim]
            print(f"plant {p}: red {red}, expected [{claim}] -> {'OK' if hit else 'MISS'}")
            ok &= hit
        PLANT = None
        rc, _ = main()
        ok &= rc == 0
        sys.exit(0 if ok else 1)
    sys.exit(main()[0])
