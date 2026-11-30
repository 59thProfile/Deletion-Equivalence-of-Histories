"""Bridge lemma 3.1 with the full Halpern-Pearl conditions (CAUSE-NOTE.md section 4).

The causal model of a history H (the coarse deletion model): one endogenous Boolean variable K_l per label (actual
value 1 = the step happened), the outcome O = obs(run(H, {l : K_l = 1}, s0)), s0 fixed. Write f_H(D) =
obs(run(H minus D)) and o* = f_H(empty). For the singleton cause "K_e = 1", outcome "O = o*", and contingency
{K_g = 0 : g in G} (a deletion set G, e not in G):
  original HP (2001):  AC2(a) f(G + e) != o*  and  AC2(b) f(G) = o*
  updated  HP (2005):  AC2(a) f(G + e) != o*  and  AC2(b^u) f(G') = o* for every G' subset of G
  modified HP (2015):  the contingency may only freeze variables at their actual values, so G = empty: f({e}) != o*
  AC3 is vacuous for a singleton cause; AC1 holds because e happened and O = o*.
The paper's verdict (plan 3.1) is V(e, G) = [f(G) != f(G + e)], which has no AC2(b).

Claims:
  F1  (any observer; random histories) deletion-equivalent orders have equal V, original, updated and modified
      verdicts for every (e, G).
  F2  (two-valued observer) agreement of all V verdicts implies deletion-equivalence. Checked exhaustively over every
      pair of functions f1, f2 on the subsets of 4 labels that agree where the two kept words coincide (H2 the reverse
      of H1, the weakest such constraint): V fixes every edge flip of the cube and f(L) is shared, so f is fixed.
  F3  (two-valued observer) agreement of all ORIGINAL-HP verdicts does NOT imply deletion-equivalence, even with equal
      actual outcomes: a witness on 4 labels is built as an explicit state machine and checked by running it.
  F4  the same for the UPDATED-HP verdicts.
  F5  the same for the MODIFIED-HP verdicts (one per label).
  Every realizable pair is realized by the prefix-tree machine (one state per word), so F3 to F5 witnesses are real
  histories of deterministic steps.
Plants: 'F1-unsorted' (verdicts listed in each order's own label order, so equal verdicts look unequal) must turn F1
red; 'V-is-orig' (F2 run with the original-HP verdict in place of V) must turn F2 red; 'orig-is-V' (F3 searched
with V in place of the original verdict) must turn F3 red, since V never collides.
Scope: tested-not-proven (F2 exhaustive at 4 labels, with the proof in CAUSE-NOTE.md Lemma 5; F3 to F5 witnesses).
Note: hp_bridge.py's random sampler used at most 4 states and found no F3-type witness; the witnesses here need more
states (the prefix-tree machine on 4 labels), which is why this check enumerates functions instead of sampling machines.

  python3 -I hp_full_check.py [--self-test]
"""
import itertools, random, sys

PLANT = None

def subsets(labels):
    labels = list(labels)
    for r in range(len(labels) + 1):
        for c in itertools.combinations(labels, r):
            yield frozenset(c)

def verdict_sigs(f, labs):
    o = f[frozenset()]
    V, orig, upd = [], [], []
    for G in subsets(labs):
        for e in labs:
            if e in G:
                continue
            a = f[G | {e}] != o
            V.append(f[G] != f[G | {e}])
            orig.append(a and f[G] == o)
            upd.append(a and all(f[Gp] == o for Gp in subsets(G)))
    mod = tuple(f[frozenset([e])] != o for e in labs)
    return tuple(V), tuple(orig), tuple(upd), mod

# ---------- F1: random histories ----------

def run(order, steps, deleted, s0):
    s = s0
    for lab in order:
        if lab not in deleted:
            s = steps[lab][s]
    return s

def f_of(order, steps, s0, obs):
    return {D: obs[run(order, steps, D, s0)] for D in subsets(order)}

def check_F1(rng):
    bad = 0; seen = 0
    for _ in range(3000):
        ns = rng.randrange(2, 7); n = rng.randrange(2, 5)
        steps = {i: [rng.randrange(ns) for _ in range(ns)] for i in range(n)}
        s0 = rng.randrange(ns); obs = [rng.randrange(rng.choice((2, 3))) for _ in range(ns)]
        o1 = list(range(n)); o2 = o1[:]; rng.shuffle(o2)
        f1, f2 = f_of(o1, steps, s0, obs), f_of(o2, steps, s0, obs)
        if f1 == f2:
            seen += 1
            k1, k2 = (o1, o2) if PLANT == 'F1-unsorted' else (sorted(o1), sorted(o2))
            if verdict_sigs(f1, k1) != verdict_sigs(f2, k2):
                bad += 1
    return bad, seen

# ---------- F2 to F5: all functions on the 4-label cube ----------

def cube_groups(n, which):
    labs = list(range(n)); sets = list(subsets(labs))
    forced = [D for D in sets if n - len(D) <= 1]   # kept words of length <= 1 coincide in H1 and its reverse
    groups = {}
    for bits in range(2 ** len(sets)):
        f = {D: (bits >> i) & 1 for i, D in enumerate(sets)}
        V, orig, upd, mod = verdict_sigs(f, labs)
        sig = {'V': V, 'orig': orig, 'upd': upd, 'mod': mod}[which]
        key = (sig, tuple(f[D] for D in forced))
        groups.setdefault(key, []).append(f)
    return groups

def collision(groups, same_outcome):
    for g in groups.values():
        for a, b in itertools.combinations(g, 2):
            if a != b and (not same_outcome or a[frozenset()] == b[frozenset()]):
                return a, b
    return None

def realize(f1, f2, n):
    """prefix-tree machine: states are label words; H1 = 0..n-1, H2 = reverse; returns steps, s0, obs"""
    H1 = list(range(n)); H2 = H1[::-1]
    words = set()
    for L in range(n + 1):
        for w in itertools.permutations(range(n), L):
            words.add(w)
    states = sorted(words, key=lambda w: (len(w), w)); index = {w: i for i, w in enumerate(states)}
    obs = [0] * len(states)
    for f, H in ((f1, H1), (f2, H2)):
        for D in subsets(range(n)):
            w = tuple(l for l in H if l not in D)
            obs[index[w]] = f[D]
    steps = {l: [index[w + (l,)] if l not in w else index[w] for w in states] for l in range(n)}
    # verify by running the histories
    for f, H in ((f1, H1), (f2, H2)):
        for D in subsets(range(n)):
            if obs[run(H, steps, D, 0)] != f[D]:
                return None
    return steps, obs, H1, H2

def main():
    rng = random.Random(29112026)
    red = []
    bad1, seen1 = check_F1(rng)
    print(f"F1: {seen1} deletion-equivalent random pairs, {bad1} with unequal verdicts")
    if bad1 or seen1 == 0:
        red.append('F1')
    n = 4
    g = cube_groups(n, 'orig' if PLANT == 'V-is-orig' else 'V')
    c = collision(g, False)
    print("F2: V-signature collisions among", 2 ** 16, "functions:", "none" if c is None else "found")
    if c is not None:
        red.append('F2')
    for claim, which in (('F3', 'orig'), ('F4', 'upd'), ('F5', 'mod')):
        w = which if not (PLANT == 'orig-is-V' and claim == 'F3') else 'V'
        c = collision(cube_groups(n, w), True)
        if c is None:
            print(f"{claim}: no witness"); red.append(claim); continue
        r = realize(c[0], c[1], n)
        if r is None:
            print(f"{claim}: witness not realizable"); red.append(claim); continue
        steps, obs, H1, H2 = r
        diff = [sorted(D) for D in subsets(range(n)) if c[0][D] != c[1][D]]
        print(f"{claim}: witness H1={H1} H2={H2}, same actual outcome {c[0][frozenset()]}, "
              f"{len(obs)}-state prefix-tree machine, the runs differ when deleting {diff}")
    return (1 if red else 0), sorted(red)

if __name__ == '__main__':
    if '--self-test' in sys.argv:
        ok = True
        for p, exp in (('F1-unsorted', ['F1']), ('V-is-orig', ['F2']), ('orig-is-V', ['F3'])):
            PLANT = p
            rc, red = main()
            print(f"plant {p}: red {red}, expected {exp}")
            ok &= (rc == 1 and red == exp)
        PLANT = None
        ok &= main()[0] == 0
        sys.exit(0 if ok else 1)
    sys.exit(main()[0])
