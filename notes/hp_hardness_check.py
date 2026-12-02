"""Original Halpern-Pearl cause by deletion is NP-complete for Boolean two-cell steps (CAUSE-NOTE.md, Theorem 7).

Original HP (the coarse deletion model of CAUSE-NOTE.md section 4), with f(D) = obs(run(H minus D)) and o* = f(empty):
  HP(H, e):  there is G, e not in G, with f(G) = o* and f(G + e) != o*.
CAUSE-NOTE.md Theorem 2 shows AC (only f(G) != f(G + e)) is NP-complete; its instance does not transfer as it stands,
because the actual outcome o* depends on the formula. This adds normalizing copies so that, in the run that keeps e,
every carrier holds the value that makes each gate output what it would output with its literal false. Then o* is
the same constant r for every formula, the kept run gives r at the observer whenever the difference reaches it, and
HP holds iff some G carries the difference to the observer, iff the CNF is satisfiable.

The instance, for any Boolean two-cell f not affine over GF(2), with g = f_j an AND-type output, the carrier always on
the other position o, act = the value at position j that lets a difference at o pass, nu = the value at o for which
g(act, nu) = r = g(not act, anything):
  cells x_i (0), T_0 (0), T_1..T_m (act), per literal gadget fresh X (0), Y (not act), Z (0)
  x_i := 1;  e: T_0 := 1;  per clause C and literal l of C:
    X := T_{C-1} or not T_{C-1}   (so that X = nu in the kept run: T_0 = 1 there, every later T_C = r)
    Y := l or not l               (Y = act exactly when l is true)
    f on (X, Y) with output j on Y
    Z := Y or not Y               (so that Z = nu in the kept run, where Y = r)
    f on (T_C, Z) with output j on T_C
  obs = T_m.
Claims, exhaustive over the 192 non-affine maps with random small CNFs:
  P1  o* = r for every instance (the actual outcome does not depend on the formula)
  P2  HP holds iff the CNF is satisfiable
  P3  on the same formulas, Theorem 2's instance without the normalizing copies (reported) has o* depending on the
      formula for some maps, and its HP verdict disagrees with SAT on some formulas: the copies are needed
HP is decided exactly by a forward search over lockstep pair states (run A keeps e, run B deletes it), with dead temps
dropped, ending in a[obs] = o* and b[obs] != o*. o* is one direct run.
Plants (--self-test): 'output-on-X' (a deleted gate passes the token, so unsatisfiable formulas answer yes: P2 red);
'no-Z' (the second gate reads Y directly, without the normalizing copy: P1 or P2 red).
Scope: tested-not-proven (the proof is in CAUSE-NOTE.md; this catches errors on small formulas).

  python3 -I hp_hardness_check.py [--self-test]
"""
import itertools, random, sys

PLANT = None

def all_maps():
    pts = list(itertools.product((0, 1), repeat=2))
    for outs in itertools.product(pts, repeat=4):
        yield dict(zip(pts, outs))

def affine2(g):
    return all(g[(p, q)] ^ g[(0, 0)] ^ g[(p, 0)] ^ g[(0, q)] == 0 for p in (0, 1) for q in (0, 1))

def and_type_coord(f):
    for j in (0, 1):
        g = {x: f[x][j] for x in f}
        if not affine2(g):
            return j, g
    return None

def at(j, vj, vo):
    x = [0, 0]; x[j] = vj; x[1 - j] = vo; return tuple(x)

def constants(g, j):
    o = 1 - j
    act = next(v for v in (0, 1) if g[at(j, v, 0)] != g[at(j, v, 1)])
    r = g[at(j, 1 - act, 0)]
    assert g[at(j, 1 - act, 1)] == r
    nu = next(v for v in (0, 1) if g[at(j, act, v)] == r)
    return act, r, nu

def build(f, cnf, n, normalize=True):
    j, g = and_type_coord(f); o = 1 - j
    act, r, nu = constants(g, j)
    cells = {}
    def cell(name, init):
        cells[name] = len(cells); inits.append(init); return cells[name]
    inits = []
    for i in range(n):
        cell(f'x{i}', 0)
    cell('T0', 0)
    for C in range(1, len(cnf) + 1):
        cell(f'T{C}', act)
    copy = lambda s: (s[0], s[0])
    ncopy = lambda s: (s[0], 1 - s[0])
    steps = [(f'set{i}', (cells[f'x{i}'],), lambda s: (1,)) for i in range(n)]
    steps.append(('e', (cells['T0'],), lambda s: (1,)))
    kept_T = 1                       # the value T_{C-1} holds in the kept run
    for C, clause in enumerate(cnf, start=1):
        for t, lit in enumerate(clause):
            var, pos = abs(lit) - 1, lit > 0
            X = cell(f'X{C}.{t}', 0); Y = cell(f'Y{C}.{t}', 1 - act); Z = cell(f'Z{C}.{t}', 0)
            src = cells[f'T{C - 1}']
            steps.append((f'cx{C}.{t}', (src, X), copy if (not normalize or kept_T == nu) else ncopy))
            steps.append((f'cy{C}.{t}', (cells[f'x{var}'], Y), ncopy if ((act == 1) != pos) else copy))
            fp = [None, None]
            if PLANT == 'output-on-X':
                fp[j], fp[o] = X, Y
            else:
                fp[j], fp[o] = Y, X
            steps.append((f'g{C}.{t}', tuple(fp), lambda s: f[tuple(s)]))
            carrier = (X if PLANT == 'output-on-X' else Y)
            if normalize and PLANT != 'no-Z':
                steps.append((f'cz{C}.{t}', (Y, Z), copy if r == nu else ncopy))
                carrier = Z
            fp2 = [None, None]; fp2[j] = cells[f'T{C}']; fp2[o] = carrier
            steps.append((f'k{C}.{t}', tuple(fp2), lambda s: f[tuple(s)]))
        kept_T = r
    return cells, tuple(inits), steps, r

def apply(step, s):
    _, fp, fn = step
    out = list(s)
    for c, v in zip(fp, fn(tuple(s[c] for c in fp))):
        out[c] = v
    return tuple(out)

def run(steps, s0):
    s = s0
    for st in steps:
        s = apply(st, s)
    return s

def decide_hp(s0, steps, obs, ostar):
    last = {}
    for i, st in enumerate(steps):
        for c in st[1]:
            last[c] = i
    last[obs] = len(steps)
    fr = {(s0, s0)}; peak = 1
    for i, st in enumerate(steps):
        nxt = set()
        for a, b in fr:
            if st[0] == 'e':
                nxt.add((apply(st, a), b))
            else:
                nxt.add((a, b)); nxt.add((apply(st, a), apply(st, b)))
        dead = [c for c, l in last.items() if l == i]
        if dead:
            def kill(s):
                s = list(s)
                for c in dead:
                    s[c] = 0
                return tuple(s)
            nxt = {(kill(a), kill(b)) for a, b in nxt}
        fr = nxt; peak = max(peak, len(fr))
    return any(a[obs] == ostar and b[obs] != ostar for a, b in fr), peak

def sat(cnf, n):
    return any(all(any((asg[abs(l) - 1] == 1) == (l > 0) for l in cl) for cl in cnf)
               for asg in itertools.product((0, 1), repeat=n))

def main(verbose=True):
    rng = random.Random(113001)
    maps = [f for f in all_maps() if and_type_coord(f)]
    p1 = p2 = 0; tally = {True: 0, False: 0}; peak = 0
    raw_ostar_varies = 0; raw_hp_wrong = 0
    for f in maps:
        ostars_raw = set()
        for _ in range(6):
            n = rng.choice((2, 3)); m = rng.choice((2, 3, 4))
            cnf = [[rng.choice((1, -1)) * rng.randrange(1, n + 1) for _ in range(rng.choice((1, 2, 3)))]
                   for _ in range(m)]
            s = sat(cnf, n); tally[s] += 1
            cells, s0, steps, r = build(f, cnf, n)
            obs = cells[f'T{m}']; ostar = run(steps, s0)[obs]
            p1 += (ostar != r)
            hp, pk = decide_hp(s0, steps, obs, ostar); peak = max(peak, pk)
            p2 += (hp != s)
            c2, t0, st2, _ = build(f, cnf, n, normalize=False)
            o2 = run(st2, t0)[c2[f'T{m}']]; ostars_raw.add(o2)
            raw_hp_wrong += (decide_hp(t0, st2, c2[f'T{m}'], o2)[0] != s)
        raw_ostar_varies += (len(ostars_raw) > 1)
    if verbose:
        print(f"maps {len(maps)}; CNFs {sum(tally.values())} (sat {tally[True]}, unsat {tally[False]}); largest frontier {peak}")
        print(f"P1 instances with o* != r: {p1}")
        print(f"P2 instances with HP != SAT: {p2}")
        print(f"P3 (reported) without the copies: maps whose o* varies with the formula {raw_ostar_varies}, "
              f"formulas with HP != SAT {raw_hp_wrong}")
    if min(tally.values()) == 0:
        print("sampler blind"); return 2, p1, p2
    return (1 if (p1 or p2) else 0), p1, p2

if __name__ == '__main__':
    rc, _, _ = main()
    if '--self-test' in sys.argv and rc == 0:
        for name in ('output-on-X', 'no-Z'):
            PLANT = name; prc, p1, p2 = main(verbose=False); PLANT = None
            print(f"plant {name}: {'RED' if prc == 1 else 'GREEN (missed)'} (P1 {p1}, P2 {p2})")
            if prc != 1:
                rc = 1
        print('self-test:', 'PASS' if rc == 0 else 'FAIL')
    sys.exit(rc)
