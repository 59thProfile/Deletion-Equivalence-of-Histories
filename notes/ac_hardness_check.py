"""Actual cause by deletion is NP-complete for Boolean two-cell steps (CAUSE-NOTE.md, Theorem 2).

The question AC(H, e, obs): is there a set G of labels, e not in G, with obs(run(H minus G)) != obs(run(H minus G
minus e))?  (The paper's "verdict" V(H, e, G) of plan step 3.1, existentially quantified.)  Deletion-equivalence for
the same steps is in P (Lemma K), so this separates the two questions.

The reduction (from CNF satisfiability), for ANY Boolean two-cell map f that is not affine over GF(2), plus unary
helper maps (one-cell constants, copies b := a, negated copies b := not a):
  cells: x_1..x_n (0), T_0 (0), T_1..T_m (initial value chosen below), and two fresh temps X, Y per literal gadget
  1. for each variable: x_i := 1                                    (kept = true)
  2. e: T_0 := 1                                                    (the candidate cause)
  3. for each clause C = 1..m, for each literal l of C, a gadget:
       X := T_{C-1};  Y := l (copy or negated copy so that Y is f's "active" value exactly when l is true);
       f on (X, Y) placed so that its AND-type output lands in Y, with X as the other input;
       f on (T_C, Y) placed so that its AND-type output lands in T_C, with T_C's initial value active.
  obs = T_m.
f is non-affine, so some output coordinate g = f_j is an AND-type function of both inputs: g(p, q) passes a
difference in p iff q is at its active value. The two lockstep runs (with and without e) differ at T_0 only, every
difference later is carried from T_0 through gates whose literal is true, and a gate whose step is deleted leaves its
output cell holding a literal copy (never different between the runs).
Claim H1: AC holds iff the CNF is satisfiable, for every non-affine f (exhaustive over those maps, random small CNFs).
AC is decided exactly by a forward search over the pair states reachable by lockstep deletions (dead temps dropped).
Plant 'output-on-X' puts the gate's output on X instead of Y: deleting the gate then passes the token freely, so
unsatisfiable formulas must answer yes and the check must go red.
Scope: tested-not-proven (the proof is in CAUSE-NOTE.md; this catches errors on small formulas).

  python3 -I ac_hardness_check.py [--self-test]
"""
import itertools, random, sys

PLANT = None

def all_maps():
    pts = list(itertools.product((0, 1), repeat=2))
    for outs in itertools.product(pts, repeat=4):
        yield dict(zip(pts, outs))

def affine2(g):
    """g: dict (p,q) -> bit; affine over GF(2) iff g(p,q) = a p + b q + c"""
    return all(g[(p, q)] ^ g[(0, 0)] ^ g[(p, 0)] ^ g[(0, q)] == 0 for p in (0, 1) for q in (0, 1))

def and_type_coord(f):
    for j in (0, 1):
        g = {x: f[x][j] for x in f}
        if not affine2(g):
            return j, g
    return None

def active(g, pos):
    """the value of the OTHER input at which g passes a difference in input `pos`"""
    for v in (0, 1):
        def val(p):
            x = [0, 0]; x[pos] = p; x[1 - pos] = v; return g[tuple(x)]
        if val(0) != val(1):
            return v
    raise ValueError

def build(f, cnf, n):
    """returns (cells, s0, steps) where steps = list of (label, kind, footprint, fn) in history order"""
    j, g = and_type_coord(f)
    o = 1 - j            # the other footprint position: the token input
    cells = {}
    def cell(name, init=0):
        cells[name] = (len(cells), init)
        return cells[name][0]
    for i in range(n):
        cell(f'x{i}')
    cell('T0')
    act_tok = active(g, o)   # value the output-position input must hold so a difference at position o passes
    for C in range(1, len(cnf) + 1):
        cell(f'T{C}', act_tok)
    steps = []
    for i in range(n):
        steps.append((f'set{i}', 'const', (cells[f'x{i}'][0],), lambda s: (1,)))
    steps.append(('e', 'const', (cells['T0'][0],), lambda s: (1,)))
    for C, clause in enumerate(cnf, start=1):
        for t, lit in enumerate(clause):
            var, pos = abs(lit) - 1, lit > 0
            X = cell(f'X{C}.{t}', 0)
            Y = cell(f'Y{C}.{t}', 1 - act_tok)     # a deleted literal copy leaves Y inactive
            src = cells[f'T{C - 1}'][0]; xv = cells[f'x{var}'][0]
            steps.append((f'cx{C}.{t}', 'copy', (src, X), lambda s: (s[0], s[0])))
            # Y must equal act_tok exactly when the literal is true
            neg = (act_tok == 1) != pos
            steps.append((f'cy{C}.{t}', 'copy', (xv, Y),
                          (lambda s: (s[0], 1 - s[0])) if neg else (lambda s: (s[0], s[0]))))
            fp = [None, None]
            if PLANT == 'output-on-X':
                fp[j], fp[o] = X, Y
            else:
                fp[j], fp[o] = Y, X
            steps.append((f'g{C}.{t}', 'f', tuple(fp), lambda s: f[tuple(s)]))
            fp2 = [None, None]; fp2[j] = cells[f'T{C}'][0]; fp2[o] = (X if PLANT == 'output-on-X' else Y)
            steps.append((f'k{C}.{t}', 'f', tuple(fp2), lambda s: f[tuple(s)]))
    s0 = [0] * len(cells)
    for name, (idx, init) in cells.items():
        s0[idx] = init
    return cells, tuple(s0), steps

def apply(step, s):
    _, _, fp, fn = step
    out = list(s)
    vals = fn(tuple(s[c] for c in fp))
    for c, v in zip(fp, vals):
        out[c] = v
    return tuple(out)

def decide_ac(cells, s0, steps, obs_cell):
    # liveness: last step index touching each cell
    last = {}
    for i, st in enumerate(steps):
        for c in st[2]:
            last[c] = i
    last[obs_cell] = len(steps)
    frontier = {(s0, s0)}; peak = 1
    for i, st in enumerate(steps):
        nxt = set()
        for a, b in frontier:
            if st[0] == 'e':
                nxt.add((apply(st, a), b))          # e kept in run A, deleted in run B; never in G
            else:
                nxt.add((a, b))
                nxt.add((apply(st, a), apply(st, b)))
        dead = [c for c, l in last.items() if l == i]
        if dead:
            def kill(s):
                s = list(s)
                for c in dead:
                    s[c] = 0
                return tuple(s)
            nxt = {(kill(a), kill(b)) for a, b in nxt}
        frontier = nxt; peak = max(peak, len(frontier))
    return any(a[obs_cell] != b[obs_cell] for a, b in frontier), peak

def sat(cnf, n):
    return any(all(any((asg[abs(l) - 1] == 1) == (l > 0) for l in cl) for cl in cnf)
               for asg in itertools.product((0, 1), repeat=n))

def main():
    rng = random.Random(1129)
    maps = [f for f in all_maps() if and_type_coord(f)]
    bad = 0; tally = {True: 0, False: 0}; widest = 0
    for f in maps:
        for _ in range(6):
            n = rng.choice((2, 3)); m = rng.choice((2, 3, 4))
            cnf = [[rng.choice((1, -1)) * rng.randrange(1, n + 1) for _ in range(rng.choice((1, 2, 3)))]
                   for _ in range(m)]
            cells, s0, steps = build(f, cnf, n)
            ac, size = decide_ac(cells, s0, steps, cells[f'T{m}'][0])
            widest = max(widest, size)
            s = sat(cnf, n); tally[s] += 1
            if ac != s:
                bad += 1
    print(f"non-affine Boolean two-cell maps: {len(maps)} of 256; CNFs tested {sum(tally.values())} "
          f"(satisfiable {tally[True]}, unsatisfiable {tally[False]}); largest pair frontier {widest}")
    print("H1 mismatches (AC != SAT):", bad)
    if min(tally.values()) == 0:
        print("sampler blind"); return 2
    return 1 if bad else 0

if __name__ == '__main__':
    if '--self-test' in sys.argv:
        PLANT = 'output-on-X'
        rc = main()
        print("plant output-on-X must give mismatches: exit", rc)
        PLANT = None
        rc0 = main()
        sys.exit(0 if rc == 1 and rc0 == 0 else 1)
    sys.exit(main())
