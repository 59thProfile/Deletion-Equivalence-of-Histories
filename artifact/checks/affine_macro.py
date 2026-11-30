# Own check of the referee's affine AND-face gadget (finding F1), single map A.
# A(x0,x1,x2) = (0, x0^x2^1, x0^x1^x2^1), GF(2)-affine, writes all three cells.
# Word on 5 cells: A on (2,3,4); "if c1=1 then c4:=0"; A on (4,0,3). Target [c0=0].
# Claimed AND face: x=(1,1,0,0,0), p=1, q=2 (off values = flipped).
import itertools, random, sys, importlib.util
spec = importlib.util.spec_from_file_location('algo', __file__.replace('affine_macro.py', 'algo.py'))
algo = importlib.util.module_from_spec(spec); spec.loader.exec_module(algo)

A = {x: (0, x[0] ^ x[2] ^ 1, x[0] ^ x[1] ^ x[2] ^ 1) for x in itertools.product(range(2), repeat=3)}
# affine check: A(x) = Mx + c over GF(2)
M = [[0, 0, 0], [1, 0, 1], [1, 1, 1]]; c = [0, 1, 1]
assert all(A[x] == tuple((sum(M[i][j] & x[j] for j in range(3)) + c[i]) % 2 for i in range(3)) for x in A)
coords_write = [i for i in range(3) if any(A[x][i] != x[i] for x in A)]
# AND witness per coordinate (output position i), Boolean 3-cell
aw = [algo.find_and_witness(A, i, 2, 3) for i in range(3)]

def word(base):
    return [((base + 2, base + 3, base + 4), A), ((base + 1, base + 4), algo.cset(2, 1, 0)), ((base + 4, base + 0, base + 3), A)]

def reach(s, w, a, v):
    for r in range(len(w) + 1):
        for K in itertools.combinations(range(len(w)), r):
            t = s
            for i in K: t = algo.apply(w[i], t)
            if t[a] == v: return True
    return False

x = (1, 1, 0, 0, 0); p, q, a, v = 1, 2, 0, 0
corners = {}
for sp, sq in itertools.product((0, 1), repeat=2):
    y = list(x)
    if sp: y[p] ^= 1
    if sq: y[q] ^= 1
    corners[(sp, sq)] = reach(tuple(y), word(0), a, v)
print('affine ok; coordinates written:', coords_write, '; AND witness per coordinate:', [w is not None for w in aw])
print('P_omega at corners (flip p, flip q) -> in P:', corners)   # expect only (0,0) True

def build(cnf, nv, reverse=False):
    s0 = [0] * nv; bases = []
    for _ in cnf:
        bases.append(len(s0)); init = list(x); init[p] ^= 1; init[q] ^= 1; s0 += init
    w = len(s0); s0.append(0)
    steps = {}; H = []
    def add(st): l = len(steps); steps[l] = st; H.append(l)
    for i in range(nv): add(((i,), algo.set1(2, 1)))
    for j, cl in enumerate(cnf):
        for (i, pos) in cl: add(((i, bases[j] + p), algo.cset(2, 1 if pos else 0, x[p])))
    for j in range(len(cnf)):
        if j == 0: add(((bases[0] + q,), algo.set1(2, x[q])))
        else: add(((bases[j - 1] + a, bases[j] + q), algo.cset(2, v, x[q])))
        wd = word(bases[j]); wd = wd[::-1] if reverse else wd
        for st in wd: add(st)
    Y = len(steps); add(((bases[-1] + a, w), algo.cset(2, v, 1)))
    Z = len(steps); add(((w,), algo.set1(2, 0)))
    return H, H[:-2] + [Z, Y], steps, tuple(s0)

rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 11)
for plant in (False, True):
    ok = bad = uns = 0
    for _ in range(30):
        nv = rng.randint(1, 2); m = rng.randint(1, 2)
        cnf = [[(rng.randrange(nv), rng.random() < 0.5) for _ in range(rng.randint(1, 2))] for _ in range(m)]
        H1, H2, steps, s0 = build(cnf, nv, plant)
        s = algo.sat(cnf, nv); uns += (not s)
        e = algo.equiv_brute(H1, H2, steps, s0)
        ok += (e == (not s)); bad += (e != (not s))
    print('reduction', 'PLANT reversed word' if plant else '', 'correct', ok, 'wrong', bad, 'unsat', uns)
for cnf, nv in [([[(0, True)], [(0, False)]], 1), ([[(0, True), (1, True)], [(0, False)], [(1, False)]], 2)]:
    H1, H2, steps, s0 = build(cnf, nv)
    print('UNSAT instance', cnf, 'equivalent:', algo.equiv_brute(H1, H2, steps, s0))
