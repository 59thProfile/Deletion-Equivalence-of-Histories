# Independent re-derivation of the finite counts quoted in the paper.
# Written from the definitions in the paper; imports nothing from the spike directories.
import itertools, sys, json

def C1(points_in_Q, d, k):
    """1-certificate complexity of Q (a set of points of D^k): max over x in Q of the
    smallest number of coordinates of x that, when fixed, force Q."""
    Q = set(points_in_Q)
    allp = list(itertools.product(range(d), repeat=k))
    best = 0
    for x in Q:
        m = None
        for r in range(k + 1):
            for T in itertools.combinations(range(k), r):
                if all(z in Q for z in allp if all(z[i] == x[i] for i in T)):
                    m = r; break
            if m is not None: break
        best = max(best, m)
    return best

def Qset(f, A, alpha, d, k):
    return [x for x in itertools.product(range(d), repeat=k)
            if all(x[a] == al for a, al in zip(A, alpha)) or all(f(x)[a] == al for a, al in zip(A, alpha))]

def coord_W1(g, a, d, k):
    """W at A={a} for a coordinate function g (output of cell a)."""
    f = lambda x: {a: g[x]}
    for v in range(d):
        Q = [x for x in itertools.product(range(d), repeat=k) if x[a] == v or g[x] == v]
        if C1(Q, d, k) > 1: return False
    return True

def and_witness(g, a, d, k):
    pts = list(itertools.product(range(d), repeat=k))
    for x in pts:
        v = g[x]
        if x[a] == v: continue
        for p, q in itertools.permutations(range(k), 2):
            if p > q: continue
            for pp in range(d):
                if pp == x[p]: continue
                for qq in range(d):
                    if qq == x[q]: continue
                    xs = []
                    for (sp, sq) in [(1, 0), (0, 1), (1, 1)]:
                        y = list(x)
                        if sp: y[p] = pp
                        if sq: y[q] = qq
                        xs.append(tuple(y))
                    if all(g[y] != v and y[a] != v for y in xs):
                        return (x, p, q, pp, qq, v)
    return None

def all_coord_fns(d, k):
    pts = list(itertools.product(range(d), repeat=k))
    for vals in itertools.product(range(d), repeat=len(pts)):
        yield dict(zip(pts, vals))

out = {}
# (k,d) = (2,2): every map passes W
pts22 = list(itertools.product(range(2), repeat=2))
w1_22 = [coord_W1(g, 0, 2, 2) for g in all_coord_fns(2, 2)]
out['B2_coord_W1'] = f"{sum(w1_22)}/{len(w1_22)}"   # expect 16/16, hence 256/256 maps

# Boolean 3-cell coordinate functions at |A|=1 (output cell 0)
fns3 = list(all_coord_fns(2, 3))
w1_3 = [coord_W1(g, 0, 2, 3) for g in fns3]
out['B3_coord_W1'] = f"{sum(w1_3)}/{len(fns3)}"   # expect 100/256
nonW = [g for g, ok in zip(fns3, w1_3) if not ok]
noAW = [g for g in nonW if and_witness(g, 0, 2, 3) is None]
out['B3_nonW_noANDwitness'] = f"{len(noAW)}/{len(nonW)}"   # expect 44/156
# sanity: an AND witness implies failure of W at |A|=1
out['B3_ANDwitness_and_W1_both'] = sum(1 for g, ok in zip(fns3, w1_3) if ok and and_witness(g, 0, 2, 3) is not None)

# Full Boolean 3-cell maps passing W (|A|=1 and |A|=2). Coordinate function for output cell a is a
# function of all 3 inputs; build per-position W1 lists, then pair tables.
pts3 = list(itertools.product(range(2), repeat=3))
W1pos = {a: [g for g in fns3 if coord_W1(g, a, 2, 3)] for a in range(3)}
def pair_ok(ga, gb, a, b):
    for al in itertools.product(range(2), repeat=2):
        Q = [x for x in pts3 if (x[a], x[b]) == al or (ga[x], gb[x]) == al]
        if C1(Q, 2, 3) > 2: return False
    return True
idx = {a: list(range(len(W1pos[a]))) for a in range(3)}
pt = {}
for (a, b) in [(0, 1), (0, 2), (1, 2)]:
    pt[(a, b)] = [[pair_ok(W1pos[a][i], W1pos[b][j], a, b) for j in idx[b]] for i in idx[a]]
cnt = 0
for i in idx[0]:
    r01 = pt[(0, 1)][i]; r02 = pt[(0, 2)][i]
    for j in idx[1]:
        if not r01[j]: continue
        r12 = pt[(1, 2)][j]
        for l in idx[2]:
            if r02[l] and r12[l]: cnt += 1
out['B3_maps_W'] = f"{cnt}/{256**3}"   # expect 218804/16777216

# Domain 3, k=2
fns_d3 = list(all_coord_fns(3, 2))
w1_d3 = [coord_W1(g, 0, 3, 2) for g in fns_d3]
nW = sum(w1_d3)
out['D3_coord_W1'] = f"{nW}/{len(fns_d3)}"   # expect 339/19683
out['D3_maps_W'] = nW * nW                     # by symmetry of positions; expect 114921
nonWd3 = [g for g, ok in zip(fns_d3, w1_d3) if not ok]
out['D3_nonW_noANDwitness'] = f"{sum(1 for g in nonWd3 if and_witness(g, 0, 3, 2) is None)}/{len(nonWd3)}"  # expect 474/19344

# Schaefer classes of graph relations of Boolean 2-cell maps
def closed(R, op):
    return all(tuple(op(*c) for c in zip(*t)) in R for t in itertools.product(R, repeat=3))
none = 0
for vals in itertools.product(pts22, repeat=4):
    f = dict(zip(pts22, vals))
    R = {x + f[x] for x in pts22}
    zero = (0, 0, 0, 0) in R; one = (1, 1, 1, 1) in R
    horn = closed(R, lambda a, b, c: a & b)
    dual = closed(R, lambda a, b, c: a | b)
    bij = closed(R, lambda a, b, c: (a & b) | (b & c) | (a & c))
    aff = closed(R, lambda a, b, c: a ^ b ^ c)
    if not (zero or one or horn or dual or bij or aff): none += 1
out['B2_maps_in_no_Schaefer_class'] = f"{none}/256"   # expect 108/256

# Width of the bad-swap set B for overlapping Boolean 2-cell steps: y on (0,1), z on (1,2)
maps2 = [dict(zip(pts22, vals)) for vals in itertools.product(pts22, repeat=4)]
hist = {}
for y in maps2:
    for z in maps2:
        B = []
        for s in pts3:
            def ap(m, cells, st):
                st = list(st); o = m[(st[cells[0]], st[cells[1]])]
                st[cells[0]], st[cells[1]] = o; return tuple(st)
            if ap(z, (1, 2), ap(y, (0, 1), s)) != ap(y, (0, 1), ap(z, (1, 2), s)): B.append(s)
        c = C1(B, 2, 3) if B else 0
        hist[c] = hist.get(c, 0) + 1
out['B_width_hist'] = dict(sorted(hist.items()))   # expect {0:11616,1:29216,2:21632,3:3072}

print(json.dumps(out, indent=1))
