"""Theorem U (CONGRUENCE.md section 4): W(f x f) holds iff f is unary. Checks the explicit witness of the (=>) proof.

For f on k >= 2 cells whose output j = g depends on at least two inputs, the proof builds:
  v      a value such that the slice {x_j = u} on which g is not constant (u != v) contains a point with g = v,
         and so {x : x_j != v} holds points with g = v and with g != v;
  x      a point of that slice with g(x) = v (so x_j = u != v);
  w, y   a point y with g(y) = w that has no width-<=1 local cylinder inside g^{-1}(w);
  A = {X_j, Y_j} (cell j of each copy), alpha = (v, w).
Then (x, y) is in Q_{f x f, A, alpha} and every product cylinder inside Q through (x, y) fixes at least 3 cells, so
W fails at |A| = 2.
  V1  exhaustive at (k, d) = (2, 2): every non-unary map gets a witness, and brute force confirms it (no cylinder of
      width <= 2 through the point lies inside Q); every unary map is W in the product (the (<=) direction)
  V2  sampled at (2, 3), (3, 2), (2, 4) and (3, 3): every sampled non-unary map gets a witness, and brute force confirms it
  V3  the witness point needs width exactly 3 or more (the minimal certificate width is reported)
Plants (--self-test): 'v-is-u' (v taken equal to the slice value u, breaking x_j != v) and 'y-any' (y any point of a
class, possibly with a width-1 certificate) must each produce unconfirmed witnesses.
Scope: tested-not-proven for the finite claims; the proof is in CONGRUENCE.md.

  python3 -I u_witness_check.py [--self-test]
"""
import itertools, random, sys

PLANT = None

def maps_iter(k, d):
    pts = list(itertools.product(range(d), repeat=k))
    for outs in itertools.product(pts, repeat=len(pts)):
        yield dict(zip(pts, outs))

def rand_map(rng, k, d):
    pts = list(itertools.product(range(d), repeat=k))
    return {x: tuple(rng.randrange(d) for _ in range(k)) for x in pts}

def deps(f, j, k, d):
    pts = list(f)
    return [i for i in range(k) if any(f[x][j] != f[x[:i] + (b,) + x[i + 1:]][j] for x in pts for b in range(d))]

def has_cyl_inside(pt, S, k, d, maxw, pts):
    for w in range(maxw + 1):
        for C in itertools.combinations(range(k), w):
            if all(z in S for z in pts if all(z[c] == pt[c] for c in C)):
                return True
    return False

def witness(f, k, d):
    pts = list(f)
    for j in range(k):
        if len(deps(f, j, k, d)) < 2:
            continue
        g = {x: f[x][j] for x in pts}
        cand = None
        for u in range(d):
            vals = {g[x] for x in pts if x[j] == u}
            if len(vals) > 1:
                vs = sorted(vals - {u}) if PLANT != 'v-is-u' else ([u] if u in vals else sorted(vals))
                v = vs[0]
                x = next(z for z in pts if z[j] == u and g[z] == v)
                cand = (v, x); break
        assert cand, 'g depends on two inputs but is constant on every slice'
        v, x = cand
        for wv in range(d):
            cls = {z for z in pts if g[z] == wv}
            for y in sorted(cls):
                if PLANT == 'y-any' or not has_cyl_inside(y, cls, k, d, 1, pts):
                    return j, v, x, wv, y
    return None

def min_cert_width(F, K, d, A, al, pt):
    pts = list(F)
    Q = {z for z in pts if all(z[a] == b for a, b in zip(A, al)) or all(F[z][a] == b for a, b in zip(A, al))}
    if pt not in Q:
        return None
    for w in range(K + 1):
        for C in itertools.combinations(range(K), w):
            if all(z in Q for z in pts if all(z[c] == pt[c] for c in C)):
                return w
    return K

def product(f, k, d):
    pts = list(f)
    return {x + y: f[x] + f[y] for x in pts for y in pts}

def is_W(F, K, d):
    pts = list(F)
    for r in range(1, K):
        for A in itertools.combinations(range(K), r):
            for al in itertools.product(range(d), repeat=r):
                Q = {z for z in pts if all(z[a] == b for a, b in zip(A, al)) or all(F[z][a] == b for a, b in zip(A, al))}
                if any(not has_cyl_inside(z, Q, K, d, r, pts) for z in Q):
                    return False
    return True

def check_map(f, k, d):
    """returns (unary, confirmed, width)"""
    if all(len(deps(f, j, k, d)) <= 1 for j in range(k)):
        return True, None, None
    wt = witness(f, k, d)
    if wt is None:
        return False, False, None
    j, v, x, wv, y = wt
    F = product(f, k, d)
    mw = min_cert_width(F, 2 * k, d, (j, k + j), (v, wv), x + y)
    return False, (mw is not None and mw >= 3), mw

def main(verbose=True):
    bad = 0; widths = {}
    # V1
    n_un = n_non = 0; un_bad = 0
    for f in maps_iter(2, 2):
        un, ok, mw = check_map(f, 2, 2)
        if un:
            n_un += 1
            if PLANT is None and not is_W(product(f, 2, 2), 4, 2):
                un_bad += 1
        else:
            n_non += 1; bad += (not ok); widths[mw] = widths.get(mw, 0) + 1
    if verbose:
        print(f"V1 (2,2): {n_non} non-unary, witnesses unconfirmed {bad}; {n_un} unary, not W in product {un_bad}")
    bad += un_bad
    rng = random.Random(113003)
    for (k, d, n) in ((2, 3, 400), (3, 2, 150), (2, 4, 150), (3, 3, 40)):
        b = cnt = 0
        while cnt < n:
            f = rand_map(rng, k, d)
            un, ok, mw = check_map(f, k, d)
            if un:
                continue
            cnt += 1; b += (not ok); widths[mw] = widths.get(mw, 0) + 1
        bad += b
        if verbose:
            print(f"V2 ({k},{d}): {cnt} sampled non-unary maps, witnesses unconfirmed {b}")
    if verbose:
        print("V3 minimal certificate width of the witness point:", dict(sorted((str(a), c) for a, c in widths.items())))
    return (1 if bad else 0), bad

if __name__ == '__main__':
    rc, _ = main()
    if '--self-test' in sys.argv and rc == 0:
        for name in ('v-is-u', 'y-any'):
            PLANT = name; prc, b = main(verbose=False); PLANT = None
            print(f"plant {name}: {'RED' if prc == 1 else 'GREEN (missed)'} ({b} unconfirmed)")
            rc |= 0 if prc == 1 else 1
        print('self-test:', 'PASS' if rc == 0 else 'FAIL')
    sys.exit(rc)
