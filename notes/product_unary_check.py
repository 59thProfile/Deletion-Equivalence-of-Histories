"""Which local maps keep criterion W under the two-run (lockstep) product?  Checks for CONGRUENCE.md section 4.

Conjecture U: W(f x f) holds iff f is unary (every output coordinate of f depends on at most one input coordinate).
  U1  (k, d) = (2, 2): exhaustive over all 256 maps (re-derives STEP-3.3-PRECHECK.md's 36, independently of
      product_w.py's enumeration order)
  U2  (k, d) = (2, 3): every unary map that this sample draws is W x W, and no non-unary W map is. W maps are drawn
      as pairs of the 339 coordinate functions that pass W at |A| = 1 (W-NOTE / paper Table counts), so the sample
      is of W maps, the only ones where the question is not trivially no.
  U3  (k, d) = (3, 2): the same on a sample of W maps built from the 100 coordinate functions passing at |A| = 1,
      filtered by full W.
  U4  unary maps are closed under products and are W (all unary (2,3) maps sampled, products checked).
Scope: tested-not-proven; U1 exhaustive, U2 to U4 samples (sizes printed).

  python3 -I product_unary_check.py              # exit 0 all hold, 1 a claim fails, 2 blind sample
  python3 -I product_unary_check.py --self-test  # plant 'unary-two-inputs' (count reading 2 inputs as unary) must
                                                 # turn U1 to U3 red
"""
import itertools, os, random, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import w_note_check as wc

PLANT = None

def prod(f, k, d):
    pts = wc.states(2 * k, d)
    return {x: f[x[:k]] + f[x[k:]] for x in pts}

def unary(f, k, d):
    lim = 2 if PLANT == 'unary-two-inputs' else 1
    for j in range(k):
        deps = 0
        for i in range(k):
            if any(f[x][j] != f[x[:i] + (t,) + x[i + 1:]][j] for x in f for t in range(d)):
                deps += 1
        if deps > lim:
            return False
    return True

def coord_fns_passing(k, d):
    """coordinate functions g: D^k -> D for output cell 0 that pass W at A = {0}"""
    pts = wc.states(k, d); out = []
    for vals in itertools.product(range(d), repeat=len(pts)):
        g = dict(zip(pts, vals))
        ok = True
        for v in range(d):
            Q = {x for x in pts if x[0] == v or g[x] == v}
            if any(wc.cert_width(x, Q, pts, list(range(k))) > 1 for x in Q):
                ok = False; break
        if ok:
            out.append(g)
    return out

def move(g, k, j):
    """coordinate function for output cell 0 re-aimed at output cell j (swap input positions 0 and j)"""
    def sw(x):
        x = list(x); x[0], x[j] = x[j], x[0]; return tuple(x)
    return {x: g[sw(x)] for x in g}

def build(coords, k):
    pts = list(coords[0].keys())
    return {x: tuple(coords[j][x] for j in range(k)) for x in pts}

def check(f, k, d):
    g = prod(f, k, d)
    return wc.W_holds(g, 2 * k, list(g.keys()), d) == unary(f, k, d)

def main():
    rng = random.Random(29)
    fails = {'U1': 0, 'U2': 0, 'U3': 0, 'U4': 0}; seen = {}
    # U1
    n = 0
    for f in wc.all_maps(2, 2):
        n += 1
        if not check(f, 2, 2):
            fails['U1'] += 1
    seen['U1 maps'] = n
    # U2
    cf = coord_fns_passing(2, 3)
    seen['(2,3) coordinate fns passing'] = len(cf)
    nu = nn = 0
    for _ in range(600):
        g0, g1 = rng.choice(cf), rng.choice(cf)
        f = build([g0, move(g1, 2, 1)], 2)
        if not wc.W_holds(f, 2, list(f.keys()), 3):
            continue
        u = unary(f, 2, 3); nu += u; nn += (not u)
        if not check(f, 2, 3):
            fails['U2'] += 1
    seen['U2 unary'] = nu; seen['U2 non-unary W'] = nn
    # U3
    cf3 = coord_fns_passing(3, 2)
    seen['(3,2) coordinate fns passing'] = len(cf3)
    nu = nn = 0
    for _ in range(400):
        f = build([rng.choice(cf3) if j == 0 else move(rng.choice(cf3), 3, j) for j in range(3)], 3)
        if not wc.W_holds(f, 3, list(f.keys()), 2):
            continue
        u = unary(f, 3, 2); nu += u; nn += (not u)
        if not check(f, 3, 2):
            fails['U3'] += 1
    seen['U3 unary'] = nu; seen['U3 non-unary W'] = nn
    # U4: random unary (2,3) maps; product W
    pts = wc.states(2, 3)
    for _ in range(40):
        src = [rng.randrange(2) for _ in range(2)]
        h = [[rng.randrange(3) for _ in range(3)] for _ in range(2)]
        f = {x: tuple(h[j][x[src[j]]] for j in range(2)) for x in pts}
        g = prod(f, 2, 3)
        if not wc.W_holds(g, 4, list(g.keys()), 3) or not wc.W_holds(f, 2, pts, 3):
            fails['U4'] += 1
    seen['U4 unary maps'] = 40
    print("seen:", seen)
    print("failures:", fails)
    if PLANT is None and min(seen['U2 unary'], seen['U2 non-unary W'], seen['U3 non-unary W']) == 0:
        print("sample blind"); return 2, fails
    return (1 if any(fails.values()) else 0), fails

if __name__ == '__main__':
    if '--self-test' in sys.argv:
        PLANT = 'unary-two-inputs'
        rc, fails = main()
        red = sorted(c for c, v in fails.items() if v)
        print("plant unary-two-inputs: red", red, "(expected U1, U2, U3)")
        PLANT = None
        rc0, _ = main()
        sys.exit(0 if rc == 1 and red == ['U1', 'U2', 'U3'] and rc0 == 0 else 1)
    sys.exit(main()[0])
