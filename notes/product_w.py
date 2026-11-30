"""Plan step 3.3 pre-check: does criterion W survive the two-run product?

"Is step e an actual cause (some contingency G makes the verdict true)" runs two copies of the history in lockstep:
copy 1 deletes G, copy 2 deletes G and e. Every label other than e is kept or skipped in both copies together, so it
acts on the doubled state as the product step f x f on footprint S u S' (2k cells). This counts, over all 256 Boolean
two-cell maps f, how many have W(f x f), and for maps that fail it measures whether the regression width grows with the
history length on random product histories (growth would mean the closure algorithm does not carry over).
Scope: tested-not-proven (exhaustive over the 256 maps for the count; random histories for the growth).
Usage: python3 -I product_w.py [--self-test]
"""
import itertools, random, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import w_note_check as wc

def prod(f):
    pts = wc.states(4, 2)
    return {x: f[(x[0], x[1])] + f[(x[2], x[3])] for x in pts}

def count(plant=False):
    pts4 = wc.states(4, 2); nW = 0; fails = []
    for f in wc.all_maps(2, 2):
        g = prod(f)
        if plant:   # plant: test W of f itself padded with identity on the copy, which is always W by Lemma K
            g = {x: f[(x[0], x[1])] + (x[2], x[3]) for x in pts4}
        if wc.W_holds(g, 4, pts4, 2):
            nW += 1
        else:
            fails.append(f)
    return nW, fails

def width_growth(f, N, lengths, rng, trials=30):
    """random histories of product steps (f on cells (i,j) of both copies) on 2N cells; regress a width-2 target
    (one cell of each copy) with narrowest covers; return max width per length"""
    out = {}
    pts4 = wc.states(4, 2); g = prod(f)
    for n in lengths:
        wmax = 0
        for _ in range(trials):
            R = {((0, 1), (N, 0))}
            for _ in range(n):
                i, j = rng.sample(range(N), 2)
                st = ((i, j, N + i, N + j), g)
                R, wd = wc.regress_rel(st, R, set(pts4))
                wmax = max(wmax, wd)
                if len(R) > 4000:
                    break
            out[n] = max(out.get(n, 0), wmax)
    return out

if __name__ == '__main__':
    if '--self-test' in sys.argv:
        nW, _ = count(plant=True)
        print("self-test: padded maps W", nW, "of 256 (must be 256, unlike the product)")
        nWp, _ = count()
        sys.exit(0 if nW == 256 and nWp < 256 else 1)
    nW, fails = count()
    print(f"W(f x f) holds for {nW} of 256 Boolean two-cell maps; fails for {len(fails)}")
    def unary(f):   # every output coordinate depends on at most one input coordinate
        flip = lambda x, i: tuple(1 - x[t] if t == i else x[t] for t in range(2))
        return all(sum(any(f[x][j] != f[flip(x, i)][j] for x in f) for i in range(2)) <= 1 for j in range(2))
    failset = {tuple(sorted(f.items())) for f in fails}
    match = all(unary(f) == (tuple(sorted(f.items())) not in failset) for f in wc.all_maps(2, 2))
    print("W(f x f) iff every output coordinate of f depends on at most one input:", match)
    rng = random.Random(3)
    for f in fails[:3]:
        name = {''.join(map(str, x)): ''.join(map(str, y)) for x, y in sorted(f.items())}
        print(" fails:", name, "max width by history length:", width_growth(f, 5, [2, 4, 8, 12], rng))
    sys.exit(0)
