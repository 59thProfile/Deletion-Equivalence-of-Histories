# Own re-run (referee finding F6) of the span-dimension measurement behind the remark after the affine theorem.
# U_i = U_{i+1} + U_{i+1} o sigma_i over GF(2), functions {0,1}^N -> GF(2) stored as truth tables.
# Word: n = 4N random placements of a single 3-cell map on random ordered triples; target = AND of 3 random cells.
# Written independently of the working notes' span.py / e_scale.py (same experimental design, new code).
import sys, random, numpy as np
from math import comb

def rref_rows(M):
    """Return a basis (rows) of the GF(2) row space of boolean matrix M."""
    M = M.copy(); r = 0; rows, cols = M.shape
    for c in range(cols):
        if r == rows: break
        piv = np.nonzero(M[r:, c])[0]
        if piv.size == 0: continue
        p = r + piv[0]
        if p != r: M[[r, p]] = M[[p, r]]
        hit = np.nonzero(M[:, c])[0]; hit = hit[hit != r]
        if hit.size: M[hit] ^= M[r]
        r += 1
    return M[:r]

def step_index(N, cells, f):
    idx = np.empty(2 ** N, dtype=np.int64)
    for s in range(2 ** N):
        bits = [(s >> c) & 1 for c in range(N)]
        y = f(tuple(bits[c] for c in cells))
        for c, v in zip(cells, y): bits[c] = v
        idx[s] = sum(b << c for c, b in enumerate(bits))
    return idx

MAPS = {
    'a&(b^c)': lambda x: (x[0] & (x[1] ^ x[2]), x[1], x[2]),
    'affine a^b^c^1': lambda x: (x[0] ^ x[1] ^ x[2] ^ 1, x[1], x[2]),
}

def run(N, kind, seed):
    rng = random.Random(seed)
    f = MAPS[kind]; n = 4 * N
    word = [tuple(rng.sample(range(N), 3)) for _ in range(n)]
    tgt = rng.sample(range(N), 3)
    states = np.arange(2 ** N)
    phi = np.ones(2 ** N, dtype=bool)
    for c in tgt: phi &= ((states >> c) & 1).astype(bool)
    U = phi[None, :]
    for cells in reversed(word):
        idx = step_index(N, cells, f)
        U = rref_rows(np.vstack([U, U[:, idx]]))
    return U.shape[0]

if __name__ == '__main__':
    Ns = [int(a) for a in sys.argv[1:]] or [6, 8, 10]
    for N in Ns:
        for kind in MAPS:
            dims = [run(N, kind, seed) for seed in range(3)]
            print(f'N={N} kind={kind} dims(seeds 0-2)={dims} 2^(N-3)={2 ** (N - 3)} '
                  f'sum_(i<=3) C(N,i)={sum(comb(N, i) for i in range(4))} 2^N={2 ** N}', flush=True)
