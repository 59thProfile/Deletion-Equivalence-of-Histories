# F9: does the prefix-indexed independence I_s of deletion-equivalence satisfy the axioms of
# Sassone-Nielsen-Winskel generalized trace languages (MFCS'93, Def. 3.1)?
#   I_s(a,b)  iff  a != b, a,b not in s, and sigma_a sigma_b = sigma_b sigma_a on CFS(s),
#   CFS(s) = { run(s,K,s0) : K subset of labels(s) }.
# Consistency (s ~ s' => I_s = I_s') is proved in the paper; coherence (i), (ii) are tested here by brute force.
import itertools, random, sys
rng = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 3)

def rand_step(N, k):
    cells = tuple(rng.sample(range(N), k))
    table = {x: tuple(rng.randrange(2) for _ in range(k)) for x in itertools.product(range(2), repeat=k)}
    return cells, table

def ap(st, s):
    cells, t = st; y = t[tuple(s[c] for c in cells)]; s = list(s)
    for c, v in zip(cells, y): s[c] = v
    return tuple(s)

def cfs(word, steps, s0):
    S = {s0}
    for l in word: S = S | {ap(steps[l], x) for x in S}
    return S

def I(word, a, b, steps, s0):
    if a == b or a in word or b in word: return False
    return all(ap(steps[a], ap(steps[b], x)) == ap(steps[b], ap(steps[a], x)) for x in cfs(word, steps, s0))

fail_i = fail_ii = tested_i = tested_ii = 0; ex = None
for trial in range(3000):
    N = rng.randint(2, 4); L = rng.randint(3, 5)
    steps = {l: rand_step(N, rng.randint(1, min(2, N))) for l in range(L)}
    s0 = tuple(rng.randrange(2) for _ in range(N))
    for r in range(0, L - 2):
        for s in itertools.permutations(range(L), r):
            rest = [l for l in range(L) if l not in s]
            for a, b, c in itertools.permutations(rest, 3):
                s = list(s)
                # (i) a I_s b and a I_{sb} c and c I_{sa} b  =>  a I_s c
                if I(s, a, b, steps, s0) and I(s + [b], a, c, steps, s0) and I(s + [a], c, b, steps, s0):
                    tested_i += 1
                    if not I(s, a, c, steps, s0): fail_i += 1
                # (ii) a I_s c and c I_s b  =>  (a I_s b  iff  a I_{sc} b)
                if I(s, a, c, steps, s0) and I(s, c, b, steps, s0):
                    tested_ii += 1
                    if I(s, a, b, steps, s0) != I(s + [c], a, b, steps, s0):
                        fail_ii += 1
                        if ex is None: ex = (N, steps, s0, s, a, b, c)
print('coherence (i): premises met', tested_i, 'violations', fail_i)
print('coherence (ii): premises met', tested_ii, 'violations', fail_ii)
print('first (ii) violation:', ex)
