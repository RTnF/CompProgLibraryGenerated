"""Differential commands for the generated HLD model: random trees (adjacency lists in random order), random roots."""
import random

rng = random.Random(20261203)


def vec(xs):
    return [len(xs), *xs]


k = 0
for n in [1, 2, 3, 5, 8, 13, 20, 30] * 4:
    adj = [[] for _ in range(n)]
    perm = list(range(n))
    rng.shuffle(perm)
    for i in range(1, n):
        a, b = perm[i], perm[rng.randrange(i)]
        adj[a].append(b)
        adj[b].append(a)
    for lst in adj:
        rng.shuffle(lst)
    root = rng.randrange(n)
    tokens = [n]
    for lst in adj:
        tokens += vec(lst)
    print("new HLD.init", *tokens, root)
    for _ in range(8):
        vs = [rng.randrange(n) for _ in range(rng.randrange(9))]
        print("call auxiliary_tree", k, *vec(vs))
    k += 1
