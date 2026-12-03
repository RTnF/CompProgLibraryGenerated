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
    print(f"do HLD.order {k}")
    for _ in range(12):
        u, v = rng.randrange(n), rng.randrange(n)
        print(f"do HLD.pos {k} {u}")
        print(f"do HLD.subtree {k} {u}")
        print(f"do HLD.lca {k} {u} {v}")
        print(f"do HLD.path {k} {u} {v}")
    k += 1
