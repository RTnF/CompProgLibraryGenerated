"""Differential commands for the generated OfflineDynamicConnectivity model: random additions, deletions of existing
edges and queries on at most 6 vertices, with solve() at several times."""
import random

rng = random.Random(20261214)
for k in range(40):
    n = rng.randint(1, 6)
    print(f"new OfflineDynamicConnectivity.init {n}")
    edges = []
    for i in range(rng.randint(0, 24)):
        t = rng.randrange(6)
        u, v = rng.randrange(n), rng.randrange(n)
        if t < 2:
            print(f"do OfflineDynamicConnectivity.add {k} {u} {v}")
            edges.append((u, v))
        elif t < 4 and edges:
            u, v = edges.pop(rng.randrange(len(edges)))
            if rng.randrange(2):
                u, v = v, u
            print(f"do OfflineDynamicConnectivity.erase {k} {u} {v}")
        else:
            print(f"do OfflineDynamicConnectivity.same {k} {u} {v}")
        if rng.randrange(12) == 0:
            print(f"do OfflineDynamicConnectivity.solve {k}")
    print(f"do OfflineDynamicConnectivity.solve {k}")
