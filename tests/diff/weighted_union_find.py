"""Differential commands for the generated WeightedUnionFind model (T = long long): random constraints, some
contradictory, and queries."""
import random

rng = random.Random(20261203)
k = 0
for _ in range(60):
    n = rng.randint(1, 8)
    print(f"new WeightedUnionFind.init {n}")
    for _ in range(25):
        t = rng.randrange(5)
        a, b = rng.randrange(n), rng.randrange(n)
        if t == 0:
            print(f"do WeightedUnionFind.unite {k} {a} {b} {rng.randint(-3, 3)}")
        elif t == 1:
            print(f"do WeightedUnionFind.same {k} {a} {b}")
        elif t == 2:
            print(f"do WeightedUnionFind.diff {k} {a} {b}")
        elif t == 3:
            print(f"do WeightedUnionFind.size_ {k} {a}")
        else:
            print(f"do WeightedUnionFind.root {k} {a}")
    k += 1
