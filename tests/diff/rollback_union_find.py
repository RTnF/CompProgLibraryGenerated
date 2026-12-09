"""Differential commands for the generated RollbackUnionFind model: random merges, rollbacks and queries. The merges
in effect are tracked so that rollback gets a valid snapshot."""
import random

rng = random.Random(20261210)
for k in range(60):
    n = rng.randint(1, 9)
    print(f"new RollbackUnionFind.init {n}")
    edges = []

    def comp(v):
        seen = {v}
        while True:
            new = {y for a, b in edges for x, y in ((a, b), (b, a)) if x in seen} - seen
            if not new:
                return seen
            seen |= new

    for _ in range(35):
        t = rng.randrange(8)
        a, b = rng.randrange(n), rng.randrange(n)
        if t < 3:
            print(f"do RollbackUnionFind.unite {k} {a} {b}")
            if b not in comp(a):
                edges.append((a, b))
        elif t == 3:
            print(f"do RollbackUnionFind.same {k} {a} {b}")
        elif t == 4:
            print(f"do RollbackUnionFind.size_ {k} {a}")
        elif t == 5:
            print(f"do RollbackUnionFind.root {k} {a}")
        elif t == 6:
            print(f"do RollbackUnionFind.snapshot {k}")
        else:
            s = rng.randint(0, len(edges))
            print(f"do RollbackUnionFind.rollback {k} {s}")
            del edges[s:]
