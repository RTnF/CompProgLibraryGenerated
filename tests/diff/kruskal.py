"""Differential commands for the generated kruskal model: random small multigraphs (self-loops, parallel edges,
negative costs)."""
import random

rng = random.Random(20261203)
for _ in range(300):
    n = rng.randint(0, 7)
    m = rng.randint(0, 10) if n > 0 else 0
    items = []
    for _ in range(m):
        items += [rng.randrange(n), rng.randrange(n), rng.randint(-5, 5)]
    print("call kruskal", n, m, *items)
