"""Differential commands for the generated biconnected_components models: small random multigraphs with loops."""
import random

rng = random.Random(20261210)
lines = []
for _ in range(250):
    n = rng.randint(0, 8)
    m = 0 if n == 0 else rng.randint(0, 12)
    edges = [(rng.randrange(n), rng.randrange(n)) for _ in range(m)]
    tokens = [n, m] + [x for e in edges for x in e]
    for f in ("two_edge_components", "biconnected_components"):
        lines.append(f"call {f} " + " ".join(map(str, tokens)))
print("\n".join(lines))
