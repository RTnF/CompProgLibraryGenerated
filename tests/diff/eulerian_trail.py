"""Differential commands for the generated eulerian_trail models: small random graphs, half of them walks with a few
reversed edges, so that trails exist often."""
import random

rng = random.Random(20261210)
lines = []
for _ in range(250):
    n = rng.randint(0, 6)
    m = 0 if n == 0 else rng.randint(0, 9)
    edges = [(rng.randrange(n), rng.randrange(n)) for _ in range(m)]
    if m > 0 and rng.random() < 0.7:
        vs = [rng.randrange(n) for _ in range(m + 1)]
        edges = [(a, b) if rng.random() < 0.95 else (b, a) for a, b in zip(vs, vs[1:])]
        rng.shuffle(edges)
    tokens = [n, m] + [x for e in edges for x in e]
    for f in ("eulerian_trail_directed", "eulerian_trail_undirected"):
        lines.append(f"call {f} " + " ".join(map(str, tokens)))
print("\n".join(lines))
