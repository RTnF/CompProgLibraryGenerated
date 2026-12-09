"""Differential test commands for centroid_decomposition (verifier/diff_harness.py): small random trees with random
edge orientation and order, and paths and stars."""
import random

rng = random.Random(20261209)


def call(n, edges):
    tokens = [n, len(edges)]
    for a, b in edges:
        tokens += [a, b]
    return "call centroid_decomposition " + " ".join(map(str, tokens))


def tree(n, kind):
    edges = []
    for v in range(1, n):
        p = v - 1 if kind == 0 else 0 if kind == 1 else rng.randrange(v)
        edges.append((v, p) if rng.random() < 0.5 else (p, v))
    rng.shuffle(edges)
    return edges


lines = []
for n in range(1, 11):
    for kind in range(3):
        lines.append(call(n, tree(n, kind)))
for _ in range(200):
    n = rng.randint(1, 12)
    lines.append(call(n, tree(n, 2)))
print("\n".join(lines))
