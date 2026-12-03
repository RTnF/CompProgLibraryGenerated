"""Differential test commands for scc (verifier/diff_harness.py): small random graphs with self-loops and parallel
edges, and every graph on 3 vertices."""
import random

rng = random.Random(20261203)


def call(n, edges):
    tokens = [n, len(edges)]
    for a, b in edges:
        tokens += [a, b]
    return "call scc " + " ".join(map(str, tokens))


lines = [call(0, []), call(1, []), call(1, [(0, 0)])]
for mask in range(1 << 9):
    lines.append(call(3, [(k // 3, k % 3) for k in range(9) if mask >> k & 1]))
for _ in range(200):
    n = rng.randint(1, 9)
    m = rng.randint(0, 16)
    lines.append(call(n, [(rng.randrange(n), rng.randrange(n)) for _ in range(m)]))
print("\n".join(lines))
