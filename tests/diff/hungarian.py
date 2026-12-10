"""Differential test commands for hungarian (verifier/diff_harness.py): small random matrices."""
import random

rng = random.Random(20261210)
lines = ["call hungarian 0"]
for _ in range(200):
    n = rng.randint(1, 6)
    m = rng.randint(n, 8)
    k = rng.choice([2, 10, 10**6])
    tokens = [n]
    for _ in range(n):
        tokens += [m] + [rng.randint(-k, k) for _ in range(m)]
    lines.append("call hungarian " + " ".join(map(str, tokens)))
print("\n".join(lines))
