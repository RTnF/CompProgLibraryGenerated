"""Differential test commands for lis (verifier/diff_harness.py)."""
import random

rng = random.Random(20261203)
lines = ["call lis 0", "call lis 1 5", "call lis 3 1 1 1", "call lis 4 2 3 1 2", "call lis 3 -2147483648 0 2147483647"]
for _ in range(300):
    n = rng.randint(0, 25)
    v = rng.randint(1, 10)
    xs = [rng.randint(-v, v) for _ in range(n)]
    lines.append("call lis " + " ".join(map(str, [n, *xs])))
print("\n".join(lines))
