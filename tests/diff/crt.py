"""Differential test commands for crt (verifier/diff_harness.py): random systems with small moduli (solvable and not),
large coprime moduli near the lcm limit, and the empty system."""
import math
import random

rng = random.Random(20261203)


def call(r, m):
    return " ".join(map(str, ["call crt", len(r), *r, len(m), *m]))


lines = [call([], []), call([5], [1]), call([-7], [3]), call([1, 2], [2, 4]), call([1, 3], [2, 4])]
for _ in range(400):
    n = rng.randint(1, 5)
    m = [rng.randint(1, 30) for _ in range(n)]
    r = [rng.randint(-100, 100) for _ in range(n)]
    lines.append(call(r, m))
# Coprime moduli with lcm < 2^63.
for _ in range(50):
    m, lcm = [], 1
    for p in [1000000007, 998244353, 1000003, 999983, 65537, 7]:
        if lcm * p < 2 ** 63 and rng.random() < 0.7:
            m.append(p)
            lcm *= p
    r = [rng.randint(-10 ** 18, 10 ** 18) for _ in m]
    lines.append(call(r, m))
print("\n".join(lines))
