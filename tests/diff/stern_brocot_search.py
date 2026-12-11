"""Differential test commands for stern_brocot_search (verifier/diff_harness.py).

The function object is difftest::FractionBound u v e: the condition p / q < u / v, or p / q <= u / v if e = 1.
"""
import random

rng = random.Random(20261213)
for _ in range(600):
    n = rng.choice([rng.randint(1, 12), rng.randint(1, 1000), rng.randint(1, 10 ** 18)])
    u = rng.randint(0, rng.choice([2, 10, n, 2 * n]))
    v = rng.randint(1, rng.choice([2, 10, n, 2 * n]))
    print("call stern_brocot_search", n, u, v, 1 if u == 0 else rng.randint(0, 1))
