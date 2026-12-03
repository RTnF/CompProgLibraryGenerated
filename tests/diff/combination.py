"""Differential commands for the generated Combination model with mint = cp::ModInt<998244353>."""
import random

rng = random.Random(20261203)
sizes = [0, 1, 5, 30]
for n in sizes:
    print(f"new Combination.init {n}")
for k, n in enumerate(sizes):
    for i in range(n + 1):
        print(f"do Combination.fact {k} {i}")
        print(f"do Combination.inv_fact {k} {i}")
    for _ in range(60):
        a = rng.randint(-2, n)
        b = rng.randint(-2, n + 2)
        print(f"do Combination.C {k} {a} {b}")
        print(f"do Combination.P {k} {a} {b}")
        c = rng.randint(-1, n)
        d = rng.randint(-1, n + 1 - max(c, 0))
        print(f"do Combination.H {k} {c} {d}")
