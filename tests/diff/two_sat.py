"""Differential commands for the generated TwoSat model: random small instances."""
import random

rng = random.Random(20261203)
k = 0
for _ in range(120):
    n = rng.randint(1, 5)
    print(f"new TwoSat.init {n}")
    for _ in range(rng.randint(0, 8)):
        i, j = rng.randrange(n), rng.randrange(n)
        print(f"do TwoSat.add_clause {k} {i} {rng.randint(0, 1)} {j} {rng.randint(0, 1)}")
    print(f"do TwoSat.satisfiable {k}")
    print(f"do TwoSat.answer {k}")
    k += 1
