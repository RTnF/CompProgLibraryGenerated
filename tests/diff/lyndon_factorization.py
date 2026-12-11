"""Differential test commands for lyndon_factorization (verifier/diff_harness.py): short sequences over few values."""
import random

rng = random.Random(20261212)
for _ in range(300):
    n = rng.randint(0, 20)
    k = rng.randint(1, 4)
    xs = [rng.randrange(k) for _ in range(n)]
    for name in ("lyndon_factorization", "minimal_rotation"):
        print(" ".join(map(str, [f"call {name}_vec", n, *xs])))
        print(" ".join(map(str, [f"call {name}_string", n, *(97 + x for x in xs)])))
