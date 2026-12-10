"""Differential test commands for mod_sqrt (verifier/diff_harness.py)."""
import random

rng = random.Random(20261210)
lines = []
for p in (2, 3, 5, 7, 11, 13, 17, 41, 97, 193, 257, 998244353, 1000000007, 2013265921, 2147483647):
    for _ in range(6):
        lines.append(f"call mod_sqrt {rng.randrange(-p, 2 * p)} {p}")
    x = rng.randrange(p)
    lines.append(f"call mod_sqrt {x * x % p} {p}")
    lines.append(f"call mod_sqrt 0 {p}")
for _ in range(20):
    p = rng.randrange(2, 2**31)
    lines.append(f"call mod_sqrt_pow {rng.randrange(p)} {rng.randrange(2**31)} {p}")
print("\n".join(lines))
