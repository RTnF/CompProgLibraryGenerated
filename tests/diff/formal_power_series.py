"""Differential commands for the generated formal_power_series model with mint = cp::ModInt<998244353>: random
series of 1 .. 8 coefficients modulo x^n, n <= 8."""
import random

P = 998244353
rng = random.Random(20261210)
lines = []
for it in range(24):
    size = rng.randint(1, 8)
    n = rng.randint(1, 8)
    f = [rng.choice((0, 1, P - 1, rng.randrange(P))) for _ in range(size)]
    for name, c in (("fps_inv", rng.randrange(1, P)), ("fps_log", 1), ("fps_exp", 0)):
        f[0] = c
        lines.append(f"call {name} " + " ".join(map(str, [size, *f, n])))
print("\n".join(lines))
