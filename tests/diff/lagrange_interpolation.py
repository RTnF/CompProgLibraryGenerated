"""Differential commands for the generated lagrange_interpolation model with mint = cp::ModInt<998244353>: random
values at 0 .. n - 1 (n <= 30), evaluated at points inside and outside the nodes."""
import random

P = 998244353
rng = random.Random(20261209)
lines = ["call lagrange_interpolation 0 5", "call lagrange_interpolation 1 7 0", "call lagrange_interpolation 1 7 123"]
for _ in range(200):
    n = rng.randint(1, 30)
    ys = [rng.choice((0, 1, P - 1, rng.randrange(P))) for _ in range(n)]
    x = rng.choice((rng.randrange(n), n, P - 1, rng.randrange(P)))
    lines.append("call lagrange_interpolation " + " ".join(map(str, [n, *ys, x])))
print("\n".join(lines))
