"""Differential commands for the generated linear_recurrence models with mint = cp::ModInt<998244353>."""
import random

P = 998244353
rng = random.Random(20261210)
lines = []


def vec(n):
    return [rng.choice((0, 1, P - 1, rng.randrange(P))) for _ in range(n)]


def row(xs):
    return " ".join(map(str, [len(xs), *xs]))


for it in range(20):
    k = rng.choice((0, 1, rng.randrange(20), rng.randrange(10**6)))
    p, q = vec(rng.randint(1, 5)), vec(rng.randint(1, 5))
    q[0] = rng.randrange(1, P)
    lines.append(f"call bostan_mori {row(p)} {row(q)} {k}")
    d = rng.randint(0, 4)
    lines.append(f"call linear_recurrence {row(vec(d + rng.randint(0, 2)))} {row(vec(d))} {k}")
print("\n".join(lines))
