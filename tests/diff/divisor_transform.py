"""Differential commands for the generated divisor transform models: random vectors of length n + 1 (n <= 40) with
T = long long (small signed values) or cp::ModInt<998244353> (residues)."""
import random
import sys

kind = sys.argv[1] if len(sys.argv) > 1 else "i64"
P = 998244353
rng = random.Random(20261210)


def value():
    if kind == "i64":
        return rng.randint(-1000, 1000)
    return rng.choice((0, 1, P - 1, rng.randrange(P)))


lines = []
for case in range(60):
    n = case if case < 10 else rng.randint(0, 40)
    a = [value() for _ in range(n + 1)]
    b = [value() for _ in range(n + 1)]
    for f in ("divisor_zeta", "divisor_mobius", "multiple_zeta", "multiple_mobius"):
        lines.append(f"call {f} " + " ".join(map(str, [n + 1, *a])))
    for f in ("gcd_convolution", "lcm_convolution"):
        lines.append(f"call {f} " + " ".join(map(str, [n + 1, *a, n + 1, *b])))
print("\n".join(lines))
