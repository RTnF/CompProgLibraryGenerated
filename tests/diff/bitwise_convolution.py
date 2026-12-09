"""Differential commands for the generated bitwise transform and convolution models: random vectors of length
2^k (k <= 5) with T = long long (small signed values) or cp::ModInt<998244353> (residues)."""
import random
import sys

kind = sys.argv[1] if len(sys.argv) > 1 else "i64"
P = 998244353
rng = random.Random(20261209)


def value():
    if kind == "i64":
        return rng.randint(-1000, 1000)
    return rng.choice((0, 1, P - 1, rng.randrange(P)))


lines = []
for _ in range(40):
    k = rng.randint(0, 5)
    n = 1 << k
    a = [value() for _ in range(n)]
    b = [value() for _ in range(n)]
    for f in ("subset_zeta", "subset_mobius", "superset_zeta", "superset_mobius", "walsh_hadamard"):
        lines.append(f"call {f} " + " ".join(map(str, [n, *a])))
    fs = ("or_convolution", "and_convolution") + (("xor_convolution",) if kind == "mod" else ())
    for f in fs:
        lines.append(f"call {f} " + " ".join(map(str, [n, *a, n, *b])))
print("\n".join(lines))
