"""Differential commands for the generated subset convolution model: random vectors of length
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
    lines.append("call subset_convolution " + " ".join(map(str, [n, *a, n, *b])))
print("\n".join(lines))
