"""Differential test commands for min_plus_convolution (verifier/diff_harness.py): small random sequences."""
import random

rng = random.Random(20261210)
lines = []


def vec(xs):
    return " ".join(map(str, [len(xs), *xs]))


for _ in range(120):
    n, m, w = rng.randint(1, 16), rng.randint(1, 16), rng.choice((2, 100))
    a = [rng.randint(-w, w)]
    for d in sorted(rng.randint(-w, w) for _ in range(n - 1)):
        a.append(a[-1] + d)
    b = [rng.randint(-w, w) for _ in range(m)]
    lines.append(" ".join(["call min_plus_convolution", vec(a), vec(b)]))
print("\n".join(lines))
