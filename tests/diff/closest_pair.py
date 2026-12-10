"""Differential test commands for closest_pair (verifier/diff_harness.py): small random points."""
import random

rng = random.Random(20261210)
lines = []


def vec(xs):
    return " ".join(map(str, [len(xs), *xs]))


for _ in range(120):
    n, w, h = rng.randint(2, 30), rng.choice((3, 100)), rng.choice((0, 3, 100))
    lines.append(" ".join(["call closest_pair", vec([rng.randint(-w, w) for _ in range(n)]),
                           vec([rng.randint(-h, h) for _ in range(n)])]))
print("\n".join(lines))
