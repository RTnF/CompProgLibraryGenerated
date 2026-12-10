"""Differential test commands for minimum_arborescence (verifier/diff_harness.py): small random graphs."""
import random

rng = random.Random(20261210)
lines = []


def vec(xs):
    return " ".join(map(str, [len(xs), *xs]))


for _ in range(150):
    n, m = rng.randint(1, 8), rng.randint(0, 24)
    r, k = rng.randrange(n), rng.choice((2, 50))
    ends = [(rng.randrange(n), rng.randrange(n)) for _ in range(m)]
    cost = [rng.randint(-k, k) for _ in range(m)]
    lines.append(" ".join(["call minimum_arborescence", str(n), str(r), vec([a for a, _ in ends]),
                           vec([b for _, b in ends]), vec(cost)]))
print("\n".join(lines))
