"""Differential test commands for seeded_dijkstra and steiner_tree (verifier/diff_harness.py)."""
import random

rng = random.Random(20261210)
lines = []


def vec(xs):
    return " ".join(map(str, [len(xs), *xs]))


for _ in range(40):
    n, m, k = rng.randint(1, 7), rng.randint(0, 12), rng.randint(0, 5)
    ends = [(rng.randrange(n), rng.randrange(n)) for _ in range(m)]
    cost = [rng.randint(0, rng.choice((2, 50))) for _ in range(m)]
    terminals = [rng.randrange(n) for _ in range(k)]
    lines.append(" ".join(["call steiner_tree", str(n), vec([a for a, _ in ends]), vec([b for _, b in ends]),
                           vec(cost), vec(terminals)]))
print("\n".join(lines))
