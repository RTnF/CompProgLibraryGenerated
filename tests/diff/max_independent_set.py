"""Differential test commands for max_independent_set (verifier/diff_harness.py): small random graphs."""
import random

rng = random.Random(20261211)
lines = []


def vec(xs):
    return " ".join(map(str, [len(xs), *xs]))


for _ in range(80):
    n = rng.randint(0, 14)
    pairs = [(a, b) for a in range(n) for b in range(n) if a != b]
    ends = [rng.choice(pairs) for _ in range(rng.randint(0, 30))] if pairs else []
    lines.append(" ".join(["call max_independent_set", str(n), vec([a for a, _ in ends]), vec([b for _, b in ends])]))
lines.append("call max_independent_set 62 0 0")
print("\n".join(lines))
