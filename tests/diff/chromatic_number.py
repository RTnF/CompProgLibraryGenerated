"""Differential test commands for chromatic_number (verifier/diff_harness.py): small random graphs."""
import random

rng = random.Random(20261211)
lines = []


def vec(xs):
    return " ".join(map(str, [len(xs), *xs]))


for _ in range(40):
    n = rng.randint(0, 6)
    pairs = [(a, b) for a in range(n) for b in range(n) if a != b]
    ends = [rng.choice(pairs) for _ in range(rng.randint(0, 15))] if pairs else []
    lines.append(" ".join(["call chromatic_number", str(n), vec([a for a, _ in ends]), vec([b for _, b in ends])]))
print("\n".join(lines))
