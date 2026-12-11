"""Differential test commands for enumerate_triangles (verifier/diff_harness.py): random simple graphs."""
import random

rng = random.Random(20261212)


def vec(xs):
    return " ".join(map(str, [len(xs), *xs]))


for it in range(100):
    n = rng.randint(0, 12)
    pairs = [(a, b) if rng.random() < 0.5 else (b, a) for a in range(n) for b in range(a)]
    rng.shuffle(pairs)
    edges = pairs[: rng.randint(0, len(pairs))]
    print(" ".join(["call enumerate_triangles", str(n), vec([a for a, _ in edges]), vec([b for _, b in edges])]))
