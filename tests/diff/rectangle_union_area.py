"""Differential test commands for rectangle_union_area (verifier/diff_harness.py): small random rectangles."""
import random

rng = random.Random(20261210)
lines = []


def vec(xs):
    return " ".join(map(str, [len(xs), *xs]))


for _ in range(120):
    n, w = rng.randint(0, 10), rng.choice((3, 12, 1000))
    xs = [sorted((rng.randint(-w, w), rng.randint(-w, w))) for _ in range(n)]
    ys = [sorted((rng.randint(-w, w), rng.randint(-w, w))) for _ in range(n)]
    lines.append(" ".join(["call rectangle_union_area", vec([a for a, _ in xs]), vec([a for a, _ in ys]),
                           vec([b for _, b in xs]), vec([b for _, b in ys])]))
print("\n".join(lines))
