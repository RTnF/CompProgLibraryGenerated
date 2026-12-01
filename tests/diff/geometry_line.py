"""Differential test commands for Line<long long> (library/geometry/line.hpp, verifier/diff_harness.py).

Lines through pairs of distinct small points (the constructor asserts p != q): every pair of lines through
vector_intersection, line_intersection and segment_intersection (parallel, crossing inside and outside the segments,
touching at the endpoints), and find_point on the non-vertical lines at several abscissae."""
import random

rng = random.Random(20261202)
lines = []
counts = {}


def new(line):
    """Objects are numbered per class (the harness keeps one table for each class)."""
    cls = line.split()[1].split(".")[0]
    lines.append(line)
    counts[cls] = counts.get(cls, 0) + 1
    return counts[cls] - 1


pts = [(0, 0), (4, 0), (0, 4), (4, 4), (2, 2), (-3, 1), (6, -2), (1, 7), (8, 8), (-5, -5)]
pts += [(rng.randint(-20, 20), rng.randint(-20, 20)) for _ in range(6)]
vid = [new(f"new Vec2.init_T_T {x} {y}") for x, y in pts]
segs = []
for i in range(len(pts)):
    for j in range(len(pts)):
        if pts[i] != pts[j] and rng.random() < 0.25:
            segs.append((new(f"new Line.init {vid[i]} {vid[j]}"), pts[i], pts[j]))
for k, p, q in segs:
    if p[0] != q[0]:
        for x in (-7, 0, 3, 10):
            lines.append(f"call find_point {k} {x}")
for a, _, _ in segs:
    for b, _, _ in segs:
        lines.append(f"call vector_intersection {a} {b}")
        lines.append(f"call line_intersection {a} {b}")
        lines.append(f"call segment_intersection {a} {b}")
print("\n".join(lines))
