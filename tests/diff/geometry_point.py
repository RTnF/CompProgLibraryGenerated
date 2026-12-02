"""Differential test commands for Point<long long> and Point3 (library/geometry/point.hpp, verifier/diff_harness.py).

Points of every sign pattern (with the origin and the axes) and random small points: the constructors, the setters,
the fields, and operator< on all pairs."""
import random

rng = random.Random(20261202)
lines = []
count = 0


def new(cmd):
    global count
    lines.append(cmd)
    count += 1
    return count - 1


z = new("new Point.init_0")
pts = [(0, 0), (1, 0), (0, 1), (-1, 0), (0, -1), (1, 1), (-1, 1), (-1, -1), (1, -1), (2, 3), (-3, 2), (5, -4),
       (2, 2), (3, 3), (-2, -2), (4, 0), (0, 4), (-4, 0), (0, -4)]
pts += [(rng.randint(-30, 30), rng.randint(-30, 30)) for _ in range(16)]
ids = [new(f"new Point.init_T_T {x} {y}") for x, y in pts]
for k in [z] + ids:
    for f in ("x", "y", "quadrant"):
        lines.append(f"field Point.{f} {k}")
for a in ids:
    for b in ids:
        lines.append(f"call op_lt_Point_Point {a} {b}")
for k in ids[:12]:
    for v in (-5, 0, 7):
        lines.append(f"do Point.setX {k} {v}")
        lines.append(f"do Point.setY {k} {v}")
        lines.append(f"do Point.setQuadrant {k}")
count3 = 0
for x, y, w in [(1, 2, 3), (-4, 0, 5), (0, 0, 0)]:
    lines.append(f"new Point3.init {x} {y} {w}")
    for f in ("x", "y", "z"):
        lines.append(f"field Point3.{f} {count3}")
    count3 += 1
print("\n".join(lines))
