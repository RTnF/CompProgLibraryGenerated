"""Differential test commands for convex_hull, area and in_polygon on Vec2<long long>
(library/geometry/polygon.hpp, verifier/diff_harness.py).

Random point sets with repeated points and collinear runs (strict and non-strict hulls, n <= 2 returned as given),
the signed area of random polygons (C++ truncates the half-integer area to long long), and point-in-polygon queries
on random simple polygons (stars around a centre) at lattice points, including vertices and edges."""
import math
import random

rng = random.Random(20261203)
lines = []
vec_count = 0


def pts_arg(ps):
    return f"{len(ps)} " + " ".join(f"{x} {y}" for x, y in ps) if ps else "0"


for trial in range(150):
    n = rng.choice([0, 1, 2, 3, 4, 5, 8, 12, 20])
    if rng.random() < 0.3:
        ps = [(rng.randint(-3, 3) * 2, rng.randint(-3, 3) * 2) for _ in range(n)]
    elif rng.random() < 0.3:
        ps = [(t, 2 * t + 1) for t in (rng.randint(-5, 5) for _ in range(n))]
    else:
        ps = [(rng.randint(-30, 30), rng.randint(-30, 30)) for _ in range(n)]
    for strict in (0, 1):
        lines.append(f"call convex_hull {pts_arg(ps)} {strict}")
for trial in range(150):
    n = rng.randint(0, 9)
    ps = [(rng.randint(-1000, 1000), rng.randint(-1000, 1000)) for _ in range(n)]
    lines.append(f"call area {pts_arg(ps)}")


def star(k, r):
    angles = sorted(rng.uniform(0, 2 * math.pi) for _ in range(k))
    out = []
    for a in angles:
        rad = rng.uniform(1, r)
        p = (round(rad * math.cos(a)), round(rad * math.sin(a)))
        if not out or out[-1] != p:
            out.append(p)
    return out


for trial in range(40):
    poly = star(rng.randint(3, 8), 12)
    for _ in range(25):
        x, y = rng.randint(-13, 13), rng.randint(-13, 13)
        lines.append(f"new Vec2.init_T_T {x} {y}")
        lines.append(f"call in_polygon {vec_count} {pts_arg(poly)}")
        vec_count += 1
print("\n".join(lines))
