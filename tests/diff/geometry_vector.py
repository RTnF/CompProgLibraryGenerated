"""Differential test commands for Vec2<long long> and sign (library/geometry/vector.hpp, verifier/diff_harness.py).

Small coordinates (the products stay far inside long long): the arithmetic operators, the complex product and quotient
(nonzero divisors only, as in C++), ==/!= (sign of the differences with EPS), arg_zone for every zone, cross, and the
argument and x comparators on all pairs of a point set that includes the origin and the axes."""
import random

rng = random.Random(20261201)
lines = []
count = 0


def new(x, y):
    global count
    lines.append(f"new Vec2.init_T_T {x} {y}")
    count += 1
    return count - 1


for v in (0, 1, -1, 2, -7, 10**6, -(10**6), 3 * 10**9):
    lines.append(f"call sign {v}")
lines.append("new Vec2.init_0")
count += 1
pts = [(0, 0), (1, 0), (0, 1), (-1, 0), (0, -1), (1, 1), (-1, 1), (-1, -1), (1, -1), (2, 3), (-3, 2), (5, -4)]
pts += [(rng.randint(-50, 50), rng.randint(-50, 50)) for _ in range(12)]
ids = [new(x, y) for x, y in pts]
for k, (x, y) in zip(ids, pts):
    lines.append(f"field Vec2.x {k}")
    lines.append(f"field Vec2.y {k}")
    lines.append(f"do Vec2.arg_zone {k}")
    for d in (1, -1, 3, -4, 7):
        lines.append(f"do Vec2.op_mul_T {k} {d}")
        lines.append(f"do Vec2.op_div_T {k} {d}")
for a, pa in zip(ids, pts):
    for b, pb in zip(ids, pts):
        lines.append(f"do Vec2.op_add {a} {b}")
        lines.append(f"do Vec2.op_sub {a} {b}")
        lines.append(f"do Vec2.op_mul_Vec2 {a} {b}")
        if pb != (0, 0):
            lines.append(f"do Vec2.op_div_Vec2 {a} {b}")
        lines.append(f"do Vec2.op_eq {a} {b}")
        lines.append(f"do Vec2.op_ne {a} {b}")
        lines.append(f"call Vec2.cross {a} {b}")
        lines.append(f"call Vec2.compare_arg {a} {b}")
        lines.append(f"call Vec2.compare_x {a} {b}")
print("\n".join(lines))
