"""Differential commands for the generated nearest_smaller models: random vectors with many equal values; the
histograms of largest_rectangle are nonnegative."""
import random
import sys

kind = sys.argv[1] if len(sys.argv) > 1 else "i32"
values = {
    "i32": (-(1 << 31), -1, 0, 1, (1 << 31) - 1),
    "i64": (-(1 << 63), -1, 0, 1, (1 << 63) - 1),
}[kind]
rng = random.Random(20261210)
lines = []
for _ in range(150):
    n = rng.randint(0, 25)
    xs = [rng.choice(values) if rng.random() < 0.3 else rng.randint(-3, 3) for _ in range(n)]
    for f in ("nearest_smaller_left", "nearest_smaller_right"):
        lines.append(f"call {f} " + " ".join(map(str, [n, *xs])))
    hs = [rng.choice((0, 1, 2, 3, 5, 10**9)) for _ in range(n)]
    lines.append("call largest_rectangle " + " ".join(map(str, [n, *hs])))
print("\n".join(lines))
