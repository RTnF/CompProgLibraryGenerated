"""Differential commands for the generated slide_min / slide_max models: random vectors with many equal values and
every window length."""
import random
import sys

kind = sys.argv[1] if len(sys.argv) > 1 else "i32"
extremes = {
    "i32": (-(1 << 31), -1, 0, 1, (1 << 31) - 1),
    "i64": (-(1 << 63), -1, 0, 1, (1 << 63) - 1),
    "u64": (0, 1, (1 << 63), (1 << 64) - 1),
}[kind]
rng = random.Random(20261209)
lines = []
for _ in range(150):
    n = rng.randint(1, 30)
    k = rng.randint(1, n)
    xs = [rng.choice(extremes) if rng.random() < 0.3 else rng.choice(extremes[:3]) for _ in range(n)]
    for f in ("slide_min", "slide_max"):
        lines.append(f"call {f} " + " ".join(map(str, [n, *xs, k])))
print("\n".join(lines))
