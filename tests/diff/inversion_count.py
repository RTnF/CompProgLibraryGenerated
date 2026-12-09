"""Differential commands for the generated inversion_count model: random vectors with many equal values."""
import random
import sys

kind = sys.argv[1] if len(sys.argv) > 1 else "i32"
extremes = {
    "i32": (-(1 << 31), -1, 0, 1, (1 << 31) - 1),
    "i64": (-(1 << 63), -1, 0, 1, (1 << 63) - 1),
    "u64": (0, 1, (1 << 63), (1 << 64) - 1),
}[kind]
rng = random.Random(20261209)
lines = ["call inversion_count 0", "call inversion_count 1 5", "call inversion_count 2 1 0", "call inversion_count 3 2 2 2"]
for _ in range(250):
    n = rng.randint(0, 40)
    xs = [rng.choice(extremes) if rng.random() < 0.3 else extremes[rng.randrange(len(extremes))] for _ in range(n)]
    lines.append("call inversion_count " + " ".join(map(str, [n, *xs])))
print("\n".join(lines))
