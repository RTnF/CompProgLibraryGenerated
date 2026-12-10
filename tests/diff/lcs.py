"""Differential commands for the generated lcs and edit_distance models: random vectors over a few values."""
import random
import sys

kind = sys.argv[1] if len(sys.argv) > 1 else "i32"
values = {
    "i32": (-(1 << 31), -1, 0, (1 << 31) - 1),
    "i64": (-(1 << 63), -1, 0, (1 << 63) - 1),
}[kind]
rng = random.Random(20261210)
lines = []
for _ in range(120):
    a, b = ([rng.choice(values) for _ in range(rng.randint(0, 12))] for _ in range(2))
    for f in ("lcs", "edit_distance"):
        lines.append(f"call {f} " + " ".join(map(str, [len(a), *a, len(b), *b])))
print("\n".join(lines))
