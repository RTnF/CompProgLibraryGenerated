"""Differential test commands for IntervalSet (verifier/diff_harness.py)."""
import random

rng = random.Random(20261210)
lines = []
for k in range(6):
    lines.append("new IntervalSet.init")
    w = rng.choice([8, 30, 100])
    for _ in range(120):
        l = rng.randint(-w, w)
        r = l + rng.randint(-1, 10)
        lines.append(f"do IntervalSet.{rng.choice(['insert', 'insert', 'erase'])} {k} {l} {r}")
        x = rng.randint(-w - 2, w + 12)
        for f in ("contains", "covering", "mex"):
            lines.append(f"do IntervalSet.{f} {k} {x}")
        lines.append(f"do IntervalSet.size_ {k}")
print("\n".join(lines))
