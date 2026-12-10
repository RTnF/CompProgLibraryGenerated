"""Differential test commands for FenwickTree2D (verifier/diff_harness.py)."""
import random

rng = random.Random(20261210)
lines = []
shapes = []
for _ in range(30):
    h, w = rng.randint(0, 9), rng.randint(0, 9)
    if rng.random() < 0.4:
        lines.append(f"new FenwickTree2D.init_int_int {h} {w}")
    else:
        tokens = [h] + sum(([w] + [rng.randint(-100, 100) for _ in range(w)] for _ in range(h)), [])
        lines.append("new FenwickTree2D.init_vec " + " ".join(map(str, tokens)))
    shapes.append((h, w))
for _ in range(1200):
    k = rng.randrange(len(shapes))
    h, w = shapes[k]
    op = rng.random()
    if op < 0.4 and h > 0 and w > 0:
        lines.append(f"do FenwickTree2D.add {k} {rng.randrange(h)} {rng.randrange(w)} {rng.randint(-1000, 1000)}")
    elif op < 0.6:
        lines.append(f"do FenwickTree2D.sum_int_int {k} {rng.randint(0, h)} {rng.randint(0, w)}")
    else:
        i1 = rng.randint(0, h)
        j1 = rng.randint(0, w)
        lines.append(f"do FenwickTree2D.sum_int_int_int_int {k} {i1} {j1} {rng.randint(i1, h)} {rng.randint(j1, w)}")
print("\n".join(lines))
