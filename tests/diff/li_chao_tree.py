"""Differential commands for the generated LiChaoTree model: random coordinates, lines, and minimum queries."""
import random

rng = random.Random(20261204)
lines = ["new LiChaoTree.init 0", "do LiChaoTree.add_line 0 1 2"]
sizes = [0]
for _ in range(60):
    n = rng.randint(1, 12)
    xs, x = [], rng.randint(-10, -4)
    for _ in range(n):
        x += rng.randint(1, 4)
        xs.append(x)
    lines.append("new LiChaoTree.init " + " ".join(map(str, [n, *xs])))
    sizes.append(n)
for _ in range(2000):
    k = rng.randrange(len(sizes))
    n = sizes[k]
    if n == 0 or rng.random() < 0.5:
        lines.append(f"do LiChaoTree.add_line {k} {rng.randint(-5, 5)} {rng.randint(-10, 10)}")
    else:
        lines.append(f"do LiChaoTree.get_min {k} {rng.randrange(n)}")
print("\n".join(lines))
