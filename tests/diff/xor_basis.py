"""Differential commands for the generated XorBasis model: inserts (often dependent), membership and max-xor queries."""
import random
import sys

bits = int(sys.argv[1]) if len(sys.argv) > 1 else 64
rng = random.Random(20261204)
lines = []
n = 40
for _ in range(n):
    lines.append("new XorBasis.init")
for _ in range(3000):
    k = rng.randrange(n)
    x = rng.randrange(1 << bits) if rng.random() < 0.5 else rng.randrange(min(16, 1 << bits))
    op = rng.random()
    if op < 0.4:
        lines.append(f"do XorBasis.insert {k} {x}")
    elif op < 0.65:
        lines.append(f"do XorBasis.contains {k} {x}")
    elif op < 0.9:
        lines.append(f"do XorBasis.max_xor {k} {x}")
    else:
        lines.append(f"do XorBasis.rank {k}")
print("\n".join(lines))
