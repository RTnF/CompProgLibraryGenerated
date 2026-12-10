"""Differential commands for the generated subset_sum model with mint = cp::ModInt<998244353>: up to 8 random positive
weights (some above the limit) and s <= 8."""
import random

rng = random.Random(20261213)
lines = []
for it in range(30):
    w = [rng.randint(1, 11) for _ in range(rng.randint(0, 8))]
    lines.append("call subset_sum " + " ".join(map(str, [len(w), *w, rng.randint(0, 8)])))
print("\n".join(lines))
