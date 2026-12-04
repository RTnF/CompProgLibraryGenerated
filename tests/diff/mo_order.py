"""Differential test commands for mo_order (verifier/diff_harness.py): random query sets, including empty and
repeated queries."""
import random

rng = random.Random(20261204)


def call(n, qs):
    tokens = [n, len(qs)]
    for l, r in qs:
        tokens += [l, r]
    return "call mo_order " + " ".join(map(str, tokens))


lines = [call(0, []), call(5, []), call(0, [(0, 0)]), call(3, [(1, 2), (1, 2), (0, 3)])]
for _ in range(300):
    n = rng.randint(0, 40)
    q = rng.randint(0, 30)
    qs = []
    for _ in range(q):
        l, r = sorted((rng.randint(0, n), rng.randint(0, n)))
        qs.append((l, r))
    lines.append(call(n, qs))
print("\n".join(lines))
