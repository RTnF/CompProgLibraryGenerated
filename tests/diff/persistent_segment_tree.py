"""Differential test commands for PersistentSegmentTree<M> (verifier/diff_harness.py).

The values are -1, 0, 1 or 2 and n is at most 30, so that the products of MonoidMul fit in 64 bits.
"""
import random

rng = random.Random(20261210)
lines = []
state = []  # (n, number of versions)


def value():
    return rng.choice([-1, 0, 1, 1, 2])


for _ in range(30):
    n = rng.randint(0, 30)
    if rng.random() < 0.3:
        lines.append(f"new PersistentSegmentTree.init_int {n}")
    else:
        lines.append("new PersistentSegmentTree.init_vec " + " ".join(map(str, [n, *[value() for _ in range(n)]])))
    state.append([n, 1])
for _ in range(1500):
    k = rng.randrange(len(state))
    n, c = state[k]
    v = rng.randrange(c)
    op = rng.random()
    if op < 0.4 and n > 0:
        lines.append(f"do PersistentSegmentTree.set_ {k} {v} {rng.randrange(n)} {value()}")
        state[k][1] += 1
    elif op < 0.6 and n > 0:
        lines.append(f"do PersistentSegmentTree.get_ {k} {v} {rng.randrange(n)}")
    elif op < 0.65:
        lines.append(f"do PersistentSegmentTree.versions {k}")
    else:
        l = rng.randint(0, n)
        lines.append(f"do PersistentSegmentTree.product {k} {v} {l} {rng.randint(l, n)}")
print("\n".join(lines))
