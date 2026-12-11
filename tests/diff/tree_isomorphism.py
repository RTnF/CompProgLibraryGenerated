"""Differential test commands for tree_isomorphism (verifier/diff_harness.py): random forests."""
import random

rng = random.Random(20261212)
for it in range(150):
    n = rng.randint(0, 40)
    label = list(range(n))
    rng.shuffle(label)
    parent = [-1] * n
    for i in range(1, n):
        if rng.randrange(8):
            parent[label[i]] = label[rng.randrange(max(0, i - 5), i) if it % 2 else rng.randrange(i)]
    print(" ".join(map(str, ["call", "tree_isomorphism", n, *parent])))
