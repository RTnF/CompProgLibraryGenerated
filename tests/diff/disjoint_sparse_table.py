"""Exercise half-open range products across all block boundaries."""

import random
import sys


rng = random.Random(701)
argmin = sys.argv[1:] == ["argmin"]
print("new LeftmostArgMin.init_T_int 7 3")
print("field LeftmostArgMin.value 0")
print("field LeftmostArgMin.index 0")
print("new LeftmostArgMin.init_0")
print("field LeftmostArgMin.index 1")
for table, n in enumerate((0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65)):
    values = [rng.choice((-1, 0, 1)) for _ in range(n)]
    entries = [part for i, value in enumerate(values) for part in (value, i)] if argmin else values
    print("new DisjointSparseTable.init", n, *entries)
    for left in range(n + 1):
        for right in range(left, n + 1):
            print("do DisjointSparseTable.product", table, left, right)
