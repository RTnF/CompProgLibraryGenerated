"""Differential commands for the generated WaveletMatrix model: small random arrays and every query kind."""
import random
import sys

bits = int(sys.argv[1]) if len(sys.argv) > 1 else 30
rng = random.Random(20261209)
arrays = []
for t in range(30):
    n = rng.randrange(13)
    vmax = (1 << bits) if t % 2 == 0 else min(1 << bits, 5)
    a = [rng.randrange(vmax) for _ in range(n)]
    arrays.append(a)
    print("new WaveletMatrix.init", n, *a)
for _ in range(1500):
    k = rng.randrange(len(arrays))
    a = arrays[k]
    n = len(a)
    l = rng.randrange(n + 1)
    r = rng.randrange(l, n + 1)
    c = rng.random()
    if c < 0.4:
        x = rng.choice(a) if a and rng.random() < 0.5 else rng.randrange(-3, (1 << bits) + 3)
        print("do WaveletMatrix.count_less", k, l, r, x)
    elif c < 0.7:
        x = rng.choice(a) if a and rng.random() < 0.5 else rng.randrange(-3, (1 << bits) + 3)
        print("do WaveletMatrix.count", k, l, r, x)
    elif l < r:
        print("do WaveletMatrix.kth_smallest", k, l, r, rng.randrange(r - l))
