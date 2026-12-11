"""Differential test commands for SequenceTreap (verifier/diff_harness.py): random operations on short sequences."""
import random

rng = random.Random(20261212)
for k in range(60):
    n = 0
    if k % 2:
        n = rng.randint(0, 12)
        print(" ".join(map(str, ["new SequenceTreap.init_vec", n, *[rng.randint(-100, 100) for _ in range(n)]])))
    else:
        print("new SequenceTreap.init_0")
    for _ in range(40):
        t = rng.randrange(8)
        if t < 3 or n == 0:
            print(f"do SequenceTreap.insert {k} {rng.randint(0, n)} {rng.randint(-100, 100)}")
            n += 1
        elif t == 3:
            print(f"do SequenceTreap.erase {k} {rng.randrange(n)}")
            n -= 1
        elif t == 4:
            print(f"do SequenceTreap.get_ {k} {rng.randrange(n)}")
        elif t == 5:
            print(f"do SequenceTreap.size_ {k}")
        else:
            l, r = sorted((rng.randint(0, n), rng.randint(0, n)))
            print(f"do SequenceTreap.{'reverse' if t == 6 else 'sum'} {k} {l} {r}")
    for i in range(n):
        print(f"do SequenceTreap.get_ {k} {i}")
