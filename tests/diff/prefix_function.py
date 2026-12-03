"""Compare the translated prefix function and find_all over byte strings and integral vectors."""

import random
import sys


def call(name, *seqs):
    args = []
    for items in seqs:
        args += [len(items), *items]
    print("call", name, *args)


kind = sys.argv[1] if len(sys.argv) > 1 else "i32"
alphabet = {
    "i32": (-(1 << 31), -1, 0, 1, (1 << 31) - 1),
    "u32": (0, 1, (1 << 31), (1 << 32) - 1),
    "i64": (-(1 << 63), -1, 0, 1, (1 << 63) - 1),
    "u64": (0, 1, (1 << 63), (1 << 64) - 1),
}[kind]
char_alphabet = (-128, -1, 0, 1, 127)
rng = random.Random(1203)
for n in (0, 1, 2, 3, 4, 7, 8, 15, 16, 31, 64):
    for suffix, values in (("string", char_alphabet), ("vec", alphabet)):
        call(f"prefix_function_{suffix}", [values[0]] * n)
        call(f"prefix_function_{suffix}", [values[i % 2] for i in range(n)])
        call(f"prefix_function_{suffix}", [values[i % len(values)] for i in range(n)])
for _ in range(200):
    for suffix, values in (("string", char_alphabet), ("vec", alphabet)):
        k = rng.randint(1, 3)
        n = rng.randrange(40)
        m = rng.randrange(6)
        text = rng.choices(values[:k], k=n)
        pat = rng.choices(values[:k], k=m)
        call(f"prefix_function_{suffix}", text)
        call(f"find_all_{suffix}_{suffix}", text, pat)
