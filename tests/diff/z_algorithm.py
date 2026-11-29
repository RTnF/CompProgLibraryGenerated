"""Compare the translated Z algorithm over byte strings and integral vectors."""

import random
import sys


def call(name, items):
    print("call", name, len(items), *items)


kind = sys.argv[1] if len(sys.argv) > 1 else "i32"
alphabet = {
    "i32": (-(1 << 31), -1, 0, 1, (1 << 31) - 1),
    "u32": (0, 1, (1 << 31), (1 << 32) - 1),
    "i64": (-(1 << 63), -1, 0, 1, (1 << 63) - 1),
    "u64": (0, 1, (1 << 63), (1 << 64) - 1),
}[kind]
char_alphabet = (-128, -1, 0, 1, 127)
rng = random.Random(702)
for n in (0, 1, 2, 3, 4, 7, 8, 15, 16, 31, 32, 63, 64, 255):
    for name, values in (("z_algorithm_string", char_alphabet), ("z_algorithm_vec", alphabet)):
        call(name, [values[0]] * n)
        call(name, [values[i % 2] for i in range(n)])
        call(name, [values[i % len(values)] for i in range(n)])
for _ in range(200):
    n = rng.randrange(65)
    call("z_algorithm_string", rng.choices(char_alphabet, k=n))
    call("z_algorithm_vec", rng.choices(alphabet, k=n))
