"""Exercise all suffix array overloads on repeated runs and mixed alphabets."""

import random
import sys


def call(name, items, *args):
    print("call", name, len(items), *items, *args)


kind = sys.argv[1] if len(sys.argv) > 1 else "i32"
alphabet = {
    "i32": (-(1 << 31), -1, 0, 1, (1 << 31) - 1),
    "u32": (0, 1, (1 << 31), (1 << 32) - 1),
    "i64": (-(1 << 63), -1, 0, 1, (1 << 63) - 1),
    "u64": (0, 1, (1 << 63), (1 << 64) - 1),
}[kind]
bytes_signed = (-128, 0, 127, -1, 1, -2)
rng = random.Random(704)
for n in (0, 1, 2, 3, 4, 7, 8, 15, 16, 31, 32, 63, 64):
    for k in (1, 2, 3, len(alphabet)):
        call("suffix_array_vec", [alphabet[i % k] for i in range(n)])
        call("suffix_array_vec_int", [i % k for i in range(n)], k - 1)
        call("suffix_array_string", [bytes_signed[i % k] for i in range(n)])
for _ in range(170):
    n = rng.randrange(65)
    upper = rng.randrange(22)
    call("suffix_array_vec", rng.choices(alphabet, k=n))
    call("suffix_array_vec_int", rng.choices(range(upper + 1), k=n), upper)
    call("suffix_array_string", rng.choices(bytes_signed, k=n))
