"""Generate suffix arrays independently for the C++ and Lean LCP inputs."""

import random
import sys


def call(name, items, suffix_order):
    sa = sorted(range(len(items)), key=lambda i: suffix_order[i:])
    print("call", name, len(items), *items, len(sa), *sa)


kind = sys.argv[1] if len(sys.argv) > 1 else "i32"
alphabet = {
    "i32": (-(1 << 31), -1, 0, 1, (1 << 31) - 1),
    "u32": (0, 1, (1 << 31), (1 << 32) - 1),
    "i64": (-(1 << 63), -1, 0, 1, (1 << 63) - 1),
    "u64": (0, 1, (1 << 63), (1 << 64) - 1),
}[kind]
byte_alphabet = (-128, 0, -1, 127)
rng = random.Random(703)
for n in (1, 2, 3, 4, 5, 7, 8, 15, 16, 31, 32, 63, 64, 255):
    for values in (byte_alphabet, alphabet):
        string = values is byte_alphabet
        name = "lcp_array_string_vec" if string else "lcp_array_vec_vec"
        for items in ([values[0]] * n, [values[i % 2] for i in range(n)], rng.choices(values, k=n)):
            call(name, items, bytes(x % 256 for x in items) if string else items)
for _ in range(200):
    n = rng.randrange(1, 65)
    chars = rng.choices(byte_alphabet, k=n)
    items = rng.choices(alphabet, k=n)
    call("lcp_array_string_vec", chars, bytes(x % 256 for x in chars))
    call("lcp_array_vec_vec", items, items)
