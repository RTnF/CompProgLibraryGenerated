"""Differential commands for the generated AhoCorasick model: random small pattern sets over both overloads.
A vector is its length and its elements; a string is its length and its char values."""
import random

rng = random.Random(20261209)


def vec(xs):
    return " ".join(map(str, [len(xs), *xs]))


def vecs(ps):
    return " ".join([str(len(ps)), *[vec(p) for p in ps]])


k = 0
fixed = [(2, [[], [0], [0, 0], [0], [1, 0, 1]], [0, 0, 1, 1, 0]), (3, [], [0, 1, 2]), (1, [[0, 0]], [])]
for sigma, ps, text in fixed:
    print(f"new AhoCorasick.init_int_vec {sigma} {vecs(ps)}")
    print(f"do AhoCorasick.count_all_vec {k} {vec(text)}")
    k += 1
for _ in range(80):
    sigma = rng.randint(1, 5)
    ps = [[rng.randrange(sigma) for _ in range(rng.randint(0, 5))] for _ in range(rng.randint(0, 8))]
    print(f"new AhoCorasick.init_int_vec {sigma} {vecs(ps)}")
    for _ in range(2):
        text = [rng.randrange(sigma) for _ in range(rng.randint(0, 25))]
        print(f"do AhoCorasick.count_all_vec {k} {vec(text)}")
    k += 1
for _ in range(60):
    sigma = rng.randint(1, 5)
    base = rng.choice([97, 48, 65, -128, 0])
    ps = [[base + rng.randrange(sigma) for _ in range(rng.randint(0, 5))] for _ in range(rng.randint(0, 8))]
    print(f"new AhoCorasick.init_vec_int_int {vecs(ps)} {base} {sigma}")
    for _ in range(2):
        text = [base + rng.randrange(sigma) for _ in range(rng.randint(0, 25))]
        print(f"do AhoCorasick.count_all_string {k} {vec(text)}")
    k += 1
