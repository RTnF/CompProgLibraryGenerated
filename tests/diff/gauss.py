"""Differential commands for the generated Gauss models with T = cp::ModInt<998244353>: small random matrices with
many zeros (rank deficient, singular, inconsistent systems)."""
import random

P = 998244353
rng = random.Random(20261204)


def call(name, *items):
    print("call", name, *items)


def mat(rows, cols, zero_rate):
    a = []
    for _ in range(rows):
        a.append([0 if rng.random() < zero_rate else rng.choice([1, 2, 3, P - 1, rng.randrange(P)]) for _ in range(cols)])
    return a


def enc(a):
    return [len(a)] + sum(([len(r)] + r for r in a), [])


for _ in range(300):
    n = rng.randint(0, 5)
    z = rng.choice([0.0, 0.3, 0.6, 0.9])
    call("determinant", *enc(mat(n, n, z)))
    m = rng.randint(1, 5) if n > 0 else 0
    a = mat(n, m, z)
    call("matrix_rank", *enc(a))
    if n > 0:
        if rng.random() < 0.5 and m > 0:
            x = [rng.randrange(3) for _ in range(m)]
            b = [sum(a[i][j] * x[j] for j in range(m)) % P for i in range(n)]
        else:
            b = [0 if rng.random() < z else rng.randrange(P) for _ in range(n)]
        call("linear_solve", *enc(a), n, *b)
