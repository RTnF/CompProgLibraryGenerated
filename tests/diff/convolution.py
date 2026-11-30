"""Commands for library/fps/convolution.hpp: the scalar helpers, convolution<998244353, long long> on both paths
(naive for min(n, m) <= 60, NTT above, around the transform sizes) and convolution_ll with signed values."""

import random


def call(name, *parts):
    return " ".join(["call", name, *map(str, parts)])


def vec(items):
    return [len(items), *items]


def commands():
    for x, n, m in ((3, 10, 7), (-5, 3, 11), (2, 0, 13), (7, 5, 1), (-(2**62), 2**62, 998244353),
                    (123456789, 10**18, 2**31 - 1), (0, 0, 2)):
        yield call("pow_mod_constexpr", x, n, m)
    for m in (2, 3, 5, 7, 13, 167772161, 469762049, 754974721, 998244353, 1000000007, 924844033):
        yield call("primitive_root_constexpr", m)
    for n in (1, 2, 3, 12, 2**31, 998244352, 2**32 - 1):
        yield call("countr_zero_constexpr", n)
    rng = random.Random(20261130)
    sizes = [(0, 0), (0, 3), (3, 0), (1, 1), (2, 3), (60, 60), (61, 61), (61, 4), (64, 65), (65, 64), (128, 1),
             (100, 29), (90, 40), (128, 129)]
    for n, m in sizes:
        a = [rng.randrange(-(2**62), 2**62) for _ in range(n)]
        b = [rng.choice((0, 1, -1, 998244352, 2**63 - 1, -(2**63))) if rng.random() < 0.2
             else rng.randrange(-(10**18), 10**18) for _ in range(m)]
        yield call("convolution_vec_vec", *vec(a), *vec(b))
    for n, m in sizes + [(70, 70), (97, 63)]:
        bound = 10**6
        a = [rng.randrange(-bound, bound + 1) for _ in range(n)]
        b = [rng.randrange(-bound, bound + 1) for _ in range(m)]
        yield call("convolution_ll", *vec(a), *vec(b))
    # products near the signed 64-bit limits (each output a single product)
    yield call("convolution_ll", *vec([3037000499, -3037000499]), *vec([3037000499]))
    yield call("convolution_ll", *vec([-(2**62)]), *vec([2]))


if __name__ == "__main__":
    for line in commands():
        print(line)
