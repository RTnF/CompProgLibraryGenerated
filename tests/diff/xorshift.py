"""Differential test commands for xorshift (verifier/diff_harness.py). Doubles are written as
<odd mantissa>p<exponent>, nan, inf or -inf."""
import random
from fractions import Fraction

rng = random.Random(20261112)


def dbl(x: float) -> str:
    if x != x:
        return "nan"
    if x in (float("inf"), float("-inf")):
        return "inf" if x > 0 else "-inf"
    if x == 0:
        return "0p0"
    q = Fraction(x)
    m, e = q.numerator, -(q.denominator.bit_length() - 1)
    while m % 2 == 0:
        m //= 2
        e += 1
    return f"{m}p{e}"


def invert(word: int) -> int:
    mask = 2**64 - 1
    shift = 9
    while shift < 64:
        word ^= word >> shift
        shift *= 2
    shift = 7
    while shift < 64:
        word = (word ^ (word << shift)) & mask
        shift *= 2
    return word


MAX = 1.7976931348623157e308
MIN = 2.2250738585072014e-308
DEN = 5e-324
INTERVALS = [(-MAX, MAX), (-MAX, MAX / 2), (MAX / 2, MAX), (-MIN, MIN), (-DEN, DEN), (0.0, DEN),
             (1.0, 1.0000000000000002), (-2.0, 3.0), (3.0, -2.0), (1.0, 1.0), (0.0, float("inf")),
             (float("nan"), 1.0), (float("-inf"), float("inf"))]
INTS = [(-2**31, 2**31 - 1), (-2**31, -2**31 + 1), (-5, 7), (0, 1), (-1, 2**31 - 1)]
LLS = [(-2**63, 2**63 - 1), (-2**63, -2**63 + 1), (-5, 7), (0, 1), (-1, 2**63 - 1)]

seeds = [0, 1, 2**64 - 1, 2**63] + [invert(w) for w in (1, 2**64 - 1, 2**64 - 2, 2**64 - 1025)]
seeds += [rng.randrange(2**64) for _ in range(60)]
lines = [f"new Xor64.init {s}" for s in seeds]
for k in range(len(seeds)):
    for _ in range(rng.randint(1, 3)):
        lines.append(f"do Xor64.get_ {k}")
    for mi, ma in rng.sample(INTS, 2):
        lines.append(f"do Xor64.get_int {k} {mi} {ma}")
    a, b = sorted(rng.sample(range(-2**31, 2**31), 2))
    lines.append(f"do Xor64.get_int {k} {a} {b}")
    for mi, ma in rng.sample(LLS, 2):
        lines.append(f"do Xor64.get_ll {k} {mi} {ma}")
    lines.append(f"do Xor64.get_double_0 {k}")
    for lo, hi in rng.sample(INTERVALS, 3):
        lines.append(f"do Xor64.get_double_real_real {k} {dbl(lo)} {dbl(hi)}")
    lo, hi = sorted([rng.uniform(-1e6, 1e6), rng.uniform(-1e6, 1e6)])
    lines.append(f"do Xor64.get_double_real_real {k} {dbl(lo)} {dbl(hi)}")
    lines.append(f"do Xor64.get_normal {k}")
print("\n".join(lines))
