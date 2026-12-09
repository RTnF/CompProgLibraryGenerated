"""Differential test commands for isqrt / iroot_le / iroot (verifier/diff_harness.py): boundaries r^k and r^k - 1,
the extremes of 64 bit, and random values."""
import random

rng = random.Random(20261209)
M = 2**64 - 1
lines = []
ns = [0, 1, 2, 3, 4, 8, 15, 16, 17, 2**32 - 1, 2**32, (2**32 - 1) ** 2, (2**32 - 1) ** 2 - 1, 2**63, M, M - 1]
ns += [rng.randint(0, M) for _ in range(30)] + [rng.randint(0, 10**6) for _ in range(20)]
for n in ns:
    lines.append(f"call isqrt {n}")
for k in [1, 2, 3, 4, 5, 7, 13, 31, 32, 63, 64, 65, 1000]:
    for n in ns[:16] + [rng.randint(0, M) for _ in range(6)]:
        lines.append(f"call iroot {n} {k}")
    for r in [2, 3, 10, 255]:
        if k < 64 and r**k <= M:
            lines.append(f"call iroot {r**k} {k}")
            lines.append(f"call iroot {r**k - 1} {k}")
for _ in range(60):
    k = rng.randint(1, 40)
    lines.append(f"call iroot_le {rng.randint(0, 300)} {k} {rng.randint(0, M)}")
lines.append(f"call iroot_le 1 100000 {M}")
lines.append(f"call iroot_le 0 100000 0")
print("\n".join(lines))
