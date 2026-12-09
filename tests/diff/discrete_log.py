"""Differential test commands for discrete_log (verifier/diff_harness.py): all small moduli exhaustively for a few
bases, random non-coprime cases, solvable targets x^k mod m, moduli up to 10^6 (the C++ test covers moduli near 2^31), and the inner parts
(discrete_log_pow, discrete_log_giant on sorted tables)."""
import random

rng = random.Random(20261209)
lines = []
for m in range(1, 13):
    for x in range(0, m + 1):
        for y in range(0, m + 1):
            lines.append(f"call discrete_log {x} {y} {m}")
for _ in range(150):
    m = rng.randint(1, 3000)
    x = rng.randint(0, 3 * m)
    y = pow(x, rng.randint(0, 80), m) if rng.random() < 0.6 else rng.randint(0, 2 * m)
    lines.append(f"call discrete_log {x} {y} {m}")
for m in [999983, 1 << 20, 1000000]:
    for _ in range(2):
        x = rng.randint(0, m - 1)
        y = pow(x, rng.randint(0, m), m) if rng.random() < 0.7 else rng.randint(0, m - 1)
        lines.append(f"call discrete_log {x} {y} {m}")
for _ in range(60):
    m = rng.randint(1, (1 << 31) - 1)
    lines.append(f"call discrete_log_pow {rng.randint(0, m - 1)} {rng.randint(0, 1 << 40)} {m}")
for _ in range(60):
    m = rng.randint(1, 500)
    s = 1
    while s * s < m:
        s += 1
    x, y = rng.randint(0, m - 1), rng.randint(0, m - 1)
    baby = sorted((y * pow(x, j, m) % m) * 65536 + j for j in range(s))
    lines.append(" ".join(map(str, ["call discrete_log_giant", len(baby), *baby, x, y, m, s, pow(x, 32, m)])))
print("\n".join(lines))
