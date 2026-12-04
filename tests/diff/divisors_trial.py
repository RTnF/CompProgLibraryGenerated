"""Differential test commands for divisors_trial (verifier/diff_harness.py): small values, prime powers, highly composite
numbers and primes (kept below 10^7 so that the O(sqrt n) model runs fast)."""
import random

rng = random.Random(20261204)
values = list(range(1, 300)) + [2 ** k for k in range(1, 24)] + [3 ** 14, 720720, 5040, 9999991]
values += [rng.randrange(1, 10 ** 7) for _ in range(60)]
print("\n".join(f"call divisors_trial {v}" for v in values))
