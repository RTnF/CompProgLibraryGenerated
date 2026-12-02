"""Differential commands for the generated Sieve model: small tables, every query on them."""

objects = [0, 1, 2, 30, 97]
for n in objects:
    print(f"new Sieve.init {n}")
for k, n in enumerate(objects):
    print(f"do Sieve.size_ {k}")
    print(f"do Sieve.primes {k}")
    for x in range(0, n + 1):
        print(f"do Sieve.is_prime {k} {x}")
    for x in range(2, n + 1):
        print(f"do Sieve.spf {k} {x}")
    for x in range(1, n + 1):
        print(f"do Sieve.factorize {k} {x}")
