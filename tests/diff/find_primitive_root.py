"""Differential test commands for find_primitive_root (verifier/diff_harness.py): all small primes."""
primes = [p for p in range(2, 300) if all(p % d for d in range(2, p))] + [998244353, 1000000007]
lines = [f"call find_primitive_root {p}" for p in primes]
for x, e, p in ((3, 10**18, 998244353), (2**63, 2**64 - 1, 2**64 - 59), (0, 0, 2), (5, 0, 7)):
    lines.append(f"call pow_mod_u128 {x} {e} {p}")
lines.append("call is_primitive_root 3 7 2 2 3")
lines.append("call is_primitive_root 2 7 2 2 3")
lines.append("call is_primitive_root 1 2 0")
print("\n".join(lines))
