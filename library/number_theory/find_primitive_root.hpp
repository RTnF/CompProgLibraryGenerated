#pragma once
#include "factorize.hpp"
#include <cstdint>
#include <vector>

namespace cp {

// x * y mod p. Precondition: p >= 1.
inline std::uint64_t mul_mod_u128(std::uint64_t x, std::uint64_t y, std::uint64_t p) {
  return (std::uint64_t)((__uint128_t)x * y % p);
}

// x^e mod p. O(log e). Preconditions: p >= 2.
inline std::uint64_t pow_mod_u128(std::uint64_t x, std::uint64_t e, std::uint64_t p) {
  std::uint64_t r = 1;
  std::uint64_t b = x;
  while (e != 0) {
    if (e % 2 == 1) {
      r = mul_mod_u128(r, b, p);
    }
    b = mul_mod_u128(b, b, p);
    e = e / 2;
  }
  return r;
}

// Whether g is a primitive root of the prime p: g^0, ..., g^(p - 2) are different mod p. O(log(p)^2).
// Preconditions: 1 <= g < p, factors are the prime factors of p - 1 (with or without repetition).
inline bool is_primitive_root(std::uint64_t g, std::uint64_t p, const std::vector<std::uint64_t> &factors) {
  int k = factors.size();
  for (int i = 0; i < k; i++) {
    if (pow_mod_u128(g, (p - 1) / factors[i], p) == 1) {
      return false;
    }
  }
  return true;
}

// The least primitive root of the prime p < 2^63. The candidates 1, 2, ... are tested in this order, each in
// O(log(p)^2) time, after the factorization of p - 1 (cp::factorize).
inline std::uint64_t find_primitive_root(std::uint64_t p) {
  std::vector<std::uint64_t> factors = factorize(p - 1);
  std::uint64_t g = 1;
  while (!is_primitive_root(g, p, factors)) {
    g++;
  }
  return g;
}

} // namespace cp
