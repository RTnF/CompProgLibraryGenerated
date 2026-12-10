#pragma once
#include <optional>

namespace cp {

// x^e mod p for 0 <= x < p < 2^31 and e >= 0. O(log e).
inline long long mod_sqrt_pow(long long x, long long e, long long p) {
  long long r = 1 % p;
  long long b = x;
  while (e > 0) {
    if (e % 2 == 1) {
      r = r * b % p;
    }
    b = b * b % p;
    e /= 2;
  }
  return r;
}

// A square root of a modulo the prime p: x with x^2 = a (mod p) and 0 <= x < p; nullopt when there is none.
// Tonelli and Shanks without randomness: O(log^2 p + g log p) for the least quadratic nonresidue g of p, which is
// found by trying 2, 3, ... (g is small: O(log^2 p) under the generalized Riemann hypothesis).
// Preconditions: p is a prime, p < 2^31; a is any integer.
inline std::optional<long long> mod_sqrt(long long a, long long p) {
  a = (a % p + p) % p;
  if (a == 0 || p == 2) {
    return std::optional<long long>(a);
  }
  long long h = (p - 1) / 2;
  if (mod_sqrt_pow(a, h, p) != 1) {
    return std::optional<long long>();
  }
  // p - 1 = q 2^(e + 1) for an odd q
  long long q = h;
  int e = 0;
  while (q % 2 == 0) {
    q /= 2;
    e++;
  }
  long long z = 2;
  while (mod_sqrt_pow(z, h, p) == 1) {
    z++;
  }
  // r^2 = a t, t^(2^e) = 1, c^(2^e) = -1
  long long c = mod_sqrt_pow(z, q, p);
  long long r = mod_sqrt_pow(a, (q + 1) / 2, p);
  long long t = mod_sqrt_pow(a, q, p);
  while (e > 0) {
    e--;
    long long u = t;
    for (int i = 0; i < e; i++) {
      u = u * u % p;
    }
    long long c2 = c * c % p;
    if (u != 1) {
      r = r * c % p;
      t = t * c2 % p;
    }
    c = c2;
  }
  return std::optional<long long>(r);
}

} // namespace cp
