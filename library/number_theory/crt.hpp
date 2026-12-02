#pragma once
#include <utility>
#include <vector>
#include "inv_gcd.hpp"

namespace cp {

// Chinese remainder theorem (the AtCoder Library's crt). For r.size() == m.size() == n, returns (y, z) such that the
// solutions x of x == r[i] (mod m[i]) for all i are exactly the x with x == y (mod z), where z = lcm(m) and 0 <= y < z
// (for n == 0: (0, 1)); returns (0, 0) when there is no solution.
// Preconditions: r.size() == m.size(), every m[i] >= 1, lcm(m) < 2^63, n < 2^31.
// Time O(n log lcm(m)), extra space O(1).
inline std::pair<long long, long long> crt(const std::vector<long long> &r, const std::vector<long long> &m) {
  int n = r.size();
  long long r0 = 0;
  long long m0 = 1;
  for (int i = 0; i < n; i++) {
    long long r1 = safe_mod(r[i], m[i]);
    long long m1 = m[i];
    if (m0 < m1) {
      long long tr = r0;
      r0 = r1;
      r1 = tr;
      long long tm = m0;
      m0 = m1;
      m1 = tm;
    }
    if (m0 % m1 == 0) {
      if (r0 % m1 != r1) {
        return {0, 0};
      }
      continue;
    }
    // m1 < m0 and m1 does not divide m0. inv_gcd gives g = gcd(m0, m1) and im * m0 == g (mod m1).
    std::pair<long long, long long> gi = inv_gcd(m0, m1);
    long long g = gi.first;
    long long im = gi.second;
    long long u1 = m1 / g;
    if ((r1 - r0) % g != 0) {
      return {0, 0};
    }
    // |x| < u1 and u1 * u1 <= lcm, so x * m0 and the new m0 = lcm(m0, m1) fit.
    long long x = (r1 - r0) / g % u1 * im % u1;
    r0 += x * m0;
    m0 *= u1;
    if (r0 < 0) {
      r0 += m0;
    }
  }
  return {r0, m0};
}

} // namespace cp
