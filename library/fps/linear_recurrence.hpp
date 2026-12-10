#pragma once
#include <utility>
#include <vector>

#include "../modint/modint.hpp"
#include "convolution.hpp"

namespace cp {

// The coefficient of x^k in P(x) / Q(x) (Bostan and Mori): P = p[0] + p[1] x + .., Q = q[0] + q[1] x + ...
// Preconditions: q[0] != 0, k >= 0, p and q are not empty, mint = ModInt<m> for a prime m below 2^31 such that m - 1 is
// divisible by 2 * 2^ceil(log2 N), N = max(|p|, |q|) (for m = 998244353: N <= 2^22). O(N log N log k).
template <class mint> mint bostan_mori(const std::vector<mint> &p0, const std::vector<mint> &q0, long long k) {
  std::vector<mint> p = p0;
  std::vector<mint> q = q0;
  while (k > 0) {
    // P(x) / Q(x) = P(x) Q(-x) / (Q(x) Q(-x)), whose denominator has only even powers
    int nq = q.size();
    std::vector<mint> r(nq);
    for (int i = 0; i < nq; i++) {
      if (i % 2 == 0) {
        r[i] = q[i];
      } else {
        r[i] = mint() - q[i];
      }
    }
    std::vector<mint> r2 = r;
    std::vector<mint> p2 = p;
    std::vector<mint> q2 = q;
    std::vector<mint> u = convolution(std::move(p2), std::move(r2));
    std::vector<mint> v = convolution(std::move(q2), std::move(r));
    int nu = u.size();
    int b = k % 2;
    int np = (nu + 1) / 2;
    p = std::vector<mint>(np);
    for (int i = 0; i < np; i++) {
      if (2 * i + b < nu) {
        p[i] = u[2 * i + b];
      }
    }
    q = std::vector<mint>(nq);
    for (int i = 0; i < nq; i++) {
      q[i] = v[2 * i];
    }
    k /= 2;
  }
  return p[0] * q[0].inv();
}

// a_k for the sequence with a_n = c[0] a_{n-1} + c[1] a_{n-2} + .. + c[d-1] a_{n-d} (n >= d = |c|) whose first terms are
// a[0], .., a[d-1]. Preconditions: |a| >= d, k >= 0, and those of bostan_mori for N = d + 1. O(d log d log k).
template <class mint> mint linear_recurrence(const std::vector<mint> &a, const std::vector<mint> &c, long long k) {
  int d = c.size();
  if (d == 0) {
    return mint();
  }
  std::vector<mint> q(d + 1);  // 1 - c[0] x - .. - c[d-1] x^d
  q[0] = mint(1);
  for (int i = 0; i < d; i++) {
    q[i + 1] = mint() - c[i];
  }
  std::vector<mint> f = a;
  f.resize(d);
  std::vector<mint> q2 = q;
  std::vector<mint> p = convolution(std::move(f), std::move(q2));
  p.resize(d);
  return bostan_mori(p, q, k);
}

} // namespace cp
