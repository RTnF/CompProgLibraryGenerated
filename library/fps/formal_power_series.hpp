#pragma once
#include <utility>
#include <vector>

#include "../modint/modint.hpp"
#include "convolution.hpp"

namespace cp {

// Formal power series f = f[0] + f[1] x + .. (coefficients past the end are 0) modulo x^n over mint = ModInt<m>: the result
// has n coefficients. Newton iteration with the NTT convolution, O(n log n).
// Preconditions: m is an odd prime below 2^31, n >= 1, and m - 1 is divisible by 2 * 2^ceil(log2 n)
// (for m = 998244353: n <= 2^22). f is not empty.

// 1 / f mod x^n. Precondition: f[0] != 0.
template <class mint> std::vector<mint> fps_inv(const std::vector<mint> &f, int n) {
  int nf = f.size();
  std::vector<mint> g(1);
  g[0] = f[0].inv();
  int l = 1;  // g = 1 / f mod x^l
  while (l < n) {
    std::vector<mint> a(2 * l);
    for (int i = 0; i < 2 * l; i++) {
      if (i < nf) {
        a[i] = f[i];
      }
    }
    std::vector<mint> g1 = g;
    std::vector<mint> e = convolution(std::move(a), std::move(g1));
    std::vector<mint> d(2 * l);  // 2 - f g
    for (int i = 0; i < 2 * l; i++) {
      d[i] = mint() - e[i];
    }
    d[0] = d[0] + mint(2);
    std::vector<mint> g2 = g;
    g = convolution(std::move(g2), std::move(d));
    l *= 2;
    g.resize(l);
  }
  g.resize(n);
  return g;
}

// log f mod x^n: the series with constant term 0 whose derivative is f' / f. Precondition: f[0] = 1.
template <class mint> std::vector<mint> fps_log(const std::vector<mint> &f, int n) {
  int nf = f.size();
  std::vector<mint> g = fps_inv(f, n);
  std::vector<mint> d(n);  // f'
  for (int i = 1; i < n; i++) {
    if (i < nf) {
      d[i - 1] = f[i] * mint(i);
    }
  }
  std::vector<mint> c = convolution(std::move(d), std::move(g));
  std::vector<mint> iv(n);  // iv[i] = 1 / i, from m = (m / i) i + m % i
  std::vector<mint> res(n);
  int m = mint::mod();
  for (int i = 1; i < n; i++) {
    if (i == 1) {
      iv[i] = mint(1);
    } else {
      iv[i] = mint() - mint(m / i) * iv[m % i];
    }
    res[i] = c[i - 1] * iv[i];
  }
  return res;
}

// exp f mod x^n: the series g with constant term 1 and g' = f' g. Precondition: f[0] = 0.
template <class mint> std::vector<mint> fps_exp(const std::vector<mint> &f, int n) {
  int nf = f.size();
  std::vector<mint> g(1);
  g[0] = mint(1);
  int l = 1;  // g = exp f mod x^l
  while (l < n) {
    std::vector<mint> d = fps_log(g, 2 * l);  // becomes 1 + f - log g
    for (int i = 0; i < 2 * l; i++) {
      if (i < nf) {
        d[i] = f[i] - d[i];
      } else {
        d[i] = mint() - d[i];
      }
    }
    d[0] = d[0] + mint(1);
    std::vector<mint> g2 = g;
    g = convolution(std::move(g2), std::move(d));
    l *= 2;
    g.resize(l);
  }
  g.resize(n);
  return g;
}

} // namespace cp
