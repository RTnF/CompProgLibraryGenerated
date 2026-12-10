#pragma once
#include <vector>

#include "sieve.hpp"

namespace cp {

// Sums over the divisors and over the multiples, and convolutions by gcd and lcm, of sequences a[1], .., a[n] (vectors
// of length n + 1). T is a commutative ring (+, -, *; e.g. long long, cp::ModInt<p>). The element 0 is not used: the
// transforms leave it as it is, and the convolutions return a[0] * b[0] there.
// Preconditions: 0 <= n < 2^31 - 2 (|a| = n + 1), |a| = |b|. Time O(n log log n), extra space O(n).

// divisor_zeta(a)[m] = sum of a[d] over the divisors d of m.
template <class T> std::vector<T> divisor_zeta(const std::vector<T> &a) {
  int n = int(a.size()) - 1;
  std::vector<T> b = a;
  Sieve sieve(n);
  std::vector<int> ps = sieve.primes();
  for (int p : ps) {
    int h = n / p;
    for (int k = 1; k <= h; k++) {
      b[k * p] = b[k * p] + b[k];
    }
  }
  return b;
}

// divisor_mobius: the inverse of divisor_zeta: divisor_zeta(divisor_mobius(a)) = a.
template <class T> std::vector<T> divisor_mobius(const std::vector<T> &a) {
  int n = int(a.size()) - 1;
  std::vector<T> b = a;
  Sieve sieve(n);
  std::vector<int> ps = sieve.primes();
  for (int p : ps) {
    int h = n / p;
    for (int k = h; k >= 1; k--) {
      b[k * p] = b[k * p] - b[k];
    }
  }
  return b;
}

// multiple_zeta(a)[m] = sum of a[k] over the multiples k <= n of m.
template <class T> std::vector<T> multiple_zeta(const std::vector<T> &a) {
  int n = int(a.size()) - 1;
  std::vector<T> b = a;
  Sieve sieve(n);
  std::vector<int> ps = sieve.primes();
  for (int p : ps) {
    int h = n / p;
    for (int k = h; k >= 1; k--) {
      b[k] = b[k] + b[k * p];
    }
  }
  return b;
}

// multiple_mobius: the inverse of multiple_zeta: multiple_zeta(multiple_mobius(a)) = a.
template <class T> std::vector<T> multiple_mobius(const std::vector<T> &a) {
  int n = int(a.size()) - 1;
  std::vector<T> b = a;
  Sieve sieve(n);
  std::vector<int> ps = sieve.primes();
  for (int p : ps) {
    int h = n / p;
    for (int k = 1; k <= h; k++) {
      b[k] = b[k] - b[k * p];
    }
  }
  return b;
}

// gcd_convolution(a, b)[m] = sum of a[i] b[j] over 1 <= i, j <= n with gcd(i, j) = m.
template <class T> std::vector<T> gcd_convolution(const std::vector<T> &a, const std::vector<T> &b) {
  int len = a.size();
  std::vector<T> fa = multiple_zeta(a);
  std::vector<T> fb = multiple_zeta(b);
  for (int i = 0; i < len; i++) {
    fa[i] = fa[i] * fb[i];
  }
  return multiple_mobius(fa);
}

// lcm_convolution(a, b)[m] = sum of a[i] b[j] over 1 <= i, j <= n with lcm(i, j) = m (an lcm above n is dropped).
template <class T> std::vector<T> lcm_convolution(const std::vector<T> &a, const std::vector<T> &b) {
  int len = a.size();
  std::vector<T> fa = divisor_zeta(a);
  std::vector<T> fb = divisor_zeta(b);
  for (int i = 0; i < len; i++) {
    fa[i] = fa[i] * fb[i];
  }
  return divisor_mobius(fa);
}

} // namespace cp
