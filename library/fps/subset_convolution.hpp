#pragma once
#include "bitwise_convolution.hpp"
#include <vector>

namespace cp {

// The number of elements of each subset S < n of {0, .., k - 1}: the number of one bits. Precondition: n >= 1.
inline std::vector<int> subset_sizes(int n) {
  std::vector<int> size(n, 0);
  for (int s = 1; s < n; s++) {
    size[s] = size[s / 2] + s % 2;
  }
  return size;
}

// For d = 0 .. k, the subset_zeta transform of the part of a on the subsets of d elements.
template <class T>
std::vector<std::vector<T>> ranked_zeta(const std::vector<T> &a, const std::vector<int> &size, int k) {
  int n = a.size();
  std::vector<std::vector<T>> res;
  for (int d = 0; d <= k; d++) {
    std::vector<T> x(n, T(0));
    for (int s = 0; s < n; s++) {
      if (size[s] == d) {
        x[s] = a[s];
      }
    }
    std::vector<T> y = subset_zeta(x);
    res.push_back(y);
  }
  return res;
}

// subset_convolution(a, b)[S] = sum of a[U] * b[S \ U] over U subset of S. The vectors have length n = 2^k and are
// indexed by bitmasks. T is a commutative ring (+, -, *; e.g. long long, cp::ModInt<p>).
// Preconditions: n = 2^k, k < 30, |a| = |b|. Time O(k^2 2^k), extra space O(k 2^k).
template <class T> std::vector<T> subset_convolution(const std::vector<T> &a, const std::vector<T> &b) {
  int n = a.size();
  std::vector<int> size = subset_sizes(n);
  int k = size[n - 1];
  std::vector<std::vector<T>> za = ranked_zeta(a, size, k);
  std::vector<std::vector<T>> zb = ranked_zeta(b, size, k);
  std::vector<T> res(n, T(0));
  for (int d = 0; d <= k; d++) {
    std::vector<T> x(n, T(0));
    for (int e = 0; e <= d; e++) {
      for (int s = 0; s < n; s++) {
        x[s] = x[s] + za[e][s] * zb[d - e][s];
      }
    }
    std::vector<T> y = subset_mobius(x);
    for (int s = 0; s < n; s++) {
      if (size[s] == d) {
        res[s] = y[s];
      }
    }
  }
  return res;
}

} // namespace cp
