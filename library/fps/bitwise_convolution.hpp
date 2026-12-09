#pragma once
#include <vector>

namespace cp {

// Transforms and convolutions over the subsets of {0, .., k - 1}, a vector of length n = 2^k indexed by bitmasks.
// T is a commutative ring (+, -, *; e.g. long long, cp::ModInt<p>); xor_convolution also divides by n once
// (T(1) / T(n): a field with n invertible, e.g. cp::ModInt<p> with p odd). Preconditions: n = 2^k, k < 30, |a| = |b|.
// Time O(k 2^k) each (xor_convolution also one division), extra space O(2^k).

// subset_zeta(a)[S] = sum of a[T] over T subset of S.
template <class T> std::vector<T> subset_zeta(const std::vector<T> &a) {
  int n = a.size();
  std::vector<T> b = a;
  for (int w = 1; w < n; w *= 2) {
    for (int s = 0; s < n; s++) {
      if ((s & w) != 0) {
        b[s] = b[s] + b[s ^ w];
      }
    }
  }
  return b;
}

// subset_mobius(a)[S] = sum of (-1)^|S \ T| a[T] over T subset of S (the inverse of subset_zeta).
template <class T> std::vector<T> subset_mobius(const std::vector<T> &a) {
  int n = a.size();
  std::vector<T> b = a;
  for (int w = 1; w < n; w *= 2) {
    for (int s = 0; s < n; s++) {
      if ((s & w) != 0) {
        b[s] = b[s] - b[s ^ w];
      }
    }
  }
  return b;
}

// superset_zeta(a)[S] = sum of a[T] over T superset of S (T < n).
template <class T> std::vector<T> superset_zeta(const std::vector<T> &a) {
  int n = a.size();
  std::vector<T> b = a;
  for (int w = 1; w < n; w *= 2) {
    for (int s = 0; s < n; s++) {
      if ((s & w) == 0) {
        b[s] = b[s] + b[s ^ w];
      }
    }
  }
  return b;
}

// superset_mobius(a)[S] = sum of (-1)^|T \ S| a[T] over T superset of S (the inverse of superset_zeta).
template <class T> std::vector<T> superset_mobius(const std::vector<T> &a) {
  int n = a.size();
  std::vector<T> b = a;
  for (int w = 1; w < n; w *= 2) {
    for (int s = 0; s < n; s++) {
      if ((s & w) == 0) {
        b[s] = b[s] - b[s ^ w];
      }
    }
  }
  return b;
}

// walsh_hadamard(a)[S] = sum of (-1)^|S & T| a[T] over all T.
template <class T> std::vector<T> walsh_hadamard(const std::vector<T> &a) {
  int n = a.size();
  std::vector<T> b = a;
  for (int w = 1; w < n; w *= 2) {
    for (int s = 0; s < n; s++) {
      if ((s & w) == 0) {
        T u = b[s];
        T v = b[s ^ w];
        b[s] = u + v;
        b[s ^ w] = u - v;
      }
    }
  }
  return b;
}

// or_convolution(a, b)[S] = sum of a[U] b[V] over U | V = S.
template <class T> std::vector<T> or_convolution(const std::vector<T> &a, const std::vector<T> &b) {
  int n = a.size();
  std::vector<T> fa = subset_zeta(a);
  std::vector<T> fb = subset_zeta(b);
  for (int s = 0; s < n; s++) {
    fa[s] = fa[s] * fb[s];
  }
  return subset_mobius(fa);
}

// and_convolution(a, b)[S] = sum of a[U] b[V] over U & V = S.
template <class T> std::vector<T> and_convolution(const std::vector<T> &a, const std::vector<T> &b) {
  int n = a.size();
  std::vector<T> fa = superset_zeta(a);
  std::vector<T> fb = superset_zeta(b);
  for (int s = 0; s < n; s++) {
    fa[s] = fa[s] * fb[s];
  }
  return superset_mobius(fa);
}

// xor_convolution(a, b)[S] = sum of a[U] b[V] over U ^ V = S.
template <class T> std::vector<T> xor_convolution(const std::vector<T> &a, const std::vector<T> &b) {
  int n = a.size();
  std::vector<T> fa = walsh_hadamard(a);
  std::vector<T> fb = walsh_hadamard(b);
  for (int s = 0; s < n; s++) {
    fa[s] = fa[s] * fb[s];
  }
  std::vector<T> c = walsh_hadamard(fa);
  T inv = T(1) / T(n);
  for (int s = 0; s < n; s++) {
    c[s] = c[s] * inv;
  }
  return c;
}

} // namespace cp
