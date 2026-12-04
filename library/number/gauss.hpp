#pragma once
#include <utility>
#include <vector>

namespace cp {

// Gaussian elimination over a field T (a modint with a prime modulus, ...).
// determinant(a): det of the n x n matrix a. matrix_rank(a): rank of the n x m matrix a (O(n m min(n, m))).
// linear_solve(a, b): one x with a x = b for the n x m matrix a (free variables 0), or an empty vector when there is
// none (for m = 0 or n = 0, where the column count is unknown, the result is empty).
// Preconditions: every row of a has the same length; b.size() == a.size(); T is a field (1 / x for x != 0).
// Time O(n m min(n, m)) (O(n^3) for the determinant).
template <class T> T determinant(std::vector<std::vector<T>> a) {
  int n = a.size();
  T det = T(1);
  for (int c = 0; c < n; c++) {
    int p = c;
    while (p < n && a[p][c] == T(0)) {
      p++;
    }
    if (p == n) {
      return T(0);
    }
    std::swap(a[p], a[c]);
    det = p != c ? -det : det;
    det = det * a[c][c];
    T inv = T(1) / a[c][c];
    for (int r = c + 1; r < n; r++) {
      T f = a[r][c] * inv;
      for (int k = c; k < n; k++) {
        a[r][k] = a[r][k] - f * a[c][k];
      }
    }
  }
  return det;
}

template <class T> int matrix_rank(std::vector<std::vector<T>> a) {
  // The elimination of linear_solve with the right-hand side 0; the rank is the number of pivots.
  int n = a.size();
  int m = n == 0 ? 0 : a[0].size();
  std::vector<T> b(n, T(0));
  std::vector<int> piv;
  int rk = 0;
  int c = 0;
  while (c < m && rk < n) {
    int p = rk;
    while (p < n && a[p][c] == T(0)) {
      p++;
    }
    if (p < n) {
      std::swap(a[p], a[rk]);
      std::swap(b[p], b[rk]);
      T inv = T(1) / a[rk][c];
      for (int k = c; k < m; k++) {
        a[rk][k] = a[rk][k] * inv;
      }
      b[rk] = b[rk] * inv;
      for (int r = 0; r < n; r++) {
        if (r != rk) {
          T f = a[r][c];
          for (int k = c; k < m; k++) {
            a[r][k] = a[r][k] - f * a[rk][k];
          }
          b[r] = b[r] - f * b[rk];
        }
      }
      piv.push_back(c);
      rk++;
    }
    c++;
  }
  return rk;
}

template <class T> std::vector<T> linear_solve(std::vector<std::vector<T>> a, std::vector<T> b) {
  int n = a.size();
  int m = n == 0 ? 0 : a[0].size();
  std::vector<int> piv;
  int rk = 0;
  int c = 0;
  while (c < m && rk < n) {
    int p = rk;
    while (p < n && a[p][c] == T(0)) {
      p++;
    }
    if (p < n) {
      std::swap(a[p], a[rk]);
      std::swap(b[p], b[rk]);
      T inv = T(1) / a[rk][c];
      for (int k = c; k < m; k++) {
        a[rk][k] = a[rk][k] * inv;
      }
      b[rk] = b[rk] * inv;
      for (int r = 0; r < n; r++) {
        if (r != rk) {
          T f = a[r][c];
          for (int k = c; k < m; k++) {
            a[r][k] = a[r][k] - f * a[rk][k];
          }
          b[r] = b[r] - f * b[rk];
        }
      }
      piv.push_back(c);
      rk++;
    }
    c++;
  }
  for (int r = rk; r < n; r++) {
    if (b[r] != T(0)) {
      return {};
    }
  }
  std::vector<T> x(m, T(0));
  for (int i = 0; i < rk; i++) {
    x[piv[i]] = b[i];
  }
  return x;
}

}  // namespace cp
