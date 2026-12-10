#pragma once
#include "fenwick_tree.hpp"
#include <vector>

namespace cp {

// Fenwick tree over a table A of h rows and w columns: point addition and sums over rectangles. T is a commutative
// group (+, -, T() = 0; e.g. long long, cp::ModInt<p>; sum over [0, i) x [0, j) and add need no subtraction).
// Preconditions: 0 <= h, w < 2^31 - 2; for sum, 0 <= i1 <= i2 <= h and 0 <= j1 <= j2 <= w; for add, 0 <= i < h and
// 0 <= j < w; every intermediate sum fits in T.
template <class T = long long> class FenwickTree2D {
  std::vector<FenwickTree<T>> rows; // 1-indexed; rows[k] is the tree of the sums of the rows [k - lowbit(k), k)

public:
  // h x w zeros, O(h w)
  FenwickTree2D(int h, int w) {
    for (int i = 0; i <= h; i++) {
      FenwickTree<T> row(w);
      rows.push_back(row);
    }
  }

  // the table a of h rows of the same length w, O(h w)
  FenwickTree2D(const std::vector<std::vector<T>> &a) {
    int h = a.size();
    std::vector<std::vector<T>> b;
    std::vector<T> unused;
    b.push_back(unused);
    for (int i = 0; i < h; i++) {
      std::vector<T> line = a[i];
      b.push_back(line);
    }
    // b[k] becomes the sum of the rows [k - lowbit(k), k) of a
    for (int i = 1; i < h; i++) {
      int k = i + (i & -i);
      if (k <= h) {
        int w = b[i].size();
        for (int j = 0; j < w; j++) {
          b[k][j] = b[k][j] + b[i][j];
        }
      }
    }
    for (int i = 0; i <= h; i++) {
      std::vector<T> line = b[i];
      FenwickTree<T> row(line);
      rows.push_back(row);
    }
  }

  // sum of A[0, i) x [0, j), O(log h log w)
  T sum(int i, int j) const {
    T s = 0;
    for (; i > 0; i -= (i & -i)) {
      s += rows[i].sum(j);
    }
    return s;
  }

  // sum of A[i1, i2) x [j1, j2), O(log h log w)
  T sum(int i1, int j1, int i2, int j2) const { return sum(i2, j2) - sum(i1, j2) - sum(i2, j1) + sum(i1, j1); }

  // A[i][j] += x, O(log h log w)
  void add(int i, int j, T x) {
    i++;
    for (; i < (int)rows.size(); i += (i & -i)) {
      rows[i].add(j, x);
    }
  }
};

} // namespace cp
