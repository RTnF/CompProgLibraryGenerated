#pragma once
#include <bit>
#include <cassert>
#include <vector>

namespace cp {

// For an array of indexed values, product(l, r).index gives the leftmost minimum.
template <class T> struct LeftmostArgMin {
  T value;
  int index;

  LeftmostArgMin() : value(T()), index(-1) {}
  LeftmostArgMin(T value_, int index_) : value(value_), index(index_) {}

  static LeftmostArgMin e() { return LeftmostArgMin(); }

  friend LeftmostArgMin op(const LeftmostArgMin &a, const LeftmostArgMin &b) {
    if (a.index == -1) return b;
    if (b.index == -1) return a;
    if (b.value < a.value) return b;
    if (a.value < b.value) return a;
    if (b.index < a.index) return b;
    return a;
  }
};

// Static half-open range products. M::e() is the identity, op is found by ADL.
template <class M> class DisjointSparseTable {
  int n;
  std::vector<M> values;
  std::vector<std::vector<M>> table;

  static std::vector<M> build_row(const std::vector<M> &v, long long half) {
    int size = v.size();
    std::vector<M> row = v;
    for (int i = size - 2; i >= 0; --i) {
      if ((i / half) % 2 == 0 && i / half == (i + 1) / half) {
        row[i] = op(v[i], row[i + 1]);
      }
    }
    for (int i = 1; i < size; ++i) {
      if ((i / half) % 2 != 0 && i / half == (i - 1) / half) {
        row[i] = op(row[i - 1], v[i]);
      }
    }
    return row;
  }

public:
  explicit DisjointSparseTable(const std::vector<M> &v) : n(v.size()), values(v) {
    assert(v.size() <= 2147483647);
    if (n <= 1) return;
    int levels = std::bit_width(static_cast<unsigned long long>(n - 1));
    for (int k = 0; k < levels; ++k) {
      table.push_back(build_row(v, 1LL << k));
    }
  }

  M product(int l, int r) const {
    assert(0 <= l && l <= r && r <= n);
    if (l == r) return M::e();
    int last = r - 1;
    if (l == last) return values[l];
    int k = std::bit_width(static_cast<unsigned long long>(l) ^
                           static_cast<unsigned long long>(last)) - 1;
    return op(table[k][l], table[k][last]);
  }
};

} // namespace cp
