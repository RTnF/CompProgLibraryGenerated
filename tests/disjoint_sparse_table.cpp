#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/segment_tree/disjoint_sparse_table.hpp"

#include <algorithm>
#include <array>
#include <cassert>
#include <climits>
#include <random>
#include <vector>

struct Matrix {
  std::array<int, 4> entries;

  static Matrix e() { return {{1, 0, 0, 1}}; }
  bool operator==(const Matrix &) const = default;
  friend Matrix op(const Matrix &a, const Matrix &b) {
    return {{(a.entries[0] * b.entries[0] + a.entries[1] * b.entries[2]) % 101,
             (a.entries[0] * b.entries[1] + a.entries[1] * b.entries[3]) % 101,
             (a.entries[2] * b.entries[0] + a.entries[3] * b.entries[2]) % 101,
             (a.entries[2] * b.entries[1] + a.entries[3] * b.entries[3]) % 101}};
  }
};

struct Sum {
  long long value;
  static Sum e() { return {0}; }
  friend Sum op(Sum a, Sum b) { return {a.value + b.value}; }
};

int main() {
  assert(cp::LeftmostArgMin<int>().index == -1);
  std::mt19937 rng(701);
  for (int n : {0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 33, 63, 64, 65, 129}) {
    std::vector<Matrix> matrices;
    std::vector<cp::LeftmostArgMin<int>> minimums;
    std::vector<Sum> sums;
    for (int i = 0; i < n; ++i) {
      matrices.push_back({{int(rng() % 101), int(rng() % 101), int(rng() % 101), int(rng() % 101)}});
      const int value = i % 5 == 0 ? INT_MAX : (i % 7 == 0 ? INT_MIN : int(rng() % 4));
      minimums.emplace_back(value, i);
      sums.push_back({value});
    }
    const cp::DisjointSparseTable<Matrix> matrixTable(matrices);
    const cp::DisjointSparseTable<cp::LeftmostArgMin<int>> minimumTable(minimums);
    const cp::DisjointSparseTable<Sum> sumTable(sums);
    for (int l = 0; l <= n; ++l) {
      Matrix matrix = Matrix::e();
      long long sum = 0;
      int best = -1;
      for (int r = l; r <= n; ++r) {
        if (r > l) {
          matrix = op(matrix, matrices[r - 1]);
          sum += sums[r - 1].value;
          if (best == -1 || minimums[r - 1].value < minimums[best].value) {
            best = r - 1;
          }
        }
        assert(matrixTable.product(l, r) == matrix);
        assert(sumTable.product(l, r).value == sum);
        const auto minimum = minimumTable.product(l, r);
        assert(minimum.index == best);
        if (best != -1) {
          assert(minimum.value == minimums[best].value);
        }
      }
    }
  }
  std::vector<cp::LeftmostArgMin<int>> equal;
  for (int i = 0; i < 32; ++i) {
    equal.emplace_back(INT_MAX, i);
  }
  const cp::DisjointSparseTable<cp::LeftmostArgMin<int>> table(equal);
  assert(table.product(4, 26).index == 4);
}
