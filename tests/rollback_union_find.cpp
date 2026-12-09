#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/union_find/rollback_union_find.hpp"
#include <cassert>
#include <random>
#include <utility>
#include <vector>

// The components of the graph with the given edges, by repeated relabelling.
std::vector<int> labels(int n, const std::vector<std::pair<int, int>> &es) {
  std::vector<int> c(n);
  for (int i = 0; i < n; i++) c[i] = i;
  for (auto [a, b] : es) {
    int x = c[a], y = c[b];
    for (int &v : c)
      if (v == x) v = y;
  }
  return c;
}

int main() {
  std::mt19937 rng(20261210);
  for (int it = 0; it < 500; it++) {
    int n = 1 + rng() % 12;
    cp::RollbackUnionFind uf(n);
    std::vector<std::pair<int, int>> es;  // the merges in effect
    for (int q = 0; q < 60; q++) {
      int a = rng() % n, b = rng() % n;
      std::vector<int> c = labels(n, es);
      assert(uf.snapshot() == (int)es.size());
      int t = rng() % 8;
      if (t < 4) {
        bool merged = uf.unite(a, b);
        assert(merged == (c[a] != c[b]));
        if (merged) es.push_back({a, b});
      } else if (t == 4) {
        int s = rng() % (es.size() + 1);
        uf.rollback(s);
        es.resize(s);
      } else {
        int cnt = 0;
        for (int v = 0; v < n; v++) {
          cnt += c[v] == c[a];
          assert(uf.same(a, v) == (c[a] == c[v]));
          assert((uf.root(a) == uf.root(v)) == (c[a] == c[v]));
        }
        assert(uf.size(a) == cnt);
        assert(c[uf.root(a)] == c[a]);
      }
    }
    uf.rollback(0);
    for (int v = 0; v < n; v++) assert(uf.root(v) == v && uf.size(v) == 1);
  }
  cp::RollbackUnionFind empty(0);
  assert(empty.snapshot() == 0);
  empty.rollback(0);

  // large: a path merged, half undone, merged again
  int n = 1 << 18;
  cp::RollbackUnionFind uf(n);
  for (int i = 0; i + 1 < n; i++) assert(uf.unite(i, i + 1));
  assert(uf.size(0) == n && !uf.unite(0, n - 1));
  uf.rollback(n / 2);
  assert(uf.size(0) == n / 2 + 1 && uf.same(0, n / 2) && !uf.same(0, n / 2 + 1));
  assert(uf.unite(0, n - 1) && uf.size(n - 1) == n / 2 + 2);
  uf.rollback(0);
  assert(uf.size(0) == 1);
}
