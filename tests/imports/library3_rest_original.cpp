// The remaining experiments/library3 headers against the public components that replace them, on random inputs:
// Graph/{GraphL,Dijkstra,BellmanFord,Prim,Lowlink,TopologicalSort}.hpp against cp::ListGraph,
// Graph/{GraphM,WarshallFloyd}.hpp against cp::MatrixGraph, SegmentTree/SegmentTree.hpp against cp::SegmentTree,
// NumberTheory/{Factorize,IsPrime}.hpp against cp::factorize / cp::is_prime, ModInt/ModInt.hpp against cp::ModInt,
// Array/{CumulativeSum,SortUtil}.hpp against cp::CumulativeSum(2D) and the sort utilities.
// The library3 GraphL marks "unreachable" with numeric_limits::max() and "negative cycle" with min(); the public
// ListGraph uses max() >> 2 and min() >> 2 (the newer original). Distances are compared through that renaming. Graphs
// with a reachable negative cycle are not run on the library3 version: its next relaxation adds a negative cost to
// min() (signed overflow, docs/experiments_findings.md). lowlink is compared on graphs without parallel edges (the
// library3 version misjudges parallel edges, fixed in the public one, docs/agent/fixes.md). The GraphM paths are
// compared where library3 returns one (its parent matrix misses direct edges, fixed in the public MatrixGraph).
#include "Graph/GraphL.hpp"
#include "Graph/Dijkstra.hpp"
#include "Graph/BellmanFord.hpp"
#include "Graph/Prim.hpp"
#include "Graph/Lowlink.hpp"
#include "Graph/TopologicalSort.hpp"
#include "Graph/GraphM.hpp"
#include "Graph/WarshallFloyd.hpp"
#include "SegmentTree/SegmentTree.hpp"
#include "NumberTheory/Factorize.hpp"
#include "NumberTheory/IsPrime.hpp"
#include "ModInt/ModInt.hpp"
#include "Array/CumulativeSum.hpp"
#include "Array/SortUtil.hpp"
#include "library/graph/graph_list.hpp"
#include "library/graph/graph_matrix.hpp"
#include "library/segment_tree/segment_tree.hpp"
#include "library/number_theory/factorize.hpp"
#include "library/number_theory/is_prime.hpp"
#include "library/modint/modint.hpp"
#include "library/array/cumulative_sum.hpp"
#include "library/array/sort_util.hpp"
#include <cassert>
#include <random>
#include <set>

// The library3 headers initialize these static members in the class without defining them; an ODR-use (binding to
// `const Cost &` in the vector constructor) then fails to link (docs/experiments_findings.md). Defined here.
template <class Cost> const Cost GraphM<Cost>::UNREACHABLE;
template <class Cost, class E> const Cost GraphL<Cost, E>::UNREACHABLE;
template <class Cost, class E> const Cost GraphL<Cost, E>::NEGATIVE_CYCLE;

namespace {
std::mt19937_64 rng(20261202);
long long rnd(long long lo, long long hi) { return lo + (long long)(rng() % (unsigned long long)(hi - lo + 1)); }

struct SumM {
  long long x;
  static SumM e() { return {0}; }
  friend SumM op(const SumM &a, const SumM &b) { return {a.x + b.x}; }
};

long long rename_dist(long long d) {
  if (d == std::numeric_limits<long long>::max()) return cp::ListGraph<long long>::UNREACHABLE;
  return d;
}

void graphs() {
  for (int it = 0; it < 600; it++) {
    int n = (int)rnd(1, 9), m = (int)rnd(0, 20);
    bool negative = it % 3 == 1, dag = it % 3 == 2;
    GraphL<ll> g(n);
    cp::ListGraph<long long> h(n);
    for (int i = 0; i < m; i++) {
      int a = (int)rnd(0, n - 1), b = (int)rnd(0, n - 1);
      if (dag && a >= b) continue;  // a DAG: negative costs without cycles
      long long c = (negative || dag) ? rnd(dag ? -5 : 0, 9) : rnd(0, 9);
      g.addEdge(a, b, c);
      h.add_edge(a, b, c);
    }
    for (int s = 0; s < n; s++) {
      g.dijkstra(s);
      h.dijkstra(s);
      for (int t = 0; t < n; t++) {
        if (!dag) {
          assert(rename_dist(g.getDist(s, t)) == h.distance(s, t));
          if (h.distance(s, t) != cp::ListGraph<long long>::UNREACHABLE) assert(g.getShortestPath(s, t) == h.shortest_path(s, t));
        }
      }
    }
    GraphL<ll> g2(n);
    cp::ListGraph<long long> h2(n);
    for (int v = 0; v < n; v++)
      for (auto &e : g[v]) g2.addEdge(e.from, e.to, e.cost), h2.add_edge(e.from, e.to, e.cost);
    for (int s = 0; s < n; s++) {
      g2.bellmanFord(s);
      h2.bellman_ford(s);
      for (int t = 0; t < n; t++) {
        assert(rename_dist(g2.getDist(s, t)) == h2.distance(s, t));
        if (h2.distance(s, t) != cp::ListGraph<long long>::UNREACHABLE) assert(g2.getShortestPath(s, t) == h2.shortest_path(s, t));
      }
    }
    assert(g.topologicalSort() == h.topological_sort());
    assert(g.topologicalSortMinimum() == h.topological_sort_minimum());
  }
  for (int it = 0; it < 600; it++) {
    int n = (int)rnd(1, 9);
    GraphL<ll> g(n);
    cp::ListGraph<long long> h(n);
    std::set<std::pair<int, int>> used;
    int m = (int)rnd(0, 15);
    for (int i = 0; i < m; i++) {
      int a = (int)rnd(0, n - 1), b = (int)rnd(0, n - 1);
      if (a == b || used.count({std::min(a, b), std::max(a, b)})) continue;  // simple undirected graphs
      used.insert({std::min(a, b), std::max(a, b)});
      long long c = rnd(0, 20);
      g.addBidirectionalEdge(a, b, c);
      h.add_bidirectional_edge(a, b, c);
    }
    assert(g.prim() == h.prim());
    auto x = g.lowlink();
    auto y = h.lowlink();
    std::sort(x.first.begin(), x.first.end());
    std::sort(x.second.begin(), x.second.end());
    std::sort(y.first.begin(), y.first.end());
    std::sort(y.second.begin(), y.second.end());
    assert(x == y);
  }
}

void matrix_graphs() {
  for (int it = 0; it < 400; it++) {
    int n = (int)rnd(1, 8), m = (int)rnd(0, 20);
    GraphM<ll> g(n);
    cp::MatrixGraph<long long> h(n);
    for (int i = 0; i < m; i++) {
      int a = (int)rnd(0, n - 1), b = (int)rnd(0, n - 1);
      long long c = rnd(it % 2 ? -3 : 0, 9);
      g.addEdge(a, b, c);
      h.add_edge(a, b, c);
    }
    g.warshallFloyd();
    h.warshall_floyd();
    assert(g.hasNegativeCycle() == h.has_negative_cycle());
    if (g.hasNegativeCycle()) continue;
    for (int s = 0; s < n; s++)
      for (int t = 0; t < n; t++) {
        assert(g.getDist(s, t) == h.distance(s, t));
        if (h.distance(s, t) == cp::MatrixGraph<long long>::UNREACHABLE) continue;
        // library3 never sets the parent of a direct edge, so its path is empty whenever the last step is an
        // original edge (the bug fixed in the public MatrixGraph, docs/agent/fixes.md); otherwise the paths agree
        auto gp = g.getShortestPath(s, t), hp = h.get_shortest_path(s, t);
        assert(!hp.empty() && hp.front() == s && hp.back() == t);
        if (!gp.empty()) assert(gp == hp);
      }
  }
}

void segment_trees() {
  assert(SegmentTree<SumM>().allProduct().x == SumM::e().x);
  assert(SegmentTree<SumM>(0).allProduct().x == SumM::e().x);
  assert(SegmentTree<SumM>(std::vector<SumM>{}).allProduct().x == SumM::e().x);
  for (int it = 0; it < 200; it++) {
    int n = (int)rnd(0, 40);
    SegmentTree<SumM> filled(n);
    cp::SegmentTree<SumM> filled_public(n);
    assert(filled.allProduct().x == filled_public.allProduct().x);
    for (int i = 0; i < n; ++i) assert(filled.get(i).x == filled_public.get(i).x);
    std::vector<SumM> v(n);
    for (auto &x : v) x.x = rnd(-100, 100);
    SegmentTree<SumM> a(v);
    cp::SegmentTree<SumM> b(v);
    for (int q = 0; q < 200; q++) {
      int k = (int)rnd(0, 3);
      if (k == 0 && n > 0) {
        int i = (int)rnd(0, n - 1);
        SumM x{rnd(-100, 100)};
        a.set(i, x), b.set(i, x);
      } else if (k == 1 && n > 0) {
        int i = (int)rnd(0, n - 1);
        assert(a.get(i).x == b.get(i).x);
      } else if (k == 2) {
        int l = (int)rnd(0, n), r = (int)rnd(l, n);
        assert(a.product(l, r).x == b.product(l, r).x);
        assert(a.allProduct().x == b.allProduct().x);
      } else {
        long long lim = rnd(0, 300);
        auto f = [&](SumM s) { return s.x <= lim; };
        int l = (int)rnd(0, n), r = (int)rnd(0, n);
        for (auto &x : v) x.x = std::abs(x.x);
        SegmentTree<SumM> pa(v);
        cp::SegmentTree<SumM> pb(v);
        assert(pa.searchProdRight(l, f) == pb.searchProdRight(l, f));
        assert(pa.searchProdLeft(r, f) == pb.searchProdLeft(r, f));
      }
    }
  }
}

void number_theory() {
  std::vector<unsigned long long> xs = {0, 1, 2, 3, 4, 97, 561, 1000000007ULL, 998244353ULL * 3, 4294967291ULL * 4294967279ULL,
                                        (1ULL << 61) - 1, 18446744073709551557ULL, 1ULL << 63, 999999999999999989ULL};
  for (int i = 0; i < 300; i++) xs.push_back(rng() >> rnd(0, 40));
  for (unsigned long long x : xs) {
    assert(isPrime(x) == cp::is_prime(x));
    if (x != 0) assert(factorize(x) == cp::factorize(x));
  }
}

void modints() {
  using A = ModInt<998244353>;
  using B = cp::ModInt<998244353>;
  for (int it = 0; it < 3000; it++) {
    long long p = rnd(-(1LL << 61), 1LL << 61), q = rnd(-(1LL << 61), 1LL << 61);
    unsigned long long u = rng();
    A a(p), b(q), c(u);
    B x(p), y(q), z(u);
    assert(a.get() == x.get() && b.get() == y.get() && c.get() == z.get());
    assert((a + b).get() == (x + y).get() && (a - b).get() == (x - y).get() && (a * b).get() == (x * y).get());
    if (b.get() != 0) assert((a / b).get() == (x / y).get() && b.inv().get() == y.inv().get());
    long long e = rnd(-1000, 1000);
    if (a.get() != 0 || e >= 0) assert(a.pow(e).get() == x.pow(e).get());
    assert((-a).get() == (-x).get() && (a == b) == (x == y) && (a != b) == (x != y));
    A a2 = a; B x2 = x;
    assert((a2++).get() == (x2++).get() && a2.get() == x2.get() && (++a2).get() == (++x2).get());
    assert((a2--).get() == (x2--).get() && (--a2).get() == (--x2).get());
    a2.set(q), x2.set(q);
    assert(a2.get() == x2.get());
    a2.set(u), x2.set(u);
    assert(a2.get() == x2.get());
  }
}

void arrays() {
  for (int it = 0; it < 300; it++) {
    int n = (int)rnd(0, 30);
    std::vector<long long> v(n);
    for (auto &x : v) x = rnd(-50, 50);
    CumulativeSum<long long> a(v);
    cp::CumulativeSum<long long> b(v);
    for (int i = 0; i <= n; i++) {
      assert(a.sum(i) == b.sum(i));
      for (int j = i; j <= n; j++) assert(a.sum(i, j) == b.sum(i, j));
    }
    assert(argSort(v) == cp::arg_sort(v) && invArgSort(v) == cp::inv_arg_sort(v));
    std::vector<int> perm(n);
    std::iota(perm.begin(), perm.end(), 0);
    std::shuffle(perm.begin(), perm.end(), rng);
    assert(invPerm(perm) == cp::inv_perm(perm));
    std::vector<long long> u1, u2;
    int off = (int)rnd(-3, 3);
    assert(compress(v, u1, off) == cp::compress(v, u2, off) && u1 == u2);
    assert(compress(v, off) == cp::compress(v, off));
    int h = (int)rnd(1, 6), w = (int)rnd(1, 6);  // library3 asserts a nonempty matrix
    std::vector<std::vector<long long>> g(h, std::vector<long long>(w));
    for (auto &r : g)
      for (auto &x : r) x = rnd(-9, 9);
    CumulativeSum2D<long long> c(g);
    cp::CumulativeSum2D<long long> d(g);
    for (int i1 = 0; i1 <= h; i1++)
      for (int j1 = 0; j1 <= w; j1++) {
        assert(c.sum(i1, j1) == d.sum(i1, j1));
        for (int i2 = i1; i2 <= h; i2++)
          for (int j2 = j1; j2 <= w; j2++) assert(c.sum(i1, j1, i2, j2) == d.sum(i1, j1, i2, j2));
      }
  }
}
} // namespace

int main() {
  graphs();
  matrix_graphs();
  segment_trees();
  number_theory();
  modints();
  arrays();
}
