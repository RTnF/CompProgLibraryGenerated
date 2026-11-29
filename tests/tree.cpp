#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/tree/tree.hpp"
#include <cassert>
#include <random>
#include <sstream>
#include <string>
#include <tuple>


namespace {

struct RandomTree {
  int n, root;
  std::vector<int> par, from, to;
  std::vector<long long> cost;
};

RandomTree random_tree(std::mt19937 &rng, int n, long long max_cost) {
  RandomTree t;
  t.n = n;
  std::vector<int> perm(n);
  std::iota(perm.begin(), perm.end(), 0);
  std::shuffle(perm.begin(), perm.end(), rng);
  t.root = perm[0];
  t.par.assign(n, 0);
  t.par[t.root] = t.root;
  for (int i = 1; i < n; ++i) {
    int p = perm[rng() % i];
    t.par[perm[i]] = p;
    if (rng() % 2) {
      t.from.push_back(p), t.to.push_back(perm[i]);
    } else {
      t.from.push_back(perm[i]), t.to.push_back(p);
    }
    t.cost.push_back((long long)(rng() % (max_cost + 1)));
  }
  return t;
}

// All-pairs distances (weights and edge counts) by Floyd-Warshall on the edge list.
void all_pairs(const RandomTree &t, std::vector<std::vector<long long>> &d, std::vector<std::vector<int>> &h) {
  const long long INF = 1LL << 60;
  d.assign(t.n, std::vector<long long>(t.n, INF));
  h.assign(t.n, std::vector<int>(t.n, 1 << 29));
  for (int v = 0; v < t.n; ++v) d[v][v] = 0, h[v][v] = 0;
  for (int i = 0; i + 1 < t.n; ++i) {
    d[t.from[i]][t.to[i]] = d[t.to[i]][t.from[i]] = t.cost[i];
    h[t.from[i]][t.to[i]] = h[t.to[i]][t.from[i]] = 1;
  }
  for (int k = 0; k < t.n; ++k)
    for (int a = 0; a < t.n; ++a)
      for (int b = 0; b < t.n; ++b) {
        d[a][b] = std::min(d[a][b], d[a][k] + d[k][b]);
        h[a][b] = std::min(h[a][b], h[a][k] + h[k][b]);
      }
}

// The vertices on the tree path between u and v, from v back to u (the order of Tree::path(u, v)).
std::vector<int> brute_path(const std::vector<std::vector<int>> &h, int u, int v) {
  std::vector<int> out{v};
  int x = v;
  while (x != u) {
    for (int y = 0; y < (int)h.size(); ++y) {
      if (h[x][y] == 1 && h[u][y] + 1 == h[u][x]) {
        x = y;
        break;
      }
    }
    out.push_back(x);
  }
  return out;
}

void check_against_brute(cp::Tree<long long> &g, const RandomTree &t, int root) {
  std::vector<std::vector<long long>> d;
  std::vector<std::vector<int>> h;
  all_pairs(t, d, h);
  const int n = t.n;
  for (int v = 0; v < n; ++v) {
    assert(g.depth(v) == h[root][v]);
    assert(g.cost_depth(v) == d[root][v]);
  }
  auto [a, b, len] = g.diameter();
  long long best = 0;
  for (int x = 0; x < n; ++x)
    for (int y = 0; y < n; ++y) best = std::max(best, d[x][y]);
  assert(len == best && d[a][b] == best);
  std::vector<long long> ht = g.height();
  for (int x = 0; x < n; ++x) {
    long long e = 0;
    for (int y = 0; y < n; ++y) e = std::max(e, d[x][y]);
    assert(ht[x] == e);
  }
  for (int u = 0; u < n; ++u)
    for (int v = 0; v < n; ++v) assert(g.path(u, v) == brute_path(h, u, v));
  g.build_ancestor();
  for (int v = 0; v < n; ++v) {
    int x = v;
    for (int i = 0; i <= g.depth(v); ++i) {
      assert(g.ancestor(v, i) == x);
      for (int y = 0; y < n; ++y) {
        if (h[x][y] == 1 && h[root][y] + 1 == h[root][x]) {
          x = y;
          break;
        }
      }
    }
  }
  for (int u = 0; u < n; ++u)
    for (int v = 0; v < n; ++v) {
      int l = g.lowest_common_ancestor(u, v);
      // l is on the path between u and v and is the vertex of the path closest to the root
      assert(h[u][l] + h[l][v] == h[u][v]);
      for (int y = 0; y < n; ++y)
        if (h[u][y] + h[y][v] == h[u][v]) assert(h[root][l] <= h[root][y]);
      assert(g.distance(u, v) == d[u][v]);
    }
}

// full_tree_dp with (max, +1): the height in vertices from every root, against the all-pairs edge counts.
void check_height_dp(cp::Tree<long long> &g, const RandomTree &t) {
  std::vector<std::vector<long long>> d;
  std::vector<std::vector<int>> h;
  all_pairs(t, d, h);
  auto r = g.full_tree_dp(0LL, [](long long x, long long y) { return std::max(x, y); },
                          [](long long x) { return x + 1; });
  for (int v = 0; v < t.n; ++v) {
    int e = 0;
    for (int y = 0; y < t.n; ++y) e = std::max(e, h[v][y]);
    assert(r[v] == e + 1);
  }
  // the number of vertices from every root (+, +1)
  auto c = g.full_tree_dp(0, [](int x, int y) { return x + y; }, [](int x) { return x + 1; });
  for (int v = 0; v < t.n; ++v) assert(c[v] == t.n);
}

// A stateful function object passed by value (the call operator is not const).
struct Counting {
  long long calls = 0;
  long long operator()(long long x, long long y) {
    ++calls;
    return x + y;
  }
};

void test_random() {
  std::mt19937 rng(20261129);
  for (int iter = 0; iter < 2000; ++iter) {
    int n = rng() % 10 + 1;
    RandomTree t = random_tree(rng, n, iter % 3 == 0 ? 0 : 1000);
    int r = rng() % n;
    {
      cp::Tree<long long> g(r, t.from, t.to, t.cost);
      check_against_brute(g, t, r);
      check_height_dp(g, t);
      cp::Tree<long long> g2(r, t.from, t.to, t.cost);
      Counting op;
      auto s = g2.full_tree_dp(0LL, op, [](long long x) { return x + 1; });
      for (int v = 0; v < n; ++v) assert(s[v] == n);
      assert(op.calls == 0);   // full_tree_dp takes op by value
    }
    {
      RandomTree u = t;
      std::fill(u.cost.begin(), u.cost.end(), 1);
      cp::Tree<long long> g(r, t.from, t.to);
      check_against_brute(g, u, r);
    }
    {
      RandomTree u = t;
      std::fill(u.cost.begin(), u.cost.end(), 1);
      std::vector<int> p = t.par;
      cp::Tree<long long> g(t.root, p);
      check_against_brute(g, u, t.root);
      std::vector<int> q = t.par;
      q[t.root] = (iter % 2) ? -1 : t.root;
      cp::Tree<long long> g2(q);
      check_against_brute(g2, u, t.root);
    }
  }
}

void test_small() {
  // one vertex (the original's build_ancestor fails its assert here)
  std::vector<int> e;
  std::vector<long long> c;
  cp::Tree<long long> g(0, e, e, c);
  assert(g.diameter() == std::make_tuple(0, 0, 0LL));
  assert(g.height() == std::vector<long long>{0});
  assert(g.path(0, 0) == std::vector<int>{0});
  g.build_ancestor();
  assert(g.ancestor(0, 0) == 0 && g.lowest_common_ancestor(0, 0) == 0 && g.distance(0, 0) == 0);
  auto r = g.full_tree_dp(5LL, [](long long x, long long y) { return x + y; }, [](long long x) { return x * 2; });
  assert(r == std::vector<long long>{10});
  // operator[] gives the row by reference; operator<<
  std::vector<int> f{0, 1}, t{1, 2};
  std::vector<long long> w{3, 4};
  cp::Tree<long long> p(0, f, t, w);
  assert(p[1].size() == 2 && p[1][0].to == 0 && p[1][0].cost == 3 && p[1][1].to == 2);
  std::ostringstream os;
  os << p;
  assert(os.str().rfind("N = 3\n", 0) == 0);
  // costs beyond int (the original kept cost_depth_ as int)
  std::vector<long long> big{3000000000LL, 4000000000LL};
  cp::Tree<long long> q(0, f, t, big);
  assert(q.cost_depth(2) == 7000000000LL);
  q.build_ancestor();
  assert(q.distance(2, 0) == 7000000000LL);
  assert(std::get<2>(q.diameter()) == 7000000000LL);
}

} // namespace

int main() {
  test_small();
  test_random();
  return 0;
}
