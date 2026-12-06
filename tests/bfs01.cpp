#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/graph/bfs01.hpp"

int main() {
  using Edge = std::tuple<int, int, int>;

  // Vertex 2 is first queued for the next layer and then reached at cost zero.
  std::vector<Edge> stale = {{0, 2, 1}, {0, 1, 0}, {1, 2, 0}, {2, 3, 1}, {2, 2, 0}};
  assert(cp::bfs01(5, stale, 0) == (std::vector<int>{0, 0, 0, 1, -1}));
  assert(cp::bfs01(1, {}, 0) == (std::vector<int>{0}));

  std::mt19937 rng(20261206);
  for (int trial = 0; trial < 3000; ++trial) {
    const int n = 1 + rng() % 11;
    const int m = rng() % 40;
    const int source = rng() % n;
    std::vector<Edge> edges;
    for (int i = 0; i < m; ++i) {
      edges.emplace_back(rng() % n, rng() % n, rng() % 2);
    }
    std::vector<int> expected(n, n);
    expected[source] = 0;
    for (int pass = 0; pass < n; ++pass) {
      for (auto [u, v, weight] : edges) {
        expected[v] = std::min(expected[v], expected[u] + weight);
      }
    }
    std::replace(expected.begin(), expected.end(), n, -1);
    assert(cp::bfs01(n, edges, source) == expected);
  }

  const int n = 100000;
  std::vector<Edge> chain;
  chain.reserve(n - 1);
  for (int u = 0; u + 1 < n; ++u) {
    chain.emplace_back(u, u + 1, u % 2);
  }
  auto distance = cp::bfs01(n, chain, 0);
  for (int v = 0; v < n; ++v) {
    assert(distance[v] == v / 2);
  }
}
