#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/graph/bipartite_matching.hpp"
#include <algorithm>
#include <cassert>
#include <random>

int brute(const std::vector<std::vector<int>>& rows, int right_size) {
  std::vector<int> dp(1 << right_size, -1);
  dp[0] = 0;
  for (const auto& row : rows) {
    auto next = dp;
    for (int mask = 0; mask < int(dp.size()); ++mask) {
      if (dp[mask] == -1) continue;
      for (int v : row) {
        int bit = 1 << v;
        if ((mask & bit) == 0) next[mask | bit] = std::max(next[mask | bit], dp[mask] + 1);
      }
    }
    dp.swap(next);
  }
  return *std::max_element(dp.begin(), dp.end());
}

void check(const std::vector<std::vector<int>>& rows, int right_size, int expected) {
  std::vector<std::pair<int, int>> edges;
  for (int u = 0; u < int(rows.size()); ++u)
    for (int v : rows[u]) edges.emplace_back(u, v);
  const auto [left, right] = cp::bipartite_matching(int(rows.size()), right_size, edges);
  assert(left.size() == rows.size());
  assert(right.size() == static_cast<std::size_t>(right_size));
  int count = 0;
  for (int u = 0; u < int(rows.size()); ++u) {
    int v = left[u];
    if (v == -1) continue;
    assert(0 <= v && v < right_size && right[v] == u);
    assert(std::find(rows[u].begin(), rows[u].end(), v) != rows[u].end());
    ++count;
  }
  for (int v = 0; v < right_size; ++v) {
    int u = right[v];
    assert(u == -1 || left[u] == v);
  }
  assert(count == expected);
}

int main() {
  std::mt19937 random(20928);
  for (int trial = 0; trial < 5000; ++trial) {
    int n = random() % 11;
    int m = random() % 11;
    std::vector<std::vector<int>> rows(n);
    for (auto& row : rows) {
      for (int v = 0; v < m; ++v) {
        if (random() % 4 == 0) {
          row.push_back(v);
          if (random() % 4 == 0) row.push_back(v);
        }
      }
      std::shuffle(row.begin(), row.end(), random);
    }
    check(rows, m, brute(rows, m));
  }

  // The second phase must find a long augmenting path without recursion.
  int n = 100000;
  std::vector<std::vector<int>> chain(n);
  for (int u = 0; u + 1 < n; ++u) chain[u] = {u + 1, u};
  chain.back() = {n - 1};
  check(chain, n, n);
}
