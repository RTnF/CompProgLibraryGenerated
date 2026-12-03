#pragma once
#include <algorithm>
#include <tuple>
#include <utility>
#include <vector>

#include "../union_find/disjoint_set.hpp"

namespace cp {

// Minimum spanning forest by Kruskal's algorithm. edges[i] = (u, v, cost) is an undirected edge between u and v
// (self-loops and parallel edges allowed, costs may be negative). Returns (total cost, chosen edge indices): the
// chosen edges form a spanning forest of minimum total cost (a spanning tree when the graph is connected), listed in
// the order they are taken (non-decreasing cost; equal costs by index).
// Preconditions: 0 <= n < 2^31, every u, v in [0, n), edges.size() < 2^31, the total fits in T.
// Time O(m log m + m log n).
template <class T>
std::pair<T, std::vector<int>> kruskal(int n, const std::vector<std::tuple<int, int, T>> &edges) {
  int m = edges.size();
  std::vector<std::pair<T, int>> order(m);
  for (int i = 0; i < m; i++) {
    auto [u, v, c] = edges[i];
    order[i] = std::pair<T, int>(c, i);
  }
  std::sort(order.begin(), order.end());
  DisjointSet ds(n);
  T total = 0;
  std::vector<int> chosen;
  for (int j = 0; j < m; j++) {
    int i = order[j].second;
    auto [u, v, c] = edges[i];
    if (!ds.same(u, v)) {
      ds.unite(u, v);
      total += c;
      chosen.push_back(i);
    }
  }
  return std::pair<T, std::vector<int>>(total, chosen);
}

} // namespace cp
