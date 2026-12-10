#pragma once
#include <functional>
#include <optional>
#include <queue>
#include <utility>
#include <vector>

namespace cp {

// Dijkstra's algorithm from the initial distances d: the least of d[v] + (the weight of a walk from v to x) for every
// x, no more than inf. adj[v] are the edges (to, cost) leaving v, cost >= 0, 0 <= d[v] <= inf. O((n + m) log (n + m)).
template <class T>
std::vector<T> seeded_dijkstra(const std::vector<std::vector<std::pair<int, T>>> &adj, std::vector<T> d, T inf) {
  int n = d.size();
  std::priority_queue<std::pair<T, int>, std::vector<std::pair<T, int>>, std::greater<std::pair<T, int>>> que;
  for (int v = 0; v < n; v++) {
    if (d[v] < inf) {
      que.push({d[v], v});
    }
  }
  std::vector<int> done(n, 0);
  while (!que.empty()) {
    int v = que.top().second;
    que.pop();
    if (done[v] == 0) {
      done[v] = 1;
      T dv = d[v];
      int deg = adj[v].size();
      for (int i = 0; i < deg; i++) {
        int y = adj[v][i].first;
        T c = dv + adj[v][i].second;
        if (c < d[y]) {
          d[y] = c;
          que.push({c, y});
        }
      }
    }
  }
  return d;
}

// The least total weight of a set of edges that connects all the terminals (the minimum Steiner tree) of the undirected
// graph of n vertices and the edges from[e] -- to[e] of weight cost[e]; nullopt when the terminals are not connected.
// k terminals: O(3^k n + 2^k (n + m) log (n + m)) time (Dreyfus and Wagner), O(2^k n + m) space.
// Preconditions: 0 <= from[e], to[e], terminals[i] < n, cost[e] >= 0, k <= 30, 2 (1 + the sum of cost) fits in T.
template <class T>
std::optional<T> steiner_tree(int n, const std::vector<int> &from, const std::vector<int> &to,
                              const std::vector<T> &cost, const std::vector<int> &terminals) {
  int k = terminals.size();
  if (k == 0) {
    return T(0);
  }
  int m = cost.size();
  T inf = 1;
  std::vector<std::vector<std::pair<int, T>>> adj(n);
  for (int e = 0; e < m; e++) {
    inf = inf + cost[e];
    adj[from[e]].push_back({to[e], cost[e]});
    adj[to[e]].push_back({from[e], cost[e]});
  }
  // dp[s][v]: the least weight connecting v and the terminals i in s (the last terminal is the root)
  int full = 1 << (k - 1);
  std::vector<std::vector<T>> dp;
  std::vector<T> zero(n, T(0));
  dp.push_back(zero);
  for (int s = 1; s < full; s++) {
    std::vector<T> d(n, inf);
    for (int i = 0; i < k - 1; i++) {
      if (s == (1 << i)) {
        d[terminals[i]] = 0;
      }
    }
    for (int u = (s - 1) & s; u >= s - u; u = (u - 1) & s) {
      for (int v = 0; v < n; v++) {
        T c = dp[u][v] + dp[s - u][v];
        if (c < d[v]) {
          d[v] = c;
        }
      }
    }
    std::vector<T> row = seeded_dijkstra(adj, d, inf);
    dp.push_back(row);
  }
  T res = dp[full - 1][terminals[k - 1]];
  if (res < inf) {
    return res;
  }
  return std::nullopt;
}

} // namespace cp
