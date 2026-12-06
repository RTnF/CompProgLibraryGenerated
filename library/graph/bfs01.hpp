#pragma once
#include <tuple>
#include <utility>
#include <vector>

namespace cp {

namespace bfs01_detail {
inline std::vector<std::vector<std::pair<int, int>>> build(
    int n, const std::vector<std::tuple<int, int, int>> &edges) {
  std::vector<std::vector<std::pair<int, int>>> adj(n);
  for (int i = 0; i < (int)edges.size(); i++) {
    auto [u, v, w] = edges[i];
    adj[u].emplace_back(v, w);
  }
  return adj;
}

inline void relax_row(int d, const std::vector<std::pair<int, int>> &row,
                      std::vector<int> &dist, std::vector<int> &cur, std::vector<int> &nxt) {
  for (auto [w, c] : row) {
    int nd = d + c;
    if (dist[w] == -1 || nd < dist[w]) {
      dist[w] = nd;
      if (c == 0) {
        cur.push_back(w);
      } else {
        nxt.push_back(w);
      }
    }
  }
}

inline void scan_layer(int d, const std::vector<std::vector<std::pair<int, int>>> &adj,
                       std::vector<int> &dist, std::vector<int> &cur, std::vector<int> &nxt) {
  for (int i = 0; i < (int)cur.size(); i++) {
    int v = cur[i];
    if (dist[v] == d) {
      bfs01_detail::relax_row(d, adj[v], dist, cur, nxt);
    }
  }
}
}  // namespace bfs01_detail

// Shortest distances from s in a directed graph with edge costs 0 or 1 (0-1 BFS).
// edges: (u, v, w) is an edge u -> v of cost w in {0, 1}. Returns dist with dist[v] the minimum cost of a walk from s to
// v, or -1 when v is unreachable.
// The vertices are processed level by level: cur holds the vertices of distance d (0-edges append to it), nxt those
// reached with distance d + 1; entries whose distance improved meanwhile are skipped.
// Preconditions: 0 <= s < n, every endpoint is in [0, n), w in {0, 1}, n < 2^30, edges.size() < 2^30.
// Time and extra space: O(n + m).
inline std::vector<int> bfs01(int n, const std::vector<std::tuple<int, int, int>> &edges, int s) {
  auto adj = bfs01_detail::build(n, edges);
  std::vector<int> dist(n, -1);
  std::vector<int> cur, nxt;
  dist[s] = 0;
  cur.push_back(s);
  int d = 0;
  while (!cur.empty()) {
    bfs01_detail::scan_layer(d, adj, dist, cur, nxt);
    cur = nxt;
    nxt.clear();
    d += 1;
  }
  return dist;
}

}  // namespace cp
