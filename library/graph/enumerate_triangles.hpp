#pragma once
#include <vector>

namespace cp {

// The triangles of a simple undirected graph on the vertices 0, .., n - 1 with the edges {from[e], to[e]}: all the sets of
// three vertices that are adjacent to each other, each once, as vectors of three vertices (in no particular order).
// O(n + m sqrt(m)) time for m edges (there are O(m sqrt(m)) triangles).
// Preconditions: 0 <= from[e], to[e] < n, from[e] != to[e], no two edges have the same endpoints.
inline std::vector<std::vector<int>> enumerate_triangles(int n, const std::vector<int> &from, const std::vector<int> &to) {
  int m = from.size();
  std::vector<int> deg(n, 0);
  for (int e = 0; e < m; e++) {
    deg[from[e]]++;
    deg[to[e]]++;
  }
  // an edge is an arc to the vertex of the larger degree: at most sqrt(2 m) arcs leave a vertex
  std::vector<std::vector<int>> out(n);
  for (int e = 0; e < m; e++) {
    int a = from[e];
    int b = to[e];
    if (deg[a] < deg[b] || (deg[a] == deg[b] && a < b)) {
      out[a].push_back(b);
    } else {
      out[b].push_back(a);
    }
  }
  std::vector<std::vector<int>> res;
  std::vector<int> mark(n, -1); // the last vertex with an arc to the vertex
  for (int u = 0; u < n; u++) {
    for (int v : out[u]) {
      mark[v] = u;
    }
    for (int v : out[u]) {
      for (int w : out[v]) {
        if (mark[w] == u) {
          std::vector<int> t(3, u);
          t[1] = v;
          t[2] = w;
          res.push_back(t);
        }
      }
    }
  }
  return res;
}

} // namespace cp
