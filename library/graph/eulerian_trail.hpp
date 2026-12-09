#pragma once
#include <algorithm>
#include <utility>
#include <vector>

namespace cp {

// A walk along the arcs from[i] -> to[i], starting at s and using every edge at most once, by Hierholzer's algorithm
// with an explicit stack. Arcs k * e, .., k * e + k - 1 are the directions in which the edge e can be used.
// Returns the vertices and the edges of the walk, or two empty vectors when it misses an edge.
// Used by eulerian_trail_directed and eulerian_trail_undirected, which choose s. Time O(n + |from|).
inline std::pair<std::vector<int>, std::vector<int>> eulerian_walk(int n, const std::vector<int> &from,
                                                                   const std::vector<int> &to, int k, int s) {
  int a = from.size();
  // the arcs leaving v, latest first: it[v], nxt[it[v]], .. (-1 at the end)
  std::vector<int> it(n, -1);
  std::vector<int> nxt(a);
  for (int i = 0; i < a; i++) {
    nxt[i] = it[from[i]];
    it[from[i]] = i;
  }
  std::vector<int> used(a);
  std::vector<int> sv, se;  // the stack: vertices, and the edges by which they were entered
  std::vector<int> vs, es;  // the walk, last vertex first
  sv.push_back(s);
  se.push_back(-1);
  while (!sv.empty()) {
    int v = sv.back();
    int i = it[v];
    if (i >= 0) {
      it[v] = nxt[i];
      if (used[i / k] == 0) {
        used[i / k] = 1;
        sv.push_back(to[i]);
        se.push_back(i / k);
      }
    } else {
      vs.push_back(v);
      es.push_back(se.back());
      sv.pop_back();
      se.pop_back();
    }
  }
  es.pop_back();  // s was entered by no edge
  if (int(es.size()) < a / k) {
    vs.clear();
    es.clear();
  }
  std::reverse(vs.begin(), vs.end());
  std::reverse(es.begin(), es.end());
  return {vs, es};
}

// eulerian_trail_directed(n, edges): a walk that uses every directed edge edges[i] = (u, v) exactly once, as
// (vertices, edge indices): vertices has m + 1 entries and edge j goes from vertices[j] to vertices[j + 1].
// Both vectors are empty when there is no such walk (also when n = 0). Loops and multiple edges are allowed.
// Preconditions: 0 <= n < 2^30, |edges| < 2^30, endpoints in [0, n). Time O(n + m), space O(n + m).
inline std::pair<std::vector<int>, std::vector<int>>
eulerian_trail_directed(int n, const std::vector<std::pair<int, int>> &edges) {
  int m = edges.size();
  std::vector<int> from(m), to(m), d(n);
  for (int i = 0; i < m; i++) {
    from[i] = edges[i].first;
    to[i] = edges[i].second;
    d[from[i]] += 1;
    d[to[i]] -= 1;
  }
  int s = m > 0 ? from[0] : 0;
  int c = n > 0 ? 0 : 2;
  for (int v = 0; v < n; v++) {
    if (d[v] > 0) {
      s = v;
      c += d[v];
    }
  }
  if (c > 1) {
    return {std::vector<int>(), std::vector<int>()};
  }
  return eulerian_walk(n, from, to, 1, s);
}

// eulerian_trail_undirected(n, edges): the same for undirected edges, which may be used in either direction.
inline std::pair<std::vector<int>, std::vector<int>>
eulerian_trail_undirected(int n, const std::vector<std::pair<int, int>> &edges) {
  int m = edges.size();
  std::vector<int> from(2 * m), to(2 * m), d(n);
  for (int i = 0; i < m; i++) {
    from[2 * i] = edges[i].first;
    to[2 * i] = edges[i].second;
    from[2 * i + 1] = edges[i].second;
    to[2 * i + 1] = edges[i].first;
    d[edges[i].first] += 1;
    d[edges[i].second] += 1;
  }
  int s = m > 0 ? from[0] : 0;
  int c = n > 0 ? 0 : 3;
  for (int v = 0; v < n; v++) {
    if (d[v] % 2 == 1) {
      s = v;
      c += 1;
    }
  }
  if (c > 2) {
    return {std::vector<int>(), std::vector<int>()};
  }
  return eulerian_walk(n, from, to, 2, s);
}

} // namespace cp
