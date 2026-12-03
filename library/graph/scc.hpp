#pragma once
#include <utility>
#include <vector>
#include "csr_build.hpp"

namespace cp {

// Strongly connected components of a directed graph (the AtCoder Library's scc_graph::scc contract) by Tarjan's
// algorithm with an explicit stack. scc(n, edges) returns the components as lists of vertices; every vertex is in
// exactly one list, two vertices are in the same list iff each reaches the other, and the lists are in topological
// order: for every edge (u, v), the list of u comes no later than the list of v. Within a list the vertices are in
// increasing order. Self-loops and parallel edges are allowed.
// Preconditions: 0 <= n, every edge has both ends in [0, n), n + edges.size() < 2^31.
// Time O(n + m), extra space O(n + m) (m = edges.size()).
inline std::vector<std::vector<int>> scc(int n, const std::vector<std::pair<int, int>> &edges) {
  int m = edges.size();
  // CSR (csr_build): the targets of the edges leaving v are target[head[v] .. head[v + 1]).
  std::vector<int> from(m);
  std::vector<int> to(m);
  for (int e = 0; e < m; e++) {
    from[e] = edges[e].first;
    to[e] = edges[e].second;
  }
  std::vector<int> head(n + 1, 0);
  std::vector<int> target(m);
  std::vector<int> pos(n);
  csr_build(from, to, head, target, pos, n);
  std::vector<int> ord(n, -1);
  std::vector<int> low(n, 0);
  std::vector<int> ids(n, 0);
  std::vector<int> it(n, 0);
  std::vector<int> visited;
  std::vector<int> stk;
  int now = 0;
  int groups = 0;
  for (int r = 0; r < n; r++) {
    if (ord[r] != -1) {
      continue;
    }
    ord[r] = now;
    low[r] = now;
    now++;
    visited.push_back(r);
    it[r] = head[r];
    stk.push_back(r);
    while (!stk.empty()) {
      int v = stk.back();
      if (it[v] < head[v + 1]) {
        int w = target[it[v]];
        it[v]++;
        if (ord[w] == -1) {
          ord[w] = now;
          low[w] = now;
          now++;
          visited.push_back(w);
          it[w] = head[w];
          stk.push_back(w);
        } else if (ord[w] < low[v]) {
          low[v] = ord[w];
        }
      } else {
        stk.pop_back();
        if (low[v] == ord[v]) {
          while (true) {
            int u = visited.back();
            visited.pop_back();
            ord[u] = n;
            ids[u] = groups;
            if (u == v) {
              break;
            }
          }
          groups++;
        }
        if (!stk.empty()) {
          int p = stk.back();
          if (low[v] < low[p]) {
            low[p] = low[v];
          }
        }
      }
    }
  }
  // Components were found in reverse topological order: component ids[v] goes to position groups - 1 - ids[v].
  std::vector<int> cnt(groups, 0);
  for (int v = 0; v < n; v++) {
    cnt[groups - 1 - ids[v]]++;
  }
  std::vector<std::vector<int>> res(groups);
  for (int g = 0; g < groups; g++) {
    res[g].reserve(cnt[g]);
  }
  for (int v = 0; v < n; v++) {
    res[groups - 1 - ids[v]].push_back(v);
  }
  return res;
}

} // namespace cp
