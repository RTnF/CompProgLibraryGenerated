#pragma once
#include <algorithm>
#include <utility>
#include <vector>

namespace cp {

// Undirected graphs on the vertices 0, ..., n - 1 with edges[i] = (u, v). Loops and multiple edges are allowed.
// Preconditions (all functions): 0 <= n < 2^30, |edges| < 2^30, endpoints in [0, n). Time and space O(n + m).

// dfs_forest: a depth-first search forest. On return vs lists the vertices in the order of the visits, rk[v] is the
// position of v in vs, pv[v] is the parent of v and pe[v] the index of the edge to the parent (both -1 for a root).
// Every edge joins a vertex and one of its ancestors. Call with vs empty and rk, pv, pe of size n filled with -1.
inline void dfs_forest(int n, const std::vector<std::pair<int, int>> &edges, std::vector<int> &vs,
                       std::vector<int> &rk, std::vector<int> &pv, std::vector<int> &pe) {
  int m = edges.size();
  std::vector<int> from(2 * m), to(2 * m);
  for (int i = 0; i < m; i++) {
    from[2 * i] = edges[i].first;
    to[2 * i] = edges[i].second;
    from[2 * i + 1] = edges[i].second;
    to[2 * i + 1] = edges[i].first;
  }
  // the arcs leaving v, latest first: it[v], nxt[it[v]], .. (-1 at the end)
  std::vector<int> it(n, -1);
  std::vector<int> nxt(2 * m);
  for (int i = 0; i < 2 * m; i++) {
    nxt[i] = it[from[i]];
    it[from[i]] = i;
  }
  std::vector<int> st;
  for (int r = 0; r < n; r++) {
    if (rk[r] < 0) {
      rk[r] = vs.size();
      vs.push_back(r);
      st.push_back(r);
      while (!st.empty()) {
        int v = st.back();
        int i = it[v];
        if (i < 0) {
          st.pop_back();
        } else {
          it[v] = nxt[i];
          int w = to[i];
          if (rk[w] < 0) {
            rk[w] = vs.size();
            pv[w] = v;
            pe[w] = i / 2;
            vs.push_back(w);
            st.push_back(w);
          }
        }
      }
    }
  }
}

// low_ranks: for the forest of dfs_forest, low[v] is the least rk[w] over w = v and the edges (u, w) with u in the
// subtree of v, except that the edge to the parent of u does not count at u.
inline std::vector<int> low_ranks(int n, const std::vector<std::pair<int, int>> &edges, const std::vector<int> &vs,
                                  const std::vector<int> &rk, const std::vector<int> &pv, const std::vector<int> &pe) {
  int m = edges.size();
  std::vector<int> low(n);
  for (int v = 0; v < n; v++) {
    low[v] = rk[v];
  }
  for (int i = 0; i < m; i++) {
    int a = edges[i].first;
    int b = edges[i].second;
    if (pe[a] != i) {
      low[a] = std::min(low[a], rk[b]);
    }
    if (pe[b] != i) {
      low[b] = std::min(low[b], rk[a]);
    }
  }
  for (int i = n - 1; i >= 0; i--) {
    int v = vs[i];
    int p = pv[v];
    if (p >= 0) {
      low[p] = std::min(low[p], low[v]);
    }
  }
  return low;
}

// two_edge_components(n, edges): the component of each vertex, numbered 0, 1, .... Two vertices are in the same
// component if and only if they stay connected whichever single edge is removed.
inline std::vector<int> two_edge_components(int n, const std::vector<std::pair<int, int>> &edges) {
  std::vector<int> vs;
  std::vector<int> rk(n, -1), pv(n, -1), pe(n, -1);
  dfs_forest(n, edges, vs, rk, pv, pe);
  std::vector<int> low = low_ranks(n, edges, vs, rk, pv, pe);
  std::vector<int> comp(n);
  int c = 0;
  for (int i = 0; i < n; i++) {
    int v = vs[i];
    if (low[v] == rk[v]) {
      comp[v] = c;
      c++;
    } else {
      comp[v] = comp[pv[v]];
    }
  }
  return comp;
}

// biconnected_components(n, edges): the edges (as indices, increasing) of each component. Every edge is in exactly one
// component, and two different edges are in the same one if and only if some simple cycle contains both. A bridge and a
// loop are components by themselves; an isolated vertex is in none.
inline std::vector<std::vector<int>> biconnected_components(int n, const std::vector<std::pair<int, int>> &edges) {
  std::vector<int> vs;
  std::vector<int> rk(n, -1), pv(n, -1), pe(n, -1);
  dfs_forest(n, edges, vs, rk, pv, pe);
  std::vector<int> low = low_ranks(n, edges, vs, rk, pv, pe);
  std::vector<int> id(n, -1);  // the component of the edge from v to its parent
  int c = 0;
  for (int i = 0; i < n; i++) {
    int v = vs[i];
    int p = pv[v];
    if (p >= 0) {
      if (low[v] >= rk[p]) {
        id[v] = c;
        c++;
      } else {
        id[v] = id[p];
      }
    }
  }
  int m = edges.size();
  // an edge belongs to the component of its lower endpoint
  std::vector<int> k(m);
  for (int i = 0; i < m; i++) {
    int a = edges[i].first;
    int b = edges[i].second;
    if (a == b) {
      k[i] = c;
      c++;
    } else {
      k[i] = rk[a] < rk[b] ? id[b] : id[a];
    }
  }
  std::vector<std::vector<int>> res(c);
  for (int i = 0; i < m; i++) {
    res[k[i]].push_back(i);
  }
  return res;
}

} // namespace cp
