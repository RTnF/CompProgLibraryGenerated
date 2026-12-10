#pragma once
#include <optional>
#include <utility>
#include <vector>

namespace cp {

// For the function x -> up[x] on the vertices 0, ..., n - 1 with up[r] = r: a vertex on a cycle other than the loop
// of r, or -1 when every vertex reaches r. O(n).
inline int cycle_vertex(const std::vector<int> &up, int r) {
  int n = up.size();
  std::vector<int> col(n, 0);
  int v = -1;
  for (int b = 0; b < n; b++) {
    if (v < 0) {
      int x = b;
      while (x != r && col[x] == 0) {
        col[x] = b + 1;
        x = up[x];
      }
      if (x != r && col[x] == b + 1) {
        v = x;
      }
    }
  }
  return v;
}

// The vertices x of a directed graph are contracted into the nodes p[x]. Returns for every node b other than r an edge
// of the least weight w among the edges from[e] -> to[e] into b from another node (-1 if there is none, and for r and
// the vertices that represent no node). O(n + m).
template <class T>
std::vector<int> entering_edges(const std::vector<int> &p, int r, const std::vector<int> &from,
                                const std::vector<int> &to, const std::vector<T> &w) {
  int n = p.size();
  int m = w.size();
  std::vector<int> into(n, -1);
  for (int e = 0; e < m; e++) {
    int a = p[from[e]];
    int b = p[to[e]];
    if (a != b && b != r) {
      if (into[b] < 0) {
        into[b] = e;
      } else if (w[e] < w[into[b]]) {
        into[b] = e;
      }
    }
  }
  return into;
}

// Whether every node other than r has an edge into it.
inline bool all_entered(const std::vector<int> &p, int r, const std::vector<int> &into) {
  int n = p.size();
  bool ok = true;
  for (int x = 0; x < n; x++) {
    if (p[x] == x && x != r && into[x] < 0) {
      ok = false;
    }
  }
  return ok;
}

// The node from which the edge into[x] comes for the nodes x other than r, and r for the other vertices.
inline std::vector<int> node_parents(const std::vector<int> &p, int r, const std::vector<int> &from,
                                     const std::vector<int> &into) {
  int n = p.size();
  std::vector<int> up(n, r);
  for (int x = 0; x < n; x++) {
    if (p[x] == x && x != r) {
      up[x] = p[from[into[x]]];
    }
  }
  return up;
}

// Decreases the weight of every edge into a node b other than r from another node by the weight of into[b].
template <class T>
std::vector<T> reduced_weights(const std::vector<int> &p, int r, const std::vector<int> &from,
                               const std::vector<int> &to, const std::vector<int> &into, const std::vector<T> &w) {
  int m = w.size();
  std::vector<T> res(m, T(0));
  for (int e = 0; e < m; e++) {
    int a = p[from[e]];
    int b = p[to[e]];
    if (a != b && b != r) {
      res[e] = w[e] - w[into[b]];
    } else {
      res[e] = w[e];
    }
  }
  return res;
}

// Contracts the cycle v -> up[v] -> ... -> v into the node v.
inline std::vector<int> contract_cycle(const std::vector<int> &p, const std::vector<int> &up, int v) {
  int n = p.size();
  std::vector<int> on(n, 0);
  int y = v;
  for (int i = 0; i < n; i++) {
    on[y] = 1;
    y = up[y];
  }
  std::vector<int> res(n, 0);
  for (int x = 0; x < n; x++) {
    if (on[p[x]] != 0) {
      res[x] = v;
    } else {
      res[x] = p[x];
    }
  }
  return res;
}

// The edges into the nodes of p from the edges e[b] into the nodes b of q, where q is p after the contraction of a cycle
// of the edges into[x]: e[b] replaces the edge into the node of p that it enters.
inline std::vector<int> expand_cycle(const std::vector<int> &p, const std::vector<int> &into, const std::vector<int> &q,
                                     const std::vector<int> &e, int r, const std::vector<int> &to) {
  int n = p.size();
  std::vector<int> res(n, -1);
  for (int x = 0; x < n; x++) {
    if (p[x] == x && x != r) {
      int f = e[q[x]];
      if (p[to[f]] == x) {
        res[x] = f;
      } else {
        res[x] = into[x];
      }
    }
  }
  return res;
}

// The minimum arborescence of the root r (Chu-Liu and Edmonds): the edges of the least total weight by which r reaches
// every vertex of the directed graph of the vertices 0, ..., n - 1 and the edges from[e] -> to[e] of weight cost[e],
// which may be negative. Returns {the total weight, into}: into[v] is the edge that enters v (-1 for r); nullopt when
// some vertex cannot be reached from r. O(n (n + m)) time, which is O(n m) when the result exists, and O(n^2 + m) space.
// Preconditions: 0 <= r < n, 0 <= from[e], to[e] < n, 2 max|cost[e]| and n max|cost[e]| fit in T.
template <class T>
std::optional<std::pair<T, std::vector<int>>> minimum_arborescence(int n, int r, const std::vector<int> &from,
                                                                   const std::vector<int> &to,
                                                                   const std::vector<T> &cost) {
  std::vector<int> p(n, 0);  // the vertex x is contracted into the node p[x]
  for (int x = 0; x < n; x++) {
    p[x] = x;
  }
  std::vector<T> w = cost;  // the reduced weights
  std::vector<int> into(n, -1);
  std::vector<std::vector<int>> ps, bs;  // p and into of the previous levels
  bool ok = true;
  while (true) {
    into = entering_edges(p, r, from, to, w);
    if (!all_entered(p, r, into)) {
      ok = false;
      break;
    }
    std::vector<int> up = node_parents(p, r, from, into);
    int v = cycle_vertex(up, r);
    if (v < 0) {
      break;
    }
    w = reduced_weights(p, r, from, to, into, w);
    ps.push_back(p);
    bs.push_back(into);
    p = contract_cycle(p, up, v);
  }
  if (!ok) {
    return std::nullopt;
  }
  int levels = ps.size();
  for (int i = levels - 1; i >= 0; i--) {
    into = expand_cycle(ps[i], bs[i], p, into, r, to);
    p = ps[i];
  }
  T total = 0;
  for (int x = 0; x < n; x++) {
    if (x != r) {
      total = total + cost[into[x]];
    }
  }
  std::pair<T, std::vector<int>> result(total, into);
  return result;
}

}  // namespace cp
