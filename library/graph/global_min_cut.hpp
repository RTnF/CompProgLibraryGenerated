#pragma once
#include <utility>
#include <vector>

namespace cp {

// A maximum adjacency order of the groups: the vertices x with group[x] = x, each of which has the greatest total
// weight of the edges a[u][x] from the previous ones u. O(n^2).
template <class T>
std::vector<int> adjacency_order(const std::vector<std::vector<T>> &a, const std::vector<int> &group) {
  int n = group.size();
  std::vector<T> d(n, T(0));
  std::vector<int> used(n, 0);
  std::vector<int> order;
  for (int k = 0; k < n; k++) {
    int v = -1;
    for (int x = 0; x < n; x++) {
      if (group[x] == x && used[x] == 0 && (v < 0 || d[v] < d[x])) {
        v = x;
      }
    }
    if (v >= 0) {
      used[v] = 1;
      order.push_back(v);
      for (int x = 0; x < n; x++) {
        d[x] = d[x] + a[v][x];
      }
    }
  }
  return order;
}

// The total weight of the edges between the last vertex of the order and the others.
template <class T> T last_weight(const std::vector<std::vector<T>> &a, const std::vector<int> &order) {
  int k = order.size();
  int t = order[k - 1];
  T res = 0;
  for (int i = 0; i < k - 1; i++) {
    res = res + a[order[i]][t];
  }
  return res;
}

// The matrix of the weights after the vertex t is merged into s.
template <class T>
std::vector<std::vector<T>> merge_vertices(const std::vector<std::vector<T>> &a, int s, int t) {
  int n = a.size();
  std::vector<std::vector<T>> res = a;
  for (int x = 0; x < n; x++) {
    if (x != s) {
      T c = a[s][x] + a[t][x];
      res[s][x] = c;
      res[x][s] = c;
    }
  }
  return res;
}

// The groups after the group t is merged into the group s.
inline std::vector<int> merge_groups(const std::vector<int> &group, int s, int t) {
  int n = group.size();
  std::vector<int> res(n, 0);
  for (int x = 0; x < n; x++) {
    res[x] = group[x] == t ? s : group[x];
  }
  return res;
}

// 1 for the vertices of the group t and 0 for the others.
inline std::vector<int> group_side(const std::vector<int> &group, int t) {
  int n = group.size();
  std::vector<int> res(n, 0);
  for (int x = 0; x < n; x++) {
    res[x] = group[x] == t ? 1 : 0;
  }
  return res;
}

// The matrix of the total weights of the edges between two vertices. O(n^2 + m).
template <class T>
std::vector<std::vector<T>> weight_matrix(int n, const std::vector<int> &from, const std::vector<int> &to,
                                          const std::vector<T> &cost) {
  int m = cost.size();
  std::vector<std::vector<T>> a(n, std::vector<T>(n, T(0)));
  for (int e = 0; e < m; e++) {
    int u = from[e];
    int v = to[e];
    if (u != v) {
      a[u][v] = a[u][v] + cost[e];
      a[v][u] = a[v][u] + cost[e];
    }
  }
  return a;
}

// The global minimum cut (Stoer and Wagner): divides the vertices 0, ..., n - 1 of the undirected graph of the edges
// from[e] -- to[e] of weight cost[e] into two nonempty parts with the least total weight of the edges between them.
// Returns {the total weight, side}: side[x] is 0 or 1. O(n^3 + m) time, O(n^2) space.
// Preconditions: n >= 2, 0 <= from[e], to[e] < n, cost[e] >= 0, the sum of cost fits in T.
template <class T>
std::pair<T, std::vector<int>> global_min_cut(int n, const std::vector<int> &from, const std::vector<int> &to,
                                              const std::vector<T> &cost) {
  std::vector<std::vector<T>> a = weight_matrix(n, from, to, cost);
  std::vector<int> group(n, 0);  // the vertex x is merged into group[x]
  for (int x = 0; x < n; x++) {
    group[x] = x;
  }
  T best = 0;
  std::vector<int> side(n, 0);
  for (int i = 0; i < n - 1; i++) {
    std::vector<int> order = adjacency_order(a, group);
    int k = order.size();
    int s = order[k - 2];
    int t = order[k - 1];
    T c = last_weight(a, order);
    if (i == 0 || c < best) {
      best = c;
      side = group_side(group, t);
    }
    a = merge_vertices(a, s, t);
    group = merge_groups(group, s, t);
  }
  std::pair<T, std::vector<int>> result(best, side);
  return result;
}

}  // namespace cp
