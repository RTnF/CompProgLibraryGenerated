#pragma once
#include "../fps/bitwise_convolution.hpp"
#include <vector>

namespace cp {

// adj[v]: the set (a bitmask) of the vertices adjacent to v.
inline std::vector<int> adjacency_masks(int n, const std::vector<int> &from, const std::vector<int> &to) {
  int m = from.size();
  std::vector<int> adj(n, 0);
  for (int e = 0; e < m; e++) {
    adj[from[e]] = adj[from[e]] | (1 << to[e]);
    adj[to[e]] = adj[to[e]] | (1 << from[e]);
  }
  return adj;
}

// For each set of vertices, 1 if it is independent and 0 otherwise. O(2^n).
inline std::vector<long long> independent_sets(int n, const std::vector<int> &adj) {
  std::vector<long long> ind(1 << n, 0);
  ind[0] = 1;
  for (int v = 0; v < n; v++) {
    for (int s = 0; s < (1 << v); s++) {
      ind[(1 << v) + s] = (adj[v] & s) == 0 ? ind[s] : 0;
    }
  }
  return ind;
}

// For each set, 1 if it is the union of a set of f and a set of g, and 0 otherwise (f and g are also so). O(2^n n).
inline std::vector<long long> union_sets(const std::vector<long long> &f, const std::vector<long long> &g) {
  std::vector<long long> h = or_convolution(f, g);
  int size = h.size();
  for (int s = 0; s < size; s++) {
    h[s] = h[s] == 0 ? 0 : 1;
  }
  return h;
}

// The chromatic number of the undirected graph of the vertices 0, ..., n - 1 and the edges from[e] -- to[e]: the least
// number of colors such that adjacent vertices can have different ones. O(2^n n log n + m) time, O(2^n log n) space.
// Preconditions: 0 <= n < 30, 0 <= from[e], to[e] < n, from[e] != to[e].
inline int chromatic_number(int n, const std::vector<int> &from, const std::vector<int> &to) {
  if (n == 0) {
    return 0;
  }
  int full = (1 << n) - 1;
  std::vector<std::vector<long long>> power; // power[i]: the sets colored by 2^i colors
  power.push_back(independent_sets(n, adjacency_masks(n, from, to)));
  int top = 0;
  while (power[top][full] == 0) {
    power.push_back(union_sets(power[top], power[top]));
    top++;
  }
  std::vector<long long> cur(1 << n, 0); // the sets colored by total colors
  cur[0] = 1;
  int total = 0;
  for (int i = top - 1; i >= 0; i--) {
    std::vector<long long> next = union_sets(cur, power[i]);
    if (next[full] == 0) {
      cur = next;
      total += 1 << i;
    }
  }
  return total + 1;
}

} // namespace cp
