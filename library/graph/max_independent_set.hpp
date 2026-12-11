#pragma once
#include <bit>
#include <vector>

namespace cp {

// The number of elements of a set (a bitmask).
inline int set_size(long long s) {
  return std::popcount((unsigned long long)s);
}

// A vertex of the nonempty set rem to branch on: one with at most one neighbor in rem if there is any, and one with
// the most neighbors in rem otherwise. adj[v]: the set of the neighbors of v.
inline int branch_vertex(const std::vector<long long> &adj, long long rem) {
  int n = adj.size();
  int best = -1;
  int most = -1;
  for (int v = 0; v < n; v++) {
    if (((rem >> v) & 1) == 1) {
      int d = set_size(adj[v] & rem);
      if (d <= 1) {
        return v;
      }
      if (d > most) {
        most = d;
        best = v;
      }
    }
  }
  return best;
}

// A maximum independent set of the graph induced by the set rem of vertices.
inline long long independent_subset(const std::vector<long long> &adj, long long rem) {
  if (rem == 0) {
    return 0;
  }
  int v = branch_vertex(adj, rem);
  long long others = rem ^ (1LL << v);
  long long near = adj[v] & rem;
  long long with = independent_subset(adj, others ^ near) ^ (1LL << v);
  if (set_size(near) <= 1) {
    return with;
  }
  long long without = independent_subset(adj, others);
  return set_size(with) >= set_size(without) ? with : without;
}

// A maximum independent set (no two of the vertices are adjacent, in increasing order) of the undirected graph of the
// vertices 0, ..., n - 1 and the edges from[e] -- to[e]. O(1.381^n n + m) time, O(n^2) space at most.
// Preconditions: 0 <= n <= 62, 0 <= from[e], to[e] < n, from[e] != to[e].
inline std::vector<int> max_independent_set(int n, const std::vector<int> &from, const std::vector<int> &to) {
  int m = from.size();
  std::vector<long long> adj(n, 0);
  for (int e = 0; e < m; e++) {
    adj[from[e]] = adj[from[e]] | (1LL << to[e]);
    adj[to[e]] = adj[to[e]] | (1LL << from[e]);
  }
  long long s = independent_subset(adj, (1LL << n) - 1);
  std::vector<int> res;
  for (int v = 0; v < n; v++) {
    if (((s >> v) & 1) == 1) {
      res.push_back(v);
    }
  }
  return res;
}

} // namespace cp
