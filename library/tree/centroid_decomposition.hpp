#pragma once
#include <utility>
#include <vector>
#include "../graph/csr_build.hpp"

namespace cp {

// One step of the centroid decomposition. The vertices v with removed[v] == 0 that are reached from t without passing a
// removed vertex form the component K of t; t must be its top (t is the root 0, or the parent of t in the tree rooted
// at 0 is removed). Visits K by BFS from t into que[0 .. |K|), sets bp[x] to the BFS parent (bp[t] = -1) and sz[x] to
// the size of the part of K below x, and returns a centroid of K: the vertex c with the smallest sz[c] among those
// with 2 sz[c] >= |K| (the first in BFS order on ties). Every component of K without c then has at most |K| / 2
// vertices. Time O(|K| + the sum of the degrees in K).
inline int centroid_find(int t, const std::vector<int> &head, const std::vector<int> &target,
                         const std::vector<int> &removed, std::vector<int> &bp, std::vector<int> &sz,
                         std::vector<int> &que) {
  que[0] = t;
  bp[t] = -1;
  int tail = 1;
  int k = 0;
  while (k < tail) {
    int x = que[k];
    sz[x] = 1;
    for (int e = head[x]; e < head[x + 1]; e++) {
      int w = target[e];
      if (w != bp[x] && removed[w] == 0) {
        bp[w] = x;
        que[tail] = w;
        tail += 1;
      }
    }
    k += 1;
  }
  for (int i = tail - 1; i >= 1; i--) {
    int x = que[i];
    sz[bp[x]] += sz[x];
  }
  int c = t;
  for (int i = 0; i < tail; i++) {
    int x = que[i];
    if (2 * sz[x] >= tail && sz[x] < sz[c]) {
      c = x;
    }
  }
  return c;
}

// Centroid decomposition of a tree on 0 .. n-1 given by its n - 1 edges. Returns (par, dep): par[v] is the parent of v
// in the centroid tree (-1 for its root) and dep[v] its depth there (0 for the root). With comp(v) = the vertices
// below v in the centroid tree (v included):
// - comp(v) is connected in the tree, v is a centroid of it: every child u of v has 2 |comp(u)| <= |comp(v)|;
// - for every edge (x, y) of the tree, x is in comp(y) or y is in comp(x), so the children's comp are exactly the
//   components of comp(v) without v;
// - dep[v] <= log2 n.
// Preconditions: the edges form a tree (1 <= n, edges.size() == n - 1, connected), n < 2^30. Time O(n log n).
inline std::pair<std::vector<int>, std::vector<int>> centroid_decomposition(
    int n, const std::vector<std::pair<int, int>> &edges) {
  int m = edges.size();
  std::vector<int> from(2 * m);
  std::vector<int> to(2 * m);
  for (int e = 0; e < m; e++) {
    from[2 * e] = edges[e].first;
    to[2 * e] = edges[e].second;
    from[2 * e + 1] = edges[e].second;
    to[2 * e + 1] = edges[e].first;
  }
  std::vector<int> head(n + 1, 0);
  std::vector<int> target(2 * m);
  std::vector<int> pos(n);
  csr_build(from, to, head, target, pos, n);
  std::vector<int> par(n, -1);
  std::vector<int> dep(n, 0);
  std::vector<int> removed(n, 0);
  std::vector<int> bp(n, -1);
  std::vector<int> sz(n, 0);
  std::vector<int> que(n, 0);
  std::vector<int> st;
  std::vector<int> sp;
  std::vector<int> sd;
  st.push_back(0);
  sp.push_back(-1);
  sd.push_back(0);
  while (!st.empty()) {
    int t = st.back();
    int p = sp.back();
    int d = sd.back();
    st.pop_back();
    sp.pop_back();
    sd.pop_back();
    int c = centroid_find(t, head, target, removed, bp, sz, que);
    par[c] = p;
    dep[c] = d;
    removed[c] = 1;
    for (int e = head[c]; e < head[c + 1]; e++) {
      int w = target[e];
      if (removed[w] == 0) {
        st.push_back(w == bp[c] ? t : w);
        sp.push_back(c);
        sd.push_back(d + 1);
      }
    }
  }
  return {par, dep};
}

} // namespace cp
