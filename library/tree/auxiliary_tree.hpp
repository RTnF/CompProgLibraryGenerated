#pragma once
#include "hld.hpp"
#include <algorithm>
#include <utility>
#include <vector>

namespace cp {

// The auxiliary (virtual) tree of the vertices vs of the tree of h: the smallest set of vertices that contains vs and
// is closed under the lowest common ancestor. Returns (vertices, parents): the vertices in preorder (increasing
// h.pos), and for each of them the index in this list of its nearest proper ancestor in the list (-1 for the first
// vertex, the ancestor of all). At most 2k - 1 vertices for k = |vs| >= 1; both lists are empty if vs is empty.
// vs may contain duplicates, in any order.
// Preconditions: every element of vs is a vertex of the tree, 2k < 2^31. O(k (log k + log n)).
inline std::pair<std::vector<int>, std::vector<int>> auxiliary_tree(const HLD &h, const std::vector<int> &vs) {
  std::vector<int> ps; // positions
  for (int v : vs) {
    ps.push_back(h.pos(v));
  }
  std::sort(ps.begin(), ps.end());
  ps.erase(std::unique(ps.begin(), ps.end()), ps.end());
  const std::vector<int> &order = h.order();
  int k = ps.size();
  for (int i = 0; i < k - 1; i++) {
    int a = h.lca(order[ps[i]], order[ps[i + 1]]);
    ps.push_back(h.pos(a));
  }
  std::sort(ps.begin(), ps.end());
  ps.erase(std::unique(ps.begin(), ps.end()), ps.end());
  int m = ps.size();
  std::vector<int> vertices, parents;
  for (int i = 0; i < m; i++) {
    int v = order[ps[i]];
    int parent = -1;
    if (i > 0) {
      int a = h.lca(vertices[i - 1], v);
      int p = h.pos(a);
      parent = std::lower_bound(ps.begin(), ps.end(), p) - ps.begin();
    }
    vertices.push_back(v);
    parents.push_back(parent);
  }
  return std::pair<std::vector<int>, std::vector<int>>(vertices, parents);
}

} // namespace cp
