#pragma once
#include <utility>
#include <vector>

namespace cp {

// Heavy-light decomposition of a rooted tree. g is the adjacency list of a tree on 0 .. n-1 (each edge listed in both
// directions), root is in [0, n). Vertices get positions pos(v) in 0 .. n-1 (a DFS preorder that visits the heavy child
// first), so that every heavy path and every subtree is a contiguous range of positions.
// - order(): the vertex at each position.
// - path(u, v): the vertices of the u-v path as O(log n) half-open ranges [l, r) of positions.
// - lca(u, v): the lowest common ancestor.
// - subtree(v): the range [pos(v), pos(v) + size of the subtree of v).
// Preconditions: g is a tree (connected, n - 1 edges), 1 <= n < 2^30. Build O(n), queries O(log n).
class HLD {
  int n_;
  std::vector<int> parent_, depth_, size_, heavy_, head_, pos_, order_;

public:
  HLD(const std::vector<std::vector<int>> &g, int root)
      : n_(g.size()), parent_(g.size(), -1), depth_(g.size(), 0), size_(g.size(), 1), heavy_(g.size(), -1),
        head_(g.size(), 0), pos_(g.size(), 0), order_(g.size(), 0) {
    // BFS order from the root: parents before children
    std::vector<int> bfs(n_, 0);
    bfs[0] = root;
    parent_[root] = root;
    int tail = 1;
    for (int k = 0; k < tail; k++) {
      int v = bfs[k];
      for (int w : g[v]) {
        if (w != parent_[v]) {
          parent_[w] = v;
          depth_[w] = depth_[v] + 1;
          bfs[tail] = w;
          tail++;
        }
      }
    }
    // subtree sizes and heavy children, children before parents
    for (int k = n_ - 1; k >= 1; k--) {
      int v = bfs[k];
      int p = parent_[v];
      size_[p] += size_[v];
      if (heavy_[p] == -1 || size_[heavy_[p]] < size_[v]) {
        heavy_[p] = v;
      }
    }
    // positions in BFS order: the heavy child right after its parent, then the subtrees of the other children in
    // the order of g[v] (this is the DFS preorder that visits the heavy child first)
    head_[root] = root;
    pos_[root] = 0;
    for (int k = 0; k < n_; k++) {
      int v = bfs[k];
      int next = pos_[v] + 1;
      if (heavy_[v] != -1) {
        head_[heavy_[v]] = head_[v];
        pos_[heavy_[v]] = next;
        next += size_[heavy_[v]];
      }
      for (int w : g[v]) {
        if (w != parent_[v] && w != heavy_[v]) {
          head_[w] = w;
          pos_[w] = next;
          next += size_[w];
        }
      }
    }
    for (int v = 0; v < n_; v++) {
      order_[pos_[v]] = v;
    }
  }

  int pos(int v) const { return pos_[v]; }
  const std::vector<int> &order() const { return order_; }

  int lca(int u, int v) const {
    while (head_[u] != head_[v]) {
      if (depth_[head_[u]] < depth_[head_[v]]) {
        v = parent_[head_[v]];
      } else {
        u = parent_[head_[u]];
      }
    }
    return depth_[u] < depth_[v] ? u : v;
  }

  std::vector<std::pair<int, int>> path(int u, int v) const {
    std::vector<std::pair<int, int>> res;
    while (head_[u] != head_[v]) {
      if (depth_[head_[u]] < depth_[head_[v]]) {
        res.push_back(std::pair<int, int>(pos_[head_[v]], pos_[v] + 1));
        v = parent_[head_[v]];
      } else {
        res.push_back(std::pair<int, int>(pos_[head_[u]], pos_[u] + 1));
        u = parent_[head_[u]];
      }
    }
    if (pos_[u] < pos_[v]) {
      res.push_back(std::pair<int, int>(pos_[u], pos_[v] + 1));
    } else {
      res.push_back(std::pair<int, int>(pos_[v], pos_[u] + 1));
    }
    return res;
  }

  std::pair<int, int> subtree(int v) const { return std::pair<int, int>(pos_[v], pos_[v] + size_[v]); }
};

} // namespace cp
