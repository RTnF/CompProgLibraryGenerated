#pragma once
#include <map>
#include <utility>
#include <vector>

#include "../union_find/rollback_union_find.hpp"

namespace cp {

// Adds e to the nodes of the segment tree seg (seg.size() = 2 N, N a power of two, the leaves are N .. 2 N - 1) that
// cover the leaves l, .., r - 1. 0 <= l, r <= N. O(log N).
inline void cover_interval(std::vector<std::vector<int>> &seg, int l, int r, int e) {
  int size = seg.size();
  int x = l + size / 2;
  int y = r + size / 2;
  while (x < y) {
    if (x % 2 == 1) {
      seg[x].push_back(e);
      x++;
    }
    if (y % 2 == 1) {
      y--;
      seg[y].push_back(e);
    }
    x /= 2;
    y /= 2;
  }
}

// Connectivity of a graph on the vertices 0, .., n - 1 under additions and deletions of undirected edges, offline: call
// add / erase / same in the order of time, then solve().
// - add(u, v): adds an edge (parallel edges and loops are allowed). erase(u, v): deletes one of the edges {u, v}.
// - same(u, v): asks whether u and v are connected now.
// - solve(): the answers of the queries, in their order.
// Preconditions: 0 <= u, v < n < 2^31, an edge {u, v} exists when it is erased, and at most 2^29 calls.
// Time O(log q) per call, solve O(n + q log q log n) for q calls.
class OfflineDynamicConnectivity {
  int n_;
  std::vector<int> kind_;           // 0: add, 1: erase, 2: same
  std::vector<int> a_;              // the vertices, a_[t] <= b_[t]
  std::vector<int> b_;
  std::vector<int> id_;             // the first call with the same vertices
  std::map<long long, int> first_;  // a n + b -> that call

  void push(int kind, int u, int v) {
    if (u > v) {
      int w = u;
      u = v;
      v = w;
    }
    long long key = static_cast<long long>(u) * n_ + v;
    int e = kind_.size();
    auto it = first_.lower_bound(key);
    if (!(it == first_.end()) && it->first == key) {
      e = it->second;
    } else {
      first_[key] = e;
    }
    kind_.push_back(kind);
    a_.push_back(u);
    b_.push_back(v);
    id_.push_back(e);
  }

  // The segment tree over the times (size leaves): the edge e is in the nodes covering the times at which it exists.
  std::vector<std::vector<int>> lifetimes(int size) const {
    int q = kind_.size();
    std::vector<std::vector<int>> seg(2 * size);
    std::vector<int> count(q, 0);
    std::vector<int> since(q, 0);
    for (int t = 0; t < q; t++) {
      int e = id_[t];
      if (kind_[t] == 0) {
        if (count[e] == 0) {
          since[e] = t;
        }
        count[e]++;
      } else if (kind_[t] == 1) {
        count[e]--;
        if (count[e] == 0) {
          cover_interval(seg, since[e], t, e);
        }
      }
    }
    for (int e = 0; e < q; e++) {
      if (count[e] > 0) {
        cover_interval(seg, since[e], q, e);
      }
    }
    return seg;
  }

public:
  explicit OfflineDynamicConnectivity(int n) : n_(n) {}

  void add(int u, int v) { push(0, u, v); }

  void erase(int u, int v) { push(1, u, v); }

  void same(int u, int v) { push(2, u, v); }

  std::vector<bool> solve() const {
    int q = kind_.size();
    int h = 0;
    int size = 1;
    while (size < q) {
      h++;
      size *= 2;
    }
    std::vector<std::vector<int>> seg = lifetimes(size);
    RollbackUnionFind uf(n_);
    std::vector<int> saved(h + 1, 0);  // per height: the merges made in the nodes above
    std::vector<bool> res;
    for (int t = 0; t < q; t++) {
      // the nodes of height <= k above the leaf t are entered now
      int k = 0;
      int p = 2;
      while (k < h && t % p == 0) {
        k++;
        p *= 2;
      }
      uf.rollback(saved[k]);
      for (int j = k; j >= 0; j--) {
        saved[j] = uf.snapshot();
        for (int e : seg[(t + size) >> j]) {
          uf.unite(a_[e], b_[e]);
        }
      }
      if (kind_[t] == 2) {
        res.push_back(uf.same(a_[t], b_[t]));
      }
    }
    return res;
  }
};

} // namespace cp
