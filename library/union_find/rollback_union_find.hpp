#pragma once
#include <vector>

namespace cp {

// Union-find that can undo its latest merges. Union by size, no path compression.
// - unite(a, b): merges the two components; false (and no change) when they are already the same.
// - same(a, b), root(a), size(a).
// - snapshot(): the number of merges in effect. rollback(s): returns to the state at the time snapshot() was s.
// Preconditions: 0 <= n < 2^31, vertices in [0, n), 0 <= s <= snapshot().
// Time O(log n) per operation, rollback O(1) per merge undone. Space O(n).
class RollbackUnionFind {
  std::vector<int> par_;    // root: -(component size), otherwise the parent
  std::vector<int> child_;  // the merges in effect, oldest first: the root put below another root
  std::vector<int> old_;    // and its entry of par_ before the merge

public:
  explicit RollbackUnionFind(int n) : par_(n, -1) {}

  int root(int a) const {
    int r = a;
    while (par_[r] >= 0) {
      r = par_[r];
    }
    return r;
  }

  bool same(int a, int b) const { return root(a) == root(b); }

  int size(int a) const { return -par_[root(a)]; }

  bool unite(int a, int b) {
    int x = root(a);
    int y = root(b);
    if (x == y) {
      return false;
    }
    if (par_[x] > par_[y]) {
      int z = x;
      x = y;
      y = z;
    }
    child_.push_back(y);
    old_.push_back(par_[y]);
    par_[x] += par_[y];
    par_[y] = x;
    return true;
  }

  int snapshot() const { return child_.size(); }

  void rollback(int s) {
    while (int(child_.size()) > s) {
      int y = child_.back();
      int w = old_.back();
      child_.pop_back();
      old_.pop_back();
      int x = par_[y];
      par_[x] -= w;
      par_[y] = w;
    }
  }
};

} // namespace cp
