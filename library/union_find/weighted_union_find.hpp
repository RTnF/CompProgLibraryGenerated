#pragma once
#include <vector>

namespace cp {

// Union-find with potentials: maintains values pot[0 .. n-1] up to a constant per component under constraints
// pot[b] - pot[a] = w. Union by size and path compression (no recursion).
// - unite(a, b, w): add pot[b] - pot[a] = w; returns false (and changes nothing) if it contradicts the known ones.
// - same(a, b), root(a), size(a), diff(a, b) = pot[b] - pot[a] (a and b in the same component).
// T is an additive group (int, long long, ...). Preconditions: 0 <= n < 2^31, vertices in [0, n), the potentials fit
// in T. Time O(log n) per operation.
template <class T> class WeightedUnionFind {
  std::vector<int> par_;  // root: -(component size), otherwise the parent
  std::vector<T> diff_;   // pot[v] - pot[parent of v] (0 at a root)

public:
  explicit WeightedUnionFind(int n) : par_(n, -1), diff_(n, T(0)) {}

  int root(int a) {
    int r = a;
    T w = T(0);
    while (par_[r] >= 0) {
      w += diff_[r];
      r = par_[r];
    }
    // second pass: link every vertex of the path to the root, keeping its potential relative to the root
    int x = a;
    while (par_[x] >= 0) {
      int nx = par_[x];
      T wx = diff_[x];
      par_[x] = r;
      diff_[x] = w;
      w -= wx;
      x = nx;
    }
    return r;
  }

  // pot[a] - pot[root(a)]
  T weight(int a) {
    root(a);
    return par_[a] < 0 ? T(0) : diff_[a];
  }

  bool same(int a, int b) { return root(a) == root(b); }

  T diff(int a, int b) { return weight(b) - weight(a); }

  int size(int a) { return -par_[root(a)]; }

  bool unite(int a, int b, T w) {
    T wa = weight(a), wb = weight(b);
    int x = root(a), y = root(b);
    if (x == y) {
      return wb - wa == w;
    }
    // pot[y] - pot[x] = w + wa - wb
    T d = w + wa - wb;
    if (-par_[x] < -par_[y]) {
      par_[y] += par_[x];
      par_[x] = y;
      diff_[x] = -d;
    } else {
      par_[x] += par_[y];
      par_[y] = x;
      diff_[y] = d;
    }
    return true;
  }
};

} // namespace cp
