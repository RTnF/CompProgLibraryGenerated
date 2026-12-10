#pragma once
#include <cassert>
#include <vector>

namespace cp {

// A segment tree whose past versions stay available. M is a monoid class with a static M::e() and an op(M, M) found by
// argument-dependent lookup (for example the classes of algebraic_structure/monoid.hpp). Version 0 is the initial
// array; every set makes a new version. n <= 2^29, and the number of nodes 2 * 2^h + (number of sets) * (h + 1) is below
// 2^31, where 2^h is the least power of two that is at least n. Construction O(n); set, get and product O(log n).
template <class M> class PersistentSegmentTree {
  int n, h;                  // the leaves of every version are at depth h
  std::vector<int> lc, rc;   // the children of a node
  std::vector<M> val;        // the product of the subtree
  std::vector<int> roots;    // the root of a version

public:
  PersistentSegmentTree(int n_) : PersistentSegmentTree(std::vector<M>(n_, M::e())) {}
  PersistentSegmentTree(const std::vector<M> &v) : n(v.size()) {
    h = 0;
    while ((1 << h) < n) {
      h++;
    }
    int w = 1 << h;
    lc = std::vector<int>(2 * w);
    rc = std::vector<int>(2 * w);
    val = std::vector<M>(2 * w, M::e());
    for (int i = 0; i < n; i++) {
      val[w + i] = v[i];
    }
    for (int i = w - 1; i >= 1; i--) {
      lc[i] = 2 * i;
      rc[i] = 2 * i + 1;
      val[i] = op(val[2 * i], val[2 * i + 1]);
    }
    roots = std::vector<int>(1, 1);
  }

  // The number of versions.
  int versions() { return roots.size(); }

  // A new version: the version ver with v[i] = x. Returns its number (the previous versions()).
  int set(int ver, int i, M x) {
    assert(0 <= ver && ver < (int)roots.size());
    assert(0 <= i && i < n);
    std::vector<int> path;
    int cur = roots[ver];
    for (int d = h - 1; d >= 0; d--) {
      path.push_back(cur);
      if ((i >> d) % 2 == 0) {
        cur = lc[cur];
      } else {
        cur = rc[cur];
      }
    }
    int id = val.size();
    lc.push_back(0);
    rc.push_back(0);
    val.push_back(x);
    for (int d = 0; d < h; d++) {
      int old = path[h - 1 - d];
      int l = id, r = id;
      if ((i >> d) % 2 == 0) {
        r = rc[old];
      } else {
        l = lc[old];
      }
      id = val.size();
      M y = op(val[l], val[r]);
      lc.push_back(l);
      rc.push_back(r);
      val.push_back(y);
    }
    int res = roots.size();
    roots.push_back(id);
    return res;
  }

  // v[i] of the version ver.
  M get(int ver, int i) {
    assert(0 <= ver && ver < (int)roots.size());
    assert(0 <= i && i < n);
    int cur = roots[ver];
    for (int d = h - 1; d >= 0; d--) {
      if ((i >> d) % 2 == 0) {
        cur = lc[cur];
      } else {
        cur = rc[cur];
      }
    }
    return val[cur];
  }

  // op(v[l], .., v[r-1]) of the version ver (M::e() when l == r).
  M product(int ver, int l, int r) {
    assert(0 <= ver && ver < (int)roots.size());
    assert(0 <= l && l <= r && r <= n);
    if (l == r) {
      return M::e();
    }
    int t = r - 1;  // the leaves l .. t
    int cur = roots[ver];
    int d = h;  // cur has 2^d leaves and contains l and t
    while (d > 0 && (l >> (d - 1)) == (t >> (d - 1))) {
      d--;
      if ((l >> d) % 2 == 0) {
        cur = lc[cur];
      } else {
        cur = rc[cur];
      }
    }
    if (d == 0) {
      return val[cur];
    }
    int a = lc[cur], b = rc[cur];  // l is below a and t is below b
    M x = M::e(), y = M::e();
    for (int k = d - 2; k >= 0; k--) {
      if ((l >> k) % 2 == 0) {
        x = op(val[rc[a]], x);
        a = lc[a];
      } else {
        a = rc[a];
      }
      if ((t >> k) % 2 == 0) {
        b = lc[b];
      } else {
        y = op(y, val[lc[b]]);
        b = rc[b];
      }
    }
    x = op(val[a], x);
    y = op(y, val[b]);
    return op(x, y);
  }
};

}  // namespace cp
