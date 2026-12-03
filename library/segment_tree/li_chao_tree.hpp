#pragma once
#include <limits>
#include <vector>

namespace cp {

// Li Chao tree: the lines y = a x + b added so far, queried for the minimum at fixed coordinates.
// xs: the query coordinates, strictly increasing. add_line(a, b): add the line. get_min(i): the minimum over the
// added lines at x = xs[i] (std::numeric_limits<T>::max() when no line was added).
// T is a totally ordered ring (long long, ...). Preconditions: 0 <= i < xs.size() < 2^30, the values a x + b fit
// in T. Time O(log n) per operation.
template <class T> class LiChaoTree {
  int n_;
  std::vector<T> xs_;
  std::vector<T> a_, b_;
  std::vector<bool> has_;

public:
  explicit LiChaoTree(const std::vector<T> &xs)
      : n_(xs.size()), xs_(xs), a_(4 * xs.size() + 4, T(0)), b_(4 * xs.size() + 4, T(0)),
        has_(4 * xs.size() + 4, false) {}

  void add_line(T a, T b) {
    if (n_ == 0) {
      return;
    }
    int k = 1, l = 0, r = n_;
    while (true) {
      if (!has_[k]) {
        a_[k] = a;
        b_[k] = b;
        has_[k] = true;
        return;
      }
      int m = (l + r) / 2;
      T xl = xs_[l], xm = xs_[m], xr = xs_[r - 1];
      T fa = a_[k], fb = b_[k];
      bool lower_l = a * xl + b < fa * xl + fb;
      bool lower_m = a * xm + b < fa * xm + fb;
      bool lower_r = a * xr + b < fa * xr + fb;
      // keep the better line at the middle in this node; push the other one down
      a_[k] = lower_m ? a : fa;
      b_[k] = lower_m ? b : fb;
      bool go_l = lower_m ? !lower_l : lower_l;
      bool go_r = lower_m ? !lower_r : lower_r;
      T pa = lower_m ? fa : a;
      T pb = lower_m ? fb : b;
      a = pa;
      b = pb;
      if (r - l == 1) {
        return;
      }
      if (go_l) {
        k = 2 * k;
        r = m;
      } else if (go_r) {
        k = 2 * k + 1;
        l = m;
      } else {
        return;
      }
    }
  }

  T get_min(int i) const {
    T res = std::numeric_limits<T>::max();
    int k = 1, l = 0, r = n_;
    while (true) {
      T v = has_[k] ? a_[k] * xs_[i] + b_[k] : res;
      res = v < res ? v : res;
      if (r - l == 1) {
        return res;
      }
      int m = (l + r) / 2;
      if (i < m) {
        k = 2 * k;
        r = m;
      } else {
        k = 2 * k + 1;
        l = m;
      }
    }
  }
};

} // namespace cp
