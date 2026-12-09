#pragma once
#include <vector>

namespace cp {

// slide_min(a, k)[i] is a minimum of the window a[i, i + k) for i = 0 .. n - k: an element of the window that no
// element of the window is less than. T needs a strict weak order <. Preconditions: 1 <= k <= n = |a| < 2^30.
// Monotone queue of indices kept in q[h, t) (values strictly increasing). Time O(n), extra space O(n).
template <class T> std::vector<T> slide_min(const std::vector<T> &a, int k) {
  int n = a.size();
  std::vector<int> q(n);
  std::vector<T> res;
  int h = 0;
  int t = 0;
  for (int i = 0; i < n; i++) {
    while (t > h && !(a[q[t - 1]] < a[i])) {
      t -= 1;
    }
    q[t] = i;
    t += 1;
    if (q[h] <= i - k) {
      h += 1;
    }
    if (i >= k - 1) {
      res.push_back(a[q[h]]);
    }
  }
  return res;
}

// slide_max(a, k)[i] is a maximum of the window a[i, i + k): an element of the window that is less than no element
// of the window. Same preconditions and complexity as slide_min.
template <class T> std::vector<T> slide_max(const std::vector<T> &a, int k) {
  int n = a.size();
  std::vector<int> q(n);
  std::vector<T> res;
  int h = 0;
  int t = 0;
  for (int i = 0; i < n; i++) {
    while (t > h && !(a[i] < a[q[t - 1]])) {
      t -= 1;
    }
    q[t] = i;
    t += 1;
    if (q[h] <= i - k) {
      h += 1;
    }
    if (i >= k - 1) {
      res.push_back(a[q[h]]);
    }
  }
  return res;
}

} // namespace cp
