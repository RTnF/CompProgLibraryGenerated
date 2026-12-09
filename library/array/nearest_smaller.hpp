#pragma once
#include <vector>

namespace cp {

// nearest_smaller_left(a)[i] is the largest j < i with a[j] < a[i], or -1 when there is none.
// T needs a strict weak order <. Precondition: |a| < 2^30. Monotone stack of indices st[0, t). Time O(n), space O(n).
template <class T> std::vector<int> nearest_smaller_left(const std::vector<T> &a) {
  int n = a.size();
  std::vector<int> res(n);
  std::vector<int> st(n);
  int t = 0;
  for (int i = 0; i < n; i++) {
    while (t > 0 && !(a[st[t - 1]] < a[i])) {
      t -= 1;
    }
    res[i] = t > 0 ? st[t - 1] : -1;
    st[t] = i;
    t += 1;
  }
  return res;
}

// nearest_smaller_right(a)[i] is the smallest j > i with a[j] < a[i], or n = |a| when there is none.
// Same preconditions and complexity as nearest_smaller_left.
template <class T> std::vector<int> nearest_smaller_right(const std::vector<T> &a) {
  int n = a.size();
  std::vector<int> res(n);
  std::vector<int> st(n);
  int t = 0;
  for (int i = n - 1; i >= 0; i--) {
    while (t > 0 && !(a[st[t - 1]] < a[i])) {
      t -= 1;
    }
    res[i] = t > 0 ? st[t - 1] : n;
    st[t] = i;
    t += 1;
  }
  return res;
}

// largest_rectangle(h) is the largest area of an axis-parallel rectangle inside the histogram with bars of width 1
// and heights h: the maximum of (hi - lo) * min(h[lo, hi)), 0 when h is empty.
// Preconditions: |h| < 2^30, h[i] >= 0 and the areas fit long long. Time O(n), space O(n).
inline long long largest_rectangle(const std::vector<long long> &h) {
  int n = h.size();
  std::vector<int> l = nearest_smaller_left(h);
  std::vector<int> r = nearest_smaller_right(h);
  long long best = 0;
  for (int i = 0; i < n; i++) {
    long long area = h[i] * (r[i] - l[i] - 1);
    if (area > best) {
      best = area;
    }
  }
  return best;
}

} // namespace cp
