#pragma once
#include <algorithm>
#include <utility>
#include <vector>

namespace cp {

// The covered length under the node v of the segment tree of a sweep, from its children: the whole length total[v] if
// an interval is put on v. The nodes of the tree are 1, ..., 2 N - 1 and the leaves are N, ..., 2 N - 1.
template <class T>
T covered_length(const std::vector<int> &cnt, const std::vector<T> &total, const std::vector<T> &len, int v) {
  int size = cnt.size();
  if (cnt[v] > 0) {
    return total[v];
  }
  if (2 * v >= size) {
    return T(0);
  }
  return len[2 * v] + len[2 * v + 1];
}

// Adds d to the number of the intervals put on the node v.
template <class T>
void put_interval(std::vector<int> &cnt, const std::vector<T> &total, std::vector<T> &len, int v, int d) {
  cnt[v] += d;
  len[v] = covered_length(cnt, total, len, v);
}

// put_interval if put is true.
template <class T>
void put_interval_if(std::vector<int> &cnt, const std::vector<T> &total, std::vector<T> &len, bool put, int v, int d) {
  if (put) {
    put_interval(cnt, total, len, v, d);
  }
}

// One level of cover_leaves: the nodes between s and t whose parents are not between the parents of s and t.
template <class T>
void cover_level(std::vector<int> &cnt, const std::vector<T> &total, std::vector<T> &len, int s, int t, int d) {
  put_interval_if(cnt, total, len, s / 2 != t / 2 && s % 2 == 0, s + 1, d);
  put_interval_if(cnt, total, len, s / 2 != t / 2 && t % 2 == 1, t - 1, d);
  len[s / 2] = covered_length(cnt, total, len, s / 2);
  len[t / 2] = covered_length(cnt, total, len, t / 2);
}

// Adds (d = 1) or removes (d = -1) the interval of the leaves strictly between the leaves s < t. O(log N).
template <class T>
void cover_leaves(std::vector<int> &cnt, const std::vector<T> &total, std::vector<T> &len, int s, int t, int d) {
  while (s > 1) {
    cover_level(cnt, total, len, s, t, d);
    s /= 2;
    t /= 2;
  }
}

// The total lengths under the nodes: the leaf N + 1 + k is the interval from ys[k] to ys[k + 1]. N > ys.size().
template <class T> std::vector<T> interval_lengths(const std::vector<T> &ys) {
  int m = ys.size();
  int size = 1;
  while (size <= m) {
    size *= 2;
  }
  std::vector<T> total(2 * size, T(0));
  for (int k = 0; k < m - 1; k++) {
    total[size + 1 + k] = ys[k + 1] - ys[k];
  }
  for (int v = size - 1; v >= 1; v--) {
    total[v] = total[2 * v] + total[2 * v + 1];
  }
  return total;
}

// The area of the union of the rectangles x1[i] <= x <= x2[i], y1[i] <= y <= y2[i]. O(n log n) time, O(n) space.
// Preconditions: x1[i] <= x2[i], y1[i] <= y2[i], the differences of the coordinates and the area fit in T (integers).
template <class T>
T rectangle_union_area(const std::vector<T> &x1, const std::vector<T> &y1, const std::vector<T> &x2,
                       const std::vector<T> &y2) {
  int n = x1.size();
  std::vector<std::pair<T, int>> events;  // the left side of the rectangle i: 2 i, the right side: 2 i + 1
  std::vector<T> ys;
  for (int i = 0; i < n; i++) {
    events.push_back(std::pair<T, int>(x1[i], 2 * i));
    events.push_back(std::pair<T, int>(x2[i], 2 * i + 1));
    ys.push_back(y1[i]);
    ys.push_back(y2[i]);
  }
  std::sort(events.begin(), events.end());
  std::sort(ys.begin(), ys.end());
  std::vector<T> total = interval_lengths(ys);
  int size = total.size();
  std::vector<int> cnt(size, 0);
  std::vector<T> len(size, T(0));
  T area = 0;
  for (int j = 0; j < 2 * n; j++) {
    T x = events[j].first;
    int e = events[j].second;
    T before = j == 0 ? x : events[j - 1].first;
    area = area + (x - before) * len[1];
    int l = std::lower_bound(ys.begin(), ys.end(), y1[e / 2]) - ys.begin();
    int r = std::lower_bound(ys.begin(), ys.end(), y2[e / 2]) - ys.begin();
    cover_leaves(cnt, total, len, size / 2 + l, size / 2 + 1 + r, 1 - e % 2 * 2);
  }
  return area;
}

}  // namespace cp
