#pragma once
#include <algorithm>
#include <utility>
#include <vector>

namespace cp {

// The indices of v in the order of the values.
template <class T> std::vector<int> value_order(const std::vector<T> &v) {
  int n = v.size();
  std::vector<std::pair<T, int>> keys;
  for (int i = 0; i < n; i++) {
    keys.push_back(std::pair<T, int>(v[i], i));
  }
  std::sort(keys.begin(), keys.end());
  std::vector<int> order(n, 0);
  for (int i = 0; i < n; i++) {
    order[i] = keys[i].second;
  }
  return order;
}

// The square of the distance between the points i and j.
template <class T> T squared_distance(const std::vector<T> &x, const std::vector<T> &y, int i, int j) {
  T dx = x[i] - x[j];
  T dy = y[i] - y[j];
  return dx * dx + dy * dy;
}

// Compares the point p with the last 8 points of strip: {a, b} is the closest pair, best is the squared distance.
template <class T>
void compare_last(const std::vector<T> &x, const std::vector<T> &y, const std::vector<int> &strip, int p, T &best,
                  int &a, int &b) {
  int k = strip.size();
  for (int j = std::max(0, k - 8); j < k; j++) {
    T d = squared_distance(x, y, p, strip[j]);
    if (d < best) {
      best = d;
      a = strip[j];
      b = p;
    }
  }
}

// Divides the points into blocks of 2 w consecutive ones in the order by_x (rank is its inverse), and compares the
// points of the two halves of each block, when best is at most the squared distances in the halves. O(n).
template <class T>
void compare_halves(const std::vector<T> &x, const std::vector<T> &y, const std::vector<int> &by_x,
                    const std::vector<int> &rank, const std::vector<int> &by_y, int w, T &best, int &a, int &b) {
  int n = x.size();
  std::vector<std::vector<int>> strips(n / (2 * w) + 1);  // the points near the middle of each block, in the order by_y
  for (int i = 0; i < n; i++) {
    int p = by_y[i];
    int g = rank[p] / (2 * w);
    T dx = x[p] - x[by_x[std::min(g * (2 * w) + w, n - 1)]];
    if (dx * dx < best) {
      compare_last(x, y, strips[g], p, best, a, b);
      strips[g].push_back(p);
    }
  }
}

// The closest pair of the points (x[i], y[i]): {the squared distance, {i, j}} (i < j). O(n log n) time, O(n) space.
// Preconditions: y.size() = x.size() = n >= 2, the squared distances between the points fit in T (signed integers).
template <class T> std::pair<T, std::pair<int, int>> closest_pair(const std::vector<T> &x, const std::vector<T> &y) {
  int n = x.size();
  std::vector<int> by_x = value_order(x);
  std::vector<int> by_y = value_order(y);
  std::vector<int> rank(n, 0);
  for (int i = 0; i < n; i++) {
    rank[by_x[i]] = i;
  }
  int a = 0;
  int b = 1;
  T best = squared_distance(x, y, a, b);
  int w = 1;
  while (w < n) {
    compare_halves(x, y, by_x, rank, by_y, w, best, a, b);
    w *= 2;
  }
  std::pair<int, int> points(std::min(a, b), std::max(a, b));
  return std::pair<T, std::pair<int, int>>(best, points);
}

}  // namespace cp
