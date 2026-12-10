#pragma once
#include <cassert>
#include <utility>
#include <vector>

namespace cp {

// The assignment problem: a is an n x m matrix of integer costs (n <= m, negative costs allowed). Assigns a different
// column to every row with the least total cost. Returns {cost, to}: the row i is assigned to the column to[i].
// 8 * max|a[i][j]| and n * max|a[i][j]| have to fit in T. O(n^2 m) time, O(n + m) additional space.
template <class T> std::pair<T, std::vector<int>> hungarian(const std::vector<std::vector<T>> &a) {
  int n = a.size();
  int m = n == 0 ? 0 : (int)a[0].size();
  assert(n <= m);
  std::vector<T> u(n), v(m);    // the potentials: u[i] + v[j] <= a[i][j], with equality for the assigned pairs
  std::vector<int> row(m, -1);  // the row assigned to a column (-1: none)
  for (int i = 0; i < n; i++) {
    // The shortest distance d[j] from the row i to the column j (Dijkstra with the reduced costs).
    std::vector<T> d(m);
    for (int j = 0; j < m; j++) {
      d[j] = a[i][j] - v[j];
    }
    std::vector<int> prev(m, -1), used(m, 0);
    int c = -1;
    while (true) {
      c = -1;
      for (int j = 0; j < m; j++) {
        if (used[j] == 0 && (c < 0 || d[j] < d[c])) {
          c = j;
        }
      }
      if (row[c] < 0) {
        break;
      }
      used[c] = 1;
      int k = row[c];
      for (int j = 0; j < m; j++) {
        T x = d[c] + a[k][j] - u[k] - v[j];
        if (used[j] == 0 && x < d[j]) {
          d[j] = x;
          prev[j] = c;
        }
      }
    }
    T e = d[c];
    for (int j = 0; j < m; j++) {
      if (used[j] == 1) {
        u[row[j]] += e - d[j];
        v[j] -= e - d[j];
      }
    }
    u[i] = e;
    // Shifts the rows along the shortest path.
    while (prev[c] >= 0) {
      row[c] = row[prev[c]];
      c = prev[c];
    }
    row[c] = i;
  }
  T cost = T(0);
  std::vector<int> to(n);
  for (int j = 0; j < m; j++) {
    if (row[j] >= 0) {
      to[row[j]] = j;
      cost += a[row[j]][j];
    }
  }
  return {cost, to};
}

}  // namespace cp
