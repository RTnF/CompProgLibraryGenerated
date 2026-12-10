#pragma once
#include <algorithm>
#include <vector>

namespace cp {

// The j in lo..hi that minimizes a[k - j] + b[j] (0 <= k - j < a.size()). There must be such a j.
template <class T> int best_column(const std::vector<T> &a, const std::vector<T> &b, int k, int lo, int hi) {
  int n = a.size();
  int l = std::max(lo, k - n + 1);
  int r = std::min(hi, k);
  int best = l;
  for (int j = l + 1; j <= r; j++) {
    if (a[k - j] + b[j] < a[k - best] + b[best]) {
      best = j;
    }
  }
  return best;
}

// Finds the columns arg[k] of the rows k = step - 1, 3 step - 1, 5 step - 1, ... between the ones of k - step and
// k + step.
template <class T>
void fill_rows(const std::vector<T> &a, const std::vector<T> &b, std::vector<int> &arg, int step) {
  int rows = arg.size();
  int k = step - 1;
  while (k < rows) {
    int lo = k - step < 0 ? 0 : arg[k - step];
    int hi = k + step < rows ? arg[k + step] : static_cast<int>(b.size()) - 1;
    arg[k] = best_column(a, b, k, lo, hi);
    k += 2 * step;
  }
}

// The min-plus convolution c[k] = min(a[i] + b[j]) (i + j = k) of a convex a (a[i + 1] - a[i] <= a[i + 2] - a[i + 1])
// and any b, by monotone minima. O((n + m) log(n + m)) time, O(n + m) space for n = a.size() and m = b.size().
// Preconditions: a is convex, n >= 1, m >= 1, n + m <= 2^30, the sums a[i] + b[j] fit in T.
template <class T> std::vector<T> min_plus_convolution(const std::vector<T> &a, const std::vector<T> &b) {
  int n = a.size();
  int m = b.size();
  int rows = n + m - 1;
  std::vector<int> arg(rows, 0);
  int step = 1;
  while (step <= rows) {
    step *= 2;
  }
  while (step > 1) {
    step /= 2;
    fill_rows(a, b, arg, step);
  }
  std::vector<T> c(rows, T(0));
  for (int k = 0; k < rows; k++) {
    c[k] = a[k - arg[k]] + b[arg[k]];
  }
  return c;
}

}  // namespace cp
