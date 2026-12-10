#pragma once
#include <algorithm>
#include <vector>

namespace cp {

// A longest common subsequence of a and b (one of them when there are several). O(n m) time and space for n = |a|,
// m = |b|. T needs operator==. Precondition: (n + 1)(m + 1) < 2^31.
template <class T> std::vector<T> lcs(const std::vector<T> &a, const std::vector<T> &b) {
  int n = a.size(), m = b.size();
  int w = m + 1;
  std::vector<int> dp((n + 1) * w);  // dp[i w + j]: the length for a[i..], b[j..]
  for (int i = n - 1; i >= 0; i--) {
    for (int j = m - 1; j >= 0; j--) {
      if (a[i] == b[j]) {
        dp[i * w + j] = dp[(i + 1) * w + j + 1] + 1;
      } else {
        dp[i * w + j] = std::max(dp[(i + 1) * w + j], dp[i * w + j + 1]);
      }
    }
  }
  std::vector<T> res;
  int i = 0, j = 0;
  while (i < n && j < m) {
    if (a[i] == b[j]) {
      res.push_back(a[i]);
      i++;
      j++;
    } else if (dp[(i + 1) * w + j] >= dp[i * w + j + 1]) {
      i++;
    } else {
      j++;
    }
  }
  return res;
}

// The least number of insertions, deletions and replacements of one element that turn a into b. O(n m) time, O(m) space.
// T needs operator==.
template <class T> int edit_distance(const std::vector<T> &a, const std::vector<T> &b) {
  int n = a.size(), m = b.size();
  std::vector<int> dp(m + 1);  // dp[j]: the distance of a[i..] and b[j..]
  for (int j = 0; j <= m; j++) {
    dp[j] = m - j;
  }
  for (int i = n - 1; i >= 0; i--) {
    int diag = dp[m];  // the old dp[j + 1]
    dp[m] = n - i;
    for (int j = m - 1; j >= 0; j--) {
      int old = dp[j];
      if (a[i] == b[j]) {
        dp[j] = diag;
      } else {
        dp[j] = std::min(diag, std::min(old, dp[j + 1])) + 1;
      }
      diag = old;
    }
  }
  return dp[0];
}

} // namespace cp
