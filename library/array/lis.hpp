#pragma once
#include <vector>

namespace cp {

// Longest strictly increasing subsequence (LIS): for each position j of an LIS, the indices that appear at position j
// of some LIS (`cand` of https://miscalc.hatenablog.com/entry/2024/07/25/212618).
// lis(a).size() is the LIS length L (0 for an empty a), and lis(a)[j] lists in increasing order every index i such
// that some sequence i_0 < i_1 < ... < i_{L-1} with a[i_0] < a[i_1] < ... < a[i_{L-1}] has i_j = i. Along each row the
// values a[i] are non-increasing. So i lies on some LIS iff it occurs in the result.
// Requirements: `<` on T is a strict total order (the proof assumes a linear order). Precondition: a.size() < 2^31.
// Time O(n log L), extra space O(n) (n = a.size()).
template <class T> std::vector<std::vector<int>> lis(const std::vector<T> &a) {
  int n = a.size();
  // tail[k]: the least last value of an increasing subsequence of length k + 1 in the prefix read so far.
  std::vector<T> tail;
  tail.reserve(n);
  // layer[i]: (the longest increasing subsequence ending at i) - 1, then -1 for an index in no LIS.
  std::vector<int> layer(n);
  for (int i = 0; i < n; i++) {
    int len = tail.size();
    if (len == 0 || tail[len - 1] < a[i]) {
      layer[i] = len;
      tail.push_back(a[i]);
    } else {
      // Branchless binary search for the first k with !(tail[k] < a[i]) (tail[len - 1] is such a k): the answer stays in
      // [lo, lo + w).
      int lo = 0;
      int w = len;
      while (w > 1) {
        int h = w / 2;
        lo = tail[lo + h - 1] < a[i] ? lo + h : lo;
        w -= h;
      }
      layer[i] = lo;
      tail[lo] = a[i];
    }
  }
  int len = tail.size();
  // Backward pass. cnt[k]: the number of kept indices of layer k read so far; top[k]: the value of the last of them
  // (the greatest value of the layer among them).
  std::vector<int> cnt(len);
  for (int i = n - 1; i >= 0; i--) {
    int k = layer[i];
    if (k == len - 1 || (cnt[k + 1] > 0 && a[i] < tail[k + 1])) {
      tail[k] = a[i];
      cnt[k]++;
    } else {
      layer[i] = -1;
    }
  }
  std::vector<std::vector<int>> cand(len);
  for (int k = 0; k < len; k++) {
    cand[k].resize(cnt[k]);
  }
  for (int i = n - 1; i >= 0; i--) {
    int k = layer[i];
    if (k >= 0) {
      cnt[k]--;
      cand[k][cnt[k]] = i;
    }
  }
  return cand;
}

} // namespace cp
