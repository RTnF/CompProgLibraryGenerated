#pragma once
#include <string>
#include <vector>

namespace cp {

// Manacher's algorithm. For a sequence s of length n >= 1 returns L of length 2n - 1: L[i] is the length of the longest
// palindrome of s centered at character i / 2 (i even) or between characters i / 2 and i / 2 + 1 (i odd).
// An empty s gives an empty result. T needs ==. Preconditions: n < 2^29. Time O(n).
template <class T>
inline std::vector<int> manacher(const std::vector<T> &s) {
  int n = s.size();
  if (n == 0) {
    return std::vector<int>();
  }
  int m = 2 * n - 1;
  // positions 0 .. m-1 of the sequence with a gap between neighbours: even = s[i / 2], odd = gap
  std::vector<int> rad(m, 0);
  int c = 0, r = 0;  // the palindrome around c reaches r - 1
  for (int i = 0; i < m; i++) {
    int k = i < r ? (rad[2 * c - i] < r - i ? rad[2 * c - i] : r - i) : 1;
    while (i - k >= 0 && i + k < m &&
           ((i - k) % 2 == 1 || s[(i - k) / 2] == s[(i + k) / 2])) {
      k++;
    }
    rad[i] = k;
    if (i + k > r) {
      c = i;
      r = i + k;
    }
  }
  std::vector<int> res(m, 0);
  for (int i = 0; i < m; i++) {
    if (i % 2 == 0) {
      res[i] = (rad[i] - 1) / 2 * 2 + 1;
    } else {
      res[i] = rad[i] / 2 * 2;
    }
  }
  return res;
}

inline std::vector<int> manacher(const std::string &s) {
  int n = s.size();
  std::vector<int> t(n);
  for (int i = 0; i < n; i++) {
    t[i] = s[i];
  }
  return manacher(t);
}

} // namespace cp
