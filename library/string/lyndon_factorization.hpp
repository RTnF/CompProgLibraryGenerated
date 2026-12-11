#pragma once
#include <algorithm>
#include <string>
#include <vector>

namespace cp {

// The start positions of the words of the Lyndon factorization s = w_1 w_2 ... w_k: w_1 >= w_2 >= ... >= w_k, and every
// w_i is a Lyndon word (less than all its proper suffixes). Duval's algorithm, O(n). Precondition: n < 2^30.
template <class T>
inline std::vector<int> lyndon_factorization(const std::vector<T> &s) {
  int n = s.size();
  std::vector<int> res;
  int i = 0;
  while (i < n) {
    // s[i, j) is a power of the Lyndon word of the length j - k, and a proper prefix of the word
    int j = i + 1;
    int k = i;
    while (j < n && !(s[j] < s[k])) {
      if (s[k] < s[j]) {
        k = i;
      } else {
        k++;
      }
      j++;
    }
    while (i <= k) {
      res.push_back(i);
      i += j - k;
    }
  }
  return res;
}

inline std::vector<int> lyndon_factorization(const std::string &s) {
  int n = s.size();
  std::vector<int> symbols(n);
  for (int i = 0; i < n; i++) {
    symbols[i] = s[i];
  }
  return lyndon_factorization(symbols);
}

// The start position i of the least rotation s[i, n) + s[0, i) of s, the least i if there are several (0 for an empty s).
// O(n). Precondition: n < 2^30.
template <class T>
inline int minimal_rotation(const std::vector<T> &s) {
  int n = s.size();
  int i = 0;
  int j = 1;
  int k = 0;
  while (i < n && j < n && k < n) {
    // the rotations i and j have the same first k elements; the other starts before max(i, j) are out
    int p = (i + k) % n;
    int q = (j + k) % n;
    if (s[p] < s[q]) {
      j += k + 1;
      k = 0;
    } else if (s[q] < s[p]) {
      i += k + 1;
      k = 0;
    } else {
      k++;
    }
    if (i == j) {
      j++;
    }
  }
  return std::min(i, j);
}

inline int minimal_rotation(const std::string &s) {
  int n = s.size();
  std::vector<int> symbols(n);
  for (int i = 0; i < n; i++) {
    symbols[i] = s[i];
  }
  return minimal_rotation(symbols);
}

} // namespace cp
