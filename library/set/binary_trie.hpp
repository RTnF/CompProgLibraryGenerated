#pragma once
#include <vector>

namespace cp {

// Binary trie: a multiset of integers 0 <= x < 2^B (B <= 63) stored as B-bit strings.
// insert(x), erase(x) (precondition: count(x) >= 1), count(x), size(), min_xor(x) = min over elements y of x xor y
// (precondition: size() >= 1), kth(k) = the k-th smallest element, 0-indexed (precondition: 0 <= k < size()).
// Preconditions: 0 <= x < 2^B, size() < 2^31, the number of nodes 1 + B * (number of inserts) < 2^31. Time O(B) per
// operation.
template <int B = 30> class BinaryTrie {
  std::vector<int> c0_, c1_, cnt_;

public:
  BinaryTrie() : c0_(1, -1), c1_(1, -1), cnt_(1, 0) {}

  int size() const { return cnt_[0]; }

  void insert(unsigned long long x) {
    int v = 0;
    cnt_[0] += 1;
    for (int b = B - 1; b >= 0; b--) {
      bool bit = ((x >> b) & 1ULL) != 0;
      int nx = bit ? c1_[v] : c0_[v];
      if (nx < 0) {
        nx = c0_.size();
        c0_.push_back(-1);
        c1_.push_back(-1);
        cnt_.push_back(0);
        if (bit) {
          c1_[v] = nx;
        } else {
          c0_[v] = nx;
        }
      }
      v = nx;
      cnt_[v] += 1;
    }
  }

  void erase(unsigned long long x) {
    int v = 0;
    cnt_[0] -= 1;
    for (int b = B - 1; b >= 0; b--) {
      bool bit = ((x >> b) & 1ULL) != 0;
      v = bit ? c1_[v] : c0_[v];
      cnt_[v] -= 1;
    }
  }

  int count(unsigned long long x) const {
    int v = 0;
    for (int b = B - 1; b >= 0; b--) {
      bool bit = ((x >> b) & 1ULL) != 0;
      v = bit ? c1_[v] : c0_[v];
      if (v < 0) {
        return 0;
      }
    }
    return cnt_[v];
  }

  unsigned long long min_xor(unsigned long long x) const {
    int v = 0;
    unsigned long long res = 0;
    for (int b = B - 1; b >= 0; b--) {
      bool bit = ((x >> b) & 1ULL) != 0;
      int same = bit ? c1_[v] : c0_[v];
      int other = bit ? c0_[v] : c1_[v];
      if (same >= 0 && cnt_[same] > 0) {
        v = same;
      } else {
        v = other;
        res |= 1ULL << b;
      }
    }
    return res;
  }

  unsigned long long kth(int k) const {
    int v = 0;
    unsigned long long res = 0;
    for (int b = B - 1; b >= 0; b--) {
      int z = c0_[v];
      int cz = z >= 0 ? cnt_[z] : 0;
      if (k < cz) {
        v = z;
      } else {
        k -= cz;
        v = c1_[v];
        res |= 1ULL << b;
      }
    }
    return res;
  }
};

}  // namespace cp
