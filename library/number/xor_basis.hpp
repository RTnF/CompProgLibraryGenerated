#pragma once
#include <vector>

namespace cp {

// Linear basis over GF(2) of B-bit integers (B <= 64): the xor-span of the inserted values.
// insert(x): add x; returns true iff x was not in the span (the rank grows). contains(x): x is in the span.
// max_xor(x): the maximum of x xor v over the span (v = 0 allowed). rank(): the dimension of the span.
// Preconditions: 0 <= x < 2^B. Time O(B) per operation.
template <int B = 64> class XorBasis {
  std::vector<unsigned long long> b_;  // b_[i]: a span element with highest bit i, or 0
  int rank_;

public:
  XorBasis() : b_(B, 0), rank_(0) {}

  int rank() const { return rank_; }

  bool insert(unsigned long long x) {
    for (int i = B - 1; i >= 0; i--) {
      if (((x >> i) & 1ULL) != 0) {
        if (b_[i] == 0) {
          b_[i] = x;
          rank_ += 1;
          return true;
        }
        x ^= b_[i];
      }
    }
    return false;
  }

  bool contains(unsigned long long x) const {
    for (int i = B - 1; i >= 0; i--) {
      if (((x >> i) & 1ULL) != 0) {
        x ^= b_[i];
      }
    }
    return x == 0;
  }

  unsigned long long max_xor(unsigned long long x) const {
    for (int i = B - 1; i >= 0; i--) {
      if (((x >> i) & 1ULL) == 0) {
        x ^= b_[i];
      }
    }
    return x;
  }
};

}  // namespace cp
