#pragma once
#include <vector>  // the common nested generator audits the standard vector declarations of every source

namespace cp {

// floor(sqrt(n)) for 0 <= n < 2^64, by binary search on [0, 2^32) with integer arithmetic only.
// Time O(log n) (32 iterations), extra space O(1).
inline unsigned long long isqrt(unsigned long long n) {
  unsigned long long lo = 0;
  unsigned long long hi = 1ULL << 32;
  while (hi - lo > 1) {
    unsigned long long mid = lo + (hi - lo) / 2;
    if (mid * mid <= n) {
      lo = mid;
    } else {
      hi = mid;
    }
  }
  return lo;
}

// Whether r^k <= n, without overflow (stops as soon as the power would exceed n). Time O(k).
inline bool iroot_le(unsigned long long r, int k, unsigned long long n) {
  unsigned long long p = 1;
  int i = 0;
  bool ok = true;
  while (ok && i < k) {
    if (r != 0 && p > n / r) {
      ok = false;
    } else {
      p *= r;
      i += 1;
    }
  }
  return ok;
}

// floor(n^(1/k)): the largest r with r^k <= n, for 0 <= n < 2^64 and k >= 1, with integer arithmetic only.
// Time O(k log n) for k < 64 (32 steps of iroot_le), O(1) for k = 1 or k >= 64; extra space O(1).
inline unsigned long long iroot(unsigned long long n, int k) {
  if (k == 1) {
    return n;
  }
  if (k >= 64) {
    return n == 0 ? 0 : 1;
  }
  unsigned long long lo = 0;
  unsigned long long hi = 1ULL << 32;
  while (hi - lo > 1) {
    unsigned long long mid = lo + (hi - lo) / 2;
    if (iroot_le(mid, k, n)) {
      lo = mid;
    } else {
      hi = mid;
    }
  }
  return lo;
}

} // namespace cp
