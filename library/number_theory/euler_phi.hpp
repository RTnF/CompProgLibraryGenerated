#pragma once

namespace cp {

// Euler's totient phi(n): the number of 1 <= k <= n coprime to n. Precondition: 1 <= n < 2^62. Time O(sqrt(n)).
long long euler_phi(long long n) {
  long long res = n;
  for (long long p = 2; p * p <= n; p++) {
    if (n % p == 0) {
      res -= res / p;
      while (n % p == 0) {
        n /= p;
      }
    }
  }
  if (n > 1) {
    res -= res / n;
  }
  return res;
}

}  // namespace cp
