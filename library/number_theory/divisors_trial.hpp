#pragma once
#include <vector>

namespace cp {

// The divisors of n in increasing order by trial division (cp::divisors of factorize.hpp uses Poll's rho). Precondition: 1 <= n < 2^62. Time O(sqrt(n)).
std::vector<long long> divisors_trial(long long n) {
  std::vector<long long> small;
  std::vector<long long> large;
  for (long long d = 1; d * d <= n; d++) {
    if (n % d == 0) {
      small.push_back(d);
      if (d != n / d) {
        large.push_back(n / d);
      }
    }
  }
  for (int i = (int)large.size() - 1; i >= 0; i--) {
    small.push_back(large[i]);
  }
  return small;
}

}  // namespace cp
