#pragma once
#include <utility>
#include <vector>

namespace cp {

// Smallest-prime-factor table up to N by the linear sieve.
// Sieve(N): builds the table for 0..N. spf(x) for 2 <= x <= N is the least prime factor of x.
// is_prime(x) for 0 <= x <= N, primes() lists the primes <= N in increasing order, factorize(x) for 1 <= x <= N
// returns the prime factorization of x as (prime, exponent) pairs in increasing order of the prime (empty for 1).
// Preconditions: 0 <= N < 2^31 - 1 (for N up to about 10^7 the table takes 4 (N + 1) bytes).
// Time: construction O(N), is_prime O(1), factorize O(log x). Extra space O(N).
class Sieve {
  int n_;
  std::vector<int> spf_;
  std::vector<int> primes_;

public:
  explicit Sieve(int n) : n_(n), spf_(n + 1, 0), primes_() {
    for (int i = 2; i <= n; i++) {
      if (spf_[i] == 0) {
        spf_[i] = i;
        primes_.push_back(i);
      }
      int s = spf_[i];
      int k = primes_.size();
      for (int t = 0; t < k; t++) {
        int p = primes_[t];
        if (p > s || (long long)p * i > n) {
          break;
        }
        spf_[p * i] = p;
      }
    }
  }
  int size() const { return n_; }
  int spf(int x) const { return spf_[x]; }
  bool is_prime(int x) const { return x >= 2 && spf_[x] == x; }
  std::vector<int> primes() const { return primes_; }
  std::vector<std::pair<int, int>> factorize(int x) const {
    std::vector<std::pair<int, int>> ret;
    while (x > 1) {
      int p = spf_[x];
      int e = 0;
      while (x % p == 0) {
        x /= p;
        e++;
      }
      ret.emplace_back(p, e);
    }
    return ret;
  }
};

} // namespace cp
