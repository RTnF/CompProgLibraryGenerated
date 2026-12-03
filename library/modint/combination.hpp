#pragma once
#include <vector>

namespace cp {

// Binomial coefficients modulo a prime. Combination<mint>(N) precomputes n! and 1/n! for 0 <= n <= N; mint is a
// modular integer type with a prime modulus p > N (cp::ModInt<p>): constructible from int, with * and /.
// C(n, k) = n! / (k! (n - k)!), P(n, k) = n! / (n - k)!, H(n, k) = C(n + k - 1, k) (multisets of size k from n kinds),
// each 0 when out of range (k < 0, k > n or n < 0; for H: n + k - 1 > N is a precondition violation).
// fact(n), inv_fact(n) for 0 <= n <= N. Preconditions: 0 <= N < p, N < 2^31 - 1; arguments of C and P at most N.
// Time: construction O(N + log p), each query O(1).
template <class mint> class Combination {
  int n_;
  std::vector<mint> fact_;
  std::vector<mint> inv_;

public:
  explicit Combination(int n) : n_(n), fact_(n + 1), inv_(n + 1) {
    fact_[0] = mint(1);
    for (int i = 1; i <= n; i++) {
      fact_[i] = fact_[i - 1] * mint(i);
    }
    inv_[n] = mint(1) / fact_[n];
    for (int i = n; i >= 1; i--) {
      inv_[i - 1] = inv_[i] * mint(i);
    }
  }
  mint fact(int n) const { return fact_[n]; }
  mint inv_fact(int n) const { return inv_[n]; }
  mint C(int n, int k) const {
    if (n < 0 || k < 0 || k > n) {
      return mint(0);
    }
    return fact_[n] * inv_[k] * inv_[n - k];
  }
  mint P(int n, int k) const {
    if (n < 0 || k < 0 || k > n) {
      return mint(0);
    }
    return fact_[n] * inv_[n - k];
  }
  mint H(int n, int k) const {
    if (n == 0 && k == 0) {
      return mint(1);
    }
    int a = n + k - 1;
    if (a < 0 || k < 0 || k > a) {
      return mint(0);
    }
    return fact_[a] * inv_[k] * inv_[a - k];
  }
};

} // namespace cp
