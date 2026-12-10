#pragma once
#include <vector>

#include "../modint/modint.hpp"
#include "formal_power_series.hpp"

namespace cp {

// The number of the subsets (of the indices) of w with the sum exactly t, for t = 0, 1, .., s, in mint = ModInt<m>: the
// coefficients of the product of 1 + x^w[i]. O(|w| + s log s).
// Preconditions: w[i] >= 1, s >= 0, m is an odd prime below 2^31, and m - 1 is divisible by 2 * 2^ceil(log2 (s + 1))
// (for m = 998244353: s < 2^22).
template <class mint> std::vector<mint> subset_sum(const std::vector<int> &w, int s) {
  int n = s + 1;
  std::vector<int> cnt(n, 0);
  for (int x : w) {
    if (x < n) {
      cnt[x]++;
    }
  }
  // the derivative of the logarithm of the product: 1 + x^k gives k x^(k-1) - k x^(2k-1) + k x^(3k-1) - ..
  std::vector<mint> c(n);
  for (int k = 1; k < n; k++) {
    if (cnt[k] > 0) {
      mint a = mint(k) * mint(cnt[k]);
      int h = s / k;
      for (int j = 1; j <= h; j++) {
        int y = j * k - 1;
        if (j % 2 == 1) {
          c[y] = c[y] + a;
        } else {
          c[y] = c[y] - a;
        }
      }
    }
  }
  std::vector<mint> iv(n);  // iv[i] = 1 / i, from m = (m / i) i + m % i
  std::vector<mint> f(n);   // the logarithm
  int m = mint::mod();
  for (int i = 1; i < n; i++) {
    if (i == 1) {
      iv[i] = mint(1);
    } else {
      iv[i] = mint() - mint(m / i) * iv[m % i];
    }
    f[i] = c[i - 1] * iv[i];
  }
  return fps_exp(f, n);
}

} // namespace cp
