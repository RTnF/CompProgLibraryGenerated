#pragma once
#include <vector>
#include "../modint/combination.hpp"

namespace cp {

// lagrange_interpolation(y, x) = f(x) for the unique polynomial f of degree < n with f(i) = y[i] for 0 <= i < n
// (0 when n = 0). mint is a modular integer type with a prime modulus p (cp::ModInt<p>): constructible from int, with
// +, -, * and /. Preconditions: n = |y| < p, n < 2^30. x is any value (also 0 <= x < n).
// f(x) = sum_i y[i] prod_{j != i} (x - j) / (i - j), with the prefix and suffix products of x - j and
// prod_{j != i} (i - j) = (-1)^(n-1-i) i! (n-1-i)!. Time O(n + log p) (one division), extra space O(n).
template <class mint> mint lagrange_interpolation(const std::vector<mint> &y, mint x) {
  int n = y.size();
  std::vector<mint> pre(n + 1);
  std::vector<mint> suf(n + 1);
  pre[0] = mint(1);
  for (int i = 0; i < n; i++) {
    pre[i + 1] = pre[i] * (x - mint(i));
  }
  suf[n] = mint(1);
  for (int i = n; i >= 1; i--) {
    suf[i - 1] = suf[i] * (x - mint(i - 1));
  }
  Combination<mint> c(n);
  mint res = mint(0);
  for (int i = 0; i < n; i++) {
    mint t = y[i] * pre[i] * suf[i + 1] * c.inv_fact(i) * c.inv_fact(n - 1 - i);
    if ((n - 1 - i) % 2 == 1) {
      res = res - t;
    } else {
      res = res + t;
    }
  }
  return res;
}

} // namespace cp
