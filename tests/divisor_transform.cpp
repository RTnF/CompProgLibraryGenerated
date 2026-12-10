#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/modint/modint.hpp"
#include "../library/number_theory/divisor_transform.hpp"
#include <cassert>
#include <numeric>
#include <random>

using mint = cp::ModInt<998244353u>;

template <class T> void check(int n, std::mt19937 &rng) {
  std::vector<T> a(n + 1), b(n + 1);
  for (int i = 0; i <= n; i++) {
    a[i] = T(int(rng() % 2001) - 1000);
    b[i] = T(int(rng() % 2001) - 1000);
  }
  auto dz = cp::divisor_zeta(a), mz = cp::multiple_zeta(a);
  auto g = cp::gcd_convolution(a, b), l = cp::lcm_convolution(a, b);
  std::vector<T> dz2(n + 1), mz2(n + 1), g2(n + 1), l2(n + 1);
  for (int i = 1; i <= n; i++)
    for (int j = 1; j <= n; j++) {
      if (j % i == 0) dz2[j] = dz2[j] + a[i], mz2[i] = mz2[i] + a[j];
      int x = std::gcd(i, j);
      g2[x] = g2[x] + a[i] * b[j];
      if (i / x * j <= n) l2[i / x * j] = l2[i / x * j] + a[i] * b[j];
    }
  for (int i = 1; i <= n; i++) assert(dz[i] == dz2[i] && mz[i] == mz2[i] && g[i] == g2[i] && l[i] == l2[i]);
  assert(dz[0] == a[0] && mz[0] == a[0] && g[0] == a[0] * b[0] && l[0] == a[0] * b[0]);
  assert(cp::divisor_mobius(dz) == a && cp::multiple_mobius(mz) == a);
  assert(cp::divisor_zeta(cp::divisor_mobius(a)) == a && cp::multiple_zeta(cp::multiple_mobius(a)) == a);
}

int main() {
  std::mt19937 rng(20261210);
  for (int n = 0; n <= 64; n++) {
    check<long long>(n, rng);
    check<mint>(n, rng);
  }
  {
    // the number of divisors, and the Moebius function
    int n = 1000000;
    std::vector<long long> one(n + 1, 1), e(n + 1);
    e[1] = 1;
    auto d = cp::divisor_zeta(one), mu = cp::divisor_mobius(e);
    assert(d[720720] == 240 && d[999983] == 2);
    assert(mu[1] == 1 && mu[30] == -1 && mu[12] == 0 && mu[999983] == -1);
  }
}
