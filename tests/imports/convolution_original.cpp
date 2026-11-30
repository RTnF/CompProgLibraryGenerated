// The original convolution (experiments/library/cpp/fps/convolution.hpp, compiled with -I experiments/library/cpp)
// and the public functions give the same results (tests/test_convolution_original.py).
#include "template/small_template.hpp"
#include "library/fps/convolution.hpp"
#include <cassert>
#include <random>
namespace orig {
#include "modint/modint.hpp"
#include "fps/convolution.hpp"
} // namespace orig

int main() {
  std::mt19937_64 rng(1130);
  for (long long m : {1LL, 2LL, 7LL, 998244353LL, 1000000007LL})
    for (long long x : {-123456789LL, -1LL, 0LL, 3LL, 1LL << 40})
      for (long long n : {0LL, 1LL, 5LL, 1000000000000LL})
        assert(orig::pow_mod_constexpr(x, n, (int)m) == cp::pow_mod_constexpr(x, n, (int)m));
  for (int p : {2, 3, 5, 7, 13, 65537, 167772161, 469762049, 754974721, 998244353, 1000000007})
    assert(orig::primitive_root_constexpr(p) == cp::primitive_root_constexpr(p));
  // the original shifts `1 << x` up to x = 30 without overflow: compare below 2^31
  for (unsigned n = 1; n < 100000; n++) assert(orig::countr_zero_constexpr(n) == cp::countr_zero_constexpr(n));
  for (int h = 0; h <= 10; h++) {
    std::vector<orig::ModInt<998244353>> a(1 << h);
    std::vector<cp::ModInt<998244353>> b(1 << h);
    for (int i = 0; i < (1 << h); i++) {
      unsigned long long v = rng();
      a[i] = orig::ModInt<998244353>(v);
      b[i] = cp::ModInt<998244353>(v);
    }
    orig::butterfly(a);
    cp::butterfly(b);
    for (int i = 0; i < (1 << h); i++) assert(a[i].get() == b[i].get());
    orig::butterfly_inv(a);
    cp::butterfly_inv(b);
    for (int i = 0; i < (1 << h); i++) assert(a[i].get() == b[i].get());
  }
  for (int it = 0; it < 300; it++) {
    int n = (int)(rng() % 150), m = (int)(rng() % 150);
    std::vector<std::int64_t> a(n), b(m);
    for (auto &x : a) x = (long long)(rng() % 2000001) - 1000000;
    for (auto &x : b) x = (long long)(rng() % 2000001) - 1000000;
    assert(orig::convolution(a, b) == cp::convolution(a, b));
    assert((orig::convolution<167772161u>(a, b) == cp::convolution<167772161u>(a, b)));
    assert(orig::convolution_ll(a, b) == cp::convolution_ll(a, b));
  }
  return 0;
}
