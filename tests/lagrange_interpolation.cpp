#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/modint/modint.hpp"
#include "../library/fps/lagrange_interpolation.hpp"
#include <cassert>
#include <random>
#include <vector>

// Oracle: a random polynomial f of degree < n; y[i] = f(i) and the result must be f(x).
template <class M> M eval(const std::vector<M> &f, M x) {
  M r(0);
  for (int i = (int)f.size() - 1; i >= 0; --i) r = r * x + f[i];
  return r;
}
template <unsigned P> void run(std::mt19937_64 &rng, int maxn, int iters) {
  using M = cp::ModInt<P>;
  for (int it = 0; it < iters; ++it) {
    int n = rng() % (maxn + 1);
    std::vector<M> f(n);
    for (auto &c : f) c = M((long long)(rng() % P));
    std::vector<M> y(n);
    for (int i = 0; i < n; ++i) y[i] = eval(f, M(i));
    for (int k = 0; k < 5; ++k) {
      M x = (k < 2 && n > 0) ? M((int)(rng() % n)) : M((long long)(rng() % P));
      assert(cp::lagrange_interpolation(y, x) == eval(f, x));
    }
  }
}
int main() {
  std::mt19937_64 rng(20261209);
  run<998244353u>(rng, 40, 3000);
  run<7u>(rng, 6, 3000);
  run<2u>(rng, 1, 100);
  run<1000000007u>(rng, 20, 1000);
  {
    using M = cp::ModInt<998244353u>;
    assert(cp::lagrange_interpolation(std::vector<M>{}, M(5)) == M(0));
    // sum_{i=1}^{x} i^2 from its first values
    std::vector<M> y = {M(0), M(1), M(5), M(14)};
    assert(cp::lagrange_interpolation(y, M(100)) == M(338350));
    int n = 200000;
    std::vector<M> z(n);
    for (int i = 0; i < n; ++i) z[i] = M(i) * M(i) * M(i);
    assert(cp::lagrange_interpolation(z, M(1000000)) == M(1000000) * M(1000000) * M(1000000));
  }
  return 0;
}
