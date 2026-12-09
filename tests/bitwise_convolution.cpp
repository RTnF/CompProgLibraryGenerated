#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/modint/modint.hpp"
#include "../library/fps/bitwise_convolution.hpp"
#include <cassert>
#include <random>
#include <vector>

// Oracles: the definitional O(4^k) sums.
template <class T> void check(std::mt19937_64 &rng, int k, long long lo, long long hi) {
  int n = 1 << k;
  auto rnd = [&]() { return T(lo + (long long)(rng() % (unsigned long long)(hi - lo + 1))); };
  std::vector<T> a(n), b(n);
  for (auto &x : a) x = rnd();
  for (auto &x : b) x = rnd();
  auto sz = cp::subset_zeta(a), sm = cp::subset_mobius(a), pz = cp::superset_zeta(a), pm = cp::superset_mobius(a);
  auto wh = cp::walsh_hadamard(a);
  for (int s = 0; s < n; s++) {
    T e1(0), e2(0), e3(0), e4(0), e5(0);
    for (int t = 0; t < n; t++) {
      int ds = __builtin_popcount(s ^ t);
      if ((t & s) == t) { e1 = e1 + a[t]; e2 = (ds % 2 ? e2 - a[t] : e2 + a[t]); }
      if ((s & t) == s) { e3 = e3 + a[t]; e4 = (ds % 2 ? e4 - a[t] : e4 + a[t]); }
      e5 = (__builtin_popcount(s & t) % 2 ? e5 - a[t] : e5 + a[t]);
    }
    assert(sz[s] == e1 && sm[s] == e2 && pz[s] == e3 && pm[s] == e4 && wh[s] == e5);
  }
  assert(cp::subset_mobius(sz) == a && cp::superset_mobius(pz) == a && cp::subset_zeta(sm) == a);
  auto co = cp::or_convolution(a, b), ca = cp::and_convolution(a, b);
  for (int s = 0; s < n; s++) {
    T eo(0), ea(0);
    for (int u = 0; u < n; u++)
      for (int v = 0; v < n; v++) {
        if ((u | v) == s) eo = eo + a[u] * b[v];
        if ((u & v) == s) ea = ea + a[u] * b[v];
      }
    assert(co[s] == eo && ca[s] == ea);
  }
}
template <class M> void check_xor(std::mt19937_64 &rng, int k) {
  int n = 1 << k;
  std::vector<M> a(n), b(n);
  for (auto &x : a) x = M((long long)(rng() % 1000000007ULL));
  for (auto &x : b) x = M((long long)(rng() % 1000000007ULL));
  auto c = cp::xor_convolution(a, b);
  for (int s = 0; s < n; s++) {
    M e(0);
    for (int u = 0; u < n; u++) e = e + a[u] * b[u ^ s];
    assert(c[s] == e);
  }
}
int main() {
  std::mt19937_64 rng(20261209);
  for (int k = 0; k <= 6; k++)
    for (int it = 0; it < 20; it++) {
      check<long long>(rng, k, -1000, 1000);
      check<cp::ModInt<998244353u>>(rng, k, 0, 998244352);
      check<cp::ModInt<7u>>(rng, k, 0, 6);
      check_xor<cp::ModInt<998244353u>>(rng, k);
      check_xor<cp::ModInt<3u>>(rng, k);
    }
  {
    int k = 18, n = 1 << k;
    using M = cp::ModInt<998244353u>;
    std::vector<M> a(n, M(1)), b(n, M(1));
    auto c = cp::or_convolution(a, b);
    // #{(u, v) : u | v = s} = 3^popcount(s)
    for (int s = 0; s < n; s += 997) {
      M e(1);
      for (int j = 0; j < __builtin_popcount(s); j++) e = e * M(3);
      assert(c[s] == e);
    }
    auto x = cp::xor_convolution(a, b);
    assert(x[0] == M(n) && x[n - 1] == M(n));
  }
  return 0;
}
