#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/fps/formal_power_series.hpp"
#include <cassert>
#include <random>
#include <vector>

// Oracles: the O(n^2) recurrences.
template <class M> std::vector<M> naive_inv(const std::vector<M> &f, int n) {
  std::vector<M> g(n);
  M c = f[0].inv();
  for (int i = 0; i < n; i++) {
    M s(i == 0 ? 1 : 0);
    for (int j = 1; j <= i && j < (int)f.size(); j++) s = s - f[j] * g[i - j];
    g[i] = s * c;
  }
  return g;
}
// g' = f' g
template <class M> std::vector<M> naive_exp(const std::vector<M> &f, int n) {
  std::vector<M> g(n);
  g[0] = M(1);
  for (int i = 1; i < n; i++) {
    M s(0);
    for (int j = 1; j <= i && j < (int)f.size(); j++) s = s + f[j] * M(j) * g[i - j];
    g[i] = s * M(i).inv();
  }
  return g;
}
// f' = l' f
template <class M> std::vector<M> naive_log(const std::vector<M> &f, int n) {
  std::vector<M> l(n);
  for (int i = 1; i < n; i++) {
    M s = (i < (int)f.size() ? f[i] * M(i) : M(0));
    for (int j = 1; j < i; j++)
      if (i - j < (int)f.size()) s = s - l[j] * M(j) * f[i - j];
    l[i] = s * M(i).inv();
  }
  return l;
}

template <class M> void check(std::mt19937_64 &rng, int size, int n) {
  std::vector<M> f(size);
  for (auto &x : f) x = M((long long)(rng() >> 2));
  while (f[0].get() == 0) f[0] = M((long long)(rng() >> 2));
  const auto f0 = f;
  assert(cp::fps_inv(f, n) == naive_inv(f, n));
  assert(f == f0);
  f[0] = M(1);
  assert(cp::fps_log(f, n) == naive_log(f, n));
  f[0] = M(0);
  auto g = cp::fps_exp(f, n);
  assert(g == naive_exp(f, n));
  auto l = cp::fps_log(g, n);
  for (int i = 0; i < n; i++) assert(l[i] == (i < size ? f[i] : M(0)));
}

int main() {
  std::mt19937_64 rng(20261210);
  using A = cp::ModInt<998244353u>;
  using B = cp::ModInt<469762049u>;
  using S = cp::ModInt<17u>;  // 16 = 2 * 2^3: n <= 8
  for (int n = 1; n <= 70; n++)
    for (int size : {1, 2, n, n + 1, 2 * n + 3}) {
      check<A>(rng, size, n);
      check<B>(rng, size, n);
      if (n <= 8) check<S>(rng, size, n);
    }
  for (int n : {127, 128, 129, 1000}) check<A>(rng, n, n);
  {
    const int n = 1 << 17;
    std::vector<A> e(n);
    e[1] = A(1);
    auto g = cp::fps_exp(e, n);  // e^x: i! g[i] = 1
    A fact(1);
    for (int i = 0; i < n; i++) {
      if (i > 0) fact = fact * A(i);
      assert(g[i] * fact == A(1));
    }
    auto l = cp::fps_log(g, n);
    for (int i = 0; i < n; i++) assert(l[i] == e[i]);
    std::vector<A> one = {A(1), A(0) - A(1)};
    auto iv = cp::fps_inv(one, n);  // 1 / (1 - x)
    for (int i = 0; i < n; i++) assert(iv[i] == A(1));
  }
  return 0;
}
