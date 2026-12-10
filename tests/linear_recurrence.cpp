#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/fps/linear_recurrence.hpp"
#include <cassert>
#include <random>
#include <vector>

// Oracle: the first n coefficients of p / q by long division.
template <class M> std::vector<M> naive(const std::vector<M> &p, const std::vector<M> &q, int n) {
  std::vector<M> s(n);
  M c = q[0].inv();
  for (int i = 0; i < n; i++) {
    M x = (i < (int)p.size() ? p[i] : M(0));
    for (int j = 1; j <= i && j < (int)q.size(); j++) x = x - q[j] * s[i - j];
    s[i] = x * c;
  }
  return s;
}
template <class M> void check(std::mt19937_64 &rng, int np, int nq, int n) {
  std::vector<M> p(np), q(nq);
  for (auto &x : p) x = M((long long)(rng() >> 2));
  for (auto &x : q) x = M((long long)(rng() >> 2));
  while (q[0].get() == 0) q[0] = M((long long)(rng() >> 2));
  auto s = naive(p, q, n);
  for (int k = 0; k < n; k++) assert(cp::bostan_mori(p, q, k) == s[k]);
}
template <class M> void check_rec(std::mt19937_64 &rng, int d, int n) {
  std::vector<M> a(d + rng() % 3), c(d), s(n);
  for (auto &x : a) x = M((long long)(rng() >> 2));
  for (auto &x : c) x = M((long long)(rng() >> 2));
  for (int i = 0; i < n; i++) {
    if (i < d) s[i] = a[i];
    else
      for (int j = 0; j < d; j++) s[i] = s[i] + c[j] * s[i - 1 - j];
    assert(cp::linear_recurrence(a, c, i) == s[i]);
  }
}
int main() {
  std::mt19937_64 rng(20261210);
  using A = cp::ModInt<998244353u>;
  using B = cp::ModInt<469762049u>;
  using S = cp::ModInt<17u>;  // 16 = 2 * 2^3: lengths <= 8
  for (int it = 0; it < 60; it++) {
    check<A>(rng, 1 + rng() % 9, 1 + rng() % 9, 40);
    check<B>(rng, 1 + rng() % 9, 1 + rng() % 9, 40);
    check<S>(rng, 1 + rng() % 8, 1 + rng() % 8, 40);
    check_rec<A>(rng, rng() % 8, 40);
    check_rec<S>(rng, rng() % 8, 40);
  }
  {
    // Fibonacci numbers at a large k: F(m) = F(k) F(m - k + 1) + F(k - 1) F(m - k)
    std::vector<A> a = {A(0), A(1)}, c = {A(1), A(1)};
    auto f = [&](long long k) { return cp::linear_recurrence(a, c, k); };
    assert(f(10) == A(55) && f(90) == A(2880067194370816120LL));
    long long m = 4000000000000000001LL, k = 1234567890123456789LL;
    assert(f(m) == f(k) * f(m - k + 1) + f(k - 1) * f(m - k));
    assert(f(9223372036854775807LL) == f(9223372036854775806LL) + f(9223372036854775805LL));
  }
  {
    // c[0] = 1, the others 0: constant from a[d - 1]
    int d = 20000;
    std::vector<A> a(d), c(d);
    for (int i = 0; i < d; i++) a[i] = A(i);
    c[0] = A(1);
    assert(cp::linear_recurrence(a, c, 1000000000LL) == A(d - 1));
    c[0] = A(0);
    c[d - 1] = A(1);  // period d
    assert(cp::linear_recurrence(a, c, 123456789LL) == A(123456789 % d));
  }
  return 0;
}
