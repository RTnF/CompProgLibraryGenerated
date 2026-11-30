#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/fps/convolution.hpp"
#include <cassert>
#include <random>
#include <vector>

namespace {

using u64 = unsigned long long;

template <class T> std::vector<T> brute_mod(const std::vector<T> &a, const std::vector<T> &b, long long mod) {
  if (a.empty() || b.empty()) return {};
  std::vector<T> c(a.size() + b.size() - 1);
  for (std::size_t i = 0; i < a.size(); i++)
    for (std::size_t j = 0; j < b.size(); j++) {
      long long x = ((long long)(a[i] % mod) + mod) % mod, y = ((long long)(b[j] % mod) + mod) % mod;
      c[i + j] = (T)(((long long)c[i + j] + (__int128)x * y % mod) % mod);
    }
  return c;
}

std::vector<std::int64_t> brute_ll(const std::vector<std::int64_t> &a, const std::vector<std::int64_t> &b) {
  if (a.empty() || b.empty()) return {};
  std::vector<std::int64_t> c(a.size() + b.size() - 1);
  for (std::size_t i = 0; i < a.size(); i++)
    for (std::size_t j = 0; j < b.size(); j++) c[i + j] += a[i] * b[j];
  return c;
}

long long naive_pow(long long x, long long n, long long m) {
  long long r = 1 % m, y = ((x % m) + m) % m;
  for (long long i = 0; i < n; i++) r = (__int128)r * y % m;
  return r;
}

bool is_primitive(long long g, long long p) {
  long long x = 1;
  for (long long k = 1; k < p - 1; k++) {
    x = x * g % p;
    if (x == 1) return false;
  }
  return true;
}

// the inverse transform undoes the transform up to the factor n; the transform is a DFT in bit-reversed order
template <unsigned mod> void check_butterfly(std::mt19937_64 &rng) {
  using mint = cp::ModInt<mod>;
  for (int h = 0; h <= 9; h++) {
    int n = 1 << h;
    std::vector<mint> a(n);
    for (auto &x : a) x = mint((unsigned long long)rng());
    auto b = a;
    cp::butterfly(b);
    // b[j] = sum_i a[i] w^(i * rev(j)) for a primitive n-th root w of unity
    mint w = mint(cp::primitive_root<mod>).pow((mod - 1) / n);
    for (int j = 0; j < n; j++) {
      int rj = 0;
      for (int k = 0; k < h; k++)
        if (j >> k & 1) rj |= 1 << (h - 1 - k);
      mint s = 0, wj = w.pow(rj), p = 1;
      for (int i = 0; i < n; i++) {
        s += a[i] * p;
        p *= wj;
      }
      assert(s == b[j]);
    }
    cp::butterfly_inv(b);
    for (int i = 0; i < n; i++) assert(b[i] == a[i] * mint(n));
  }
}

void test_helpers() {
  for (long long m : {1LL, 2LL, 3LL, 7LL, 1000000007LL, 998244353LL})
    for (long long x : {-1000000LL, -1LL, 0LL, 1LL, 5LL, 123456789LL})
      for (long long n : {0LL, 1LL, 2LL, 10LL, 37LL}) assert(cp::pow_mod_constexpr(x, n, (int)m) == naive_pow(x, n, m));
  for (int p : {2, 3, 5, 7, 11, 13, 97, 65537, 167772161, 469762049, 754974721, 998244353}) {
    int g = cp::primitive_root_constexpr(p);
    if (p < 100000) assert(is_primitive(g, p));
  }
  static_assert(cp::primitive_root<998244353> == 3);
  static_assert(cp::primitive_root<7> == 3);
  for (unsigned n = 1; n < 5000; n++) assert(cp::countr_zero_constexpr(n) == std::countr_zero(n));
  assert(cp::countr_zero_constexpr(1u << 31) == 31);
  cp::fft_info<cp::ModInt<998244353>> info;
  static_assert(cp::fft_info<cp::ModInt<998244353>>::rank2 == 23);
  for (int i = 0; i <= 23; i++) {
    assert(info.root[i] * info.iroot[i] == 1);
    assert(info.root[i].pow(1LL << i) == 1);
    if (i > 0) assert(info.root[i].pow(1LL << (i - 1)) != 1);
  }
}

void test_convolution() {
  std::mt19937_64 rng(20261130);
  check_butterfly<998244353>(rng);
  check_butterfly<167772161>(rng);
  check_butterfly<469762049>(rng);
  check_butterfly<754974721>(rng);
  for (int it = 0; it < 400; it++) {
    int n = (int)(rng() % 140), m = (int)(rng() % 140);
    if (it % 7 == 0) n = 0;
    std::vector<std::int64_t> a(n), b(m);
    for (auto &x : a) x = (long long)(rng() >> 1) * (rng() % 2 ? 1 : -1);
    for (auto &x : b) x = (long long)(rng() >> 1) * (rng() % 2 ? 1 : -1);
    assert(cp::convolution(a, b) == brute_mod(a, b, 998244353));
    std::vector<int> ai(a.begin(), a.end()), bi(b.begin(), b.end());
    assert(cp::convolution<754974721u>(ai, bi) == brute_mod(ai, bi, 754974721));
    for (auto &x : a) x %= 1000000;
    for (auto &x : b) x %= 1000000;
    assert(cp::convolution_ll(a, b) == brute_ll(a, b));
    using mint = cp::ModInt<998244353>;
    std::vector<mint> am(a.begin(), a.end()), bm(b.begin(), b.end());
    auto cm = cp::convolution(std::vector<mint>(am), std::vector<mint>(bm));
    auto cb = brute_mod(a, b, 998244353);
    assert(cm.size() == cb.size());
    for (std::size_t i = 0; i < cm.size(); i++) assert(cm[i].get() == (unsigned)cb[i]);
    if (!a.empty() && !b.empty()) {
      auto cn = cp::convolution_naive(am, bm), cf = cp::convolution_fft(am, bm);
      for (std::size_t i = 0; i < cm.size(); i++) assert(cn[i] == cm[i] && cf[i] == cm[i]);
    }
  }
  // extreme signed values whose products fit
  std::vector<std::int64_t> a{3037000499LL, -3037000499LL}, b{3037000499LL};
  assert(cp::convolution_ll(a, b) == brute_ll(a, b));
  std::vector<std::int64_t> big(1 << 12, 1);
  auto c = cp::convolution_ll(big, big);
  for (int i = 0; i < (1 << 13) - 1; i++) assert(c[i] == std::min(i + 1, (1 << 13) - 1 - i));
}

} // namespace

int main() {
  test_helpers();
  test_convolution();
  return 0;
}
