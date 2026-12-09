#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/array/wavelet_matrix.hpp"
#include <algorithm>
#include <cassert>
#include <random>
template <int B> void check(std::mt19937_64 &rng, int n, long long vmax) {
  std::vector<long long> a(n);
  for (auto &v : a) v = (long long)(rng() % (unsigned long long)vmax);
  cp::WaveletMatrix<B> w(a);
  for (int q = 0; q < 300; q++) {
    int l = rng() % (n + 1), r = rng() % (n + 1);
    if (l > r) std::swap(l, r);
    long long x;
    switch (rng() % 4) {
      case 0: x = (long long)(rng() % (unsigned long long)vmax); break;
      case 1: x = n ? a[rng() % n] : 0; break;
      case 2: x = -(long long)(rng() % 5); break;
      default: x = (1LL << B) - 2 + (long long)(rng() % 4); break;
    }
    int cl = 0, ce = 0;
    for (int i = l; i < r; i++) { cl += a[i] < x; ce += a[i] == x; }
    assert(w.count_less(l, r, x) == cl);
    assert(w.count(l, r, x) == ce);
    if (l < r) {
      std::vector<long long> s(a.begin() + l, a.begin() + r);
      std::sort(s.begin(), s.end());
      int k = rng() % (r - l);
      assert(w.kth_smallest(l, r, k) == s[k]);
    }
  }
}
int main() {
  std::mt19937_64 rng(7);
  for (int t = 0; t < 200; t++) {
    int n = rng() % 60;
    check<3>(rng, n, 8);
    check<30>(rng, n, 1 + rng() % 20);
    check<30>(rng, n, 1LL << 30);
    check<62>(rng, n, 1LL << 62);
    check<1>(rng, n, 2);
  }
  { // large
    int n = 200000; std::vector<long long> a(n);
    for (auto &v : a) v = rng() % (1LL << 30);
    cp::WaveletMatrix<30> w(a);
    std::vector<long long> s = a; std::sort(s.begin(), s.end());
    assert(w.kth_smallest(0, n, n / 2) == s[n / 2]);
    assert(w.count_less(0, n, s[n / 2]) <= n / 2);
  }
  { std::vector<long long> a; cp::WaveletMatrix<30> w(a); assert(w.count_less(0, 0, 5) == 0 && w.count(0, 0, 0) == 0); }
  puts("ok");
}
