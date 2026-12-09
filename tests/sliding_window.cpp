#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/array/sliding_window.hpp"
#include <cassert>
#include <random>
// A strict weak order that is not total: pairs compared by the first component only.
struct P {
  int key, tag;
  bool operator<(const P &o) const { return key < o.key; }
};
template <class T> void check(const std::vector<T> &a, int k) {
  int n = a.size();
  auto mn = cp::slide_min(a, k), mx = cp::slide_max(a, k);
  assert((int)mn.size() == n - k + 1 && (int)mx.size() == n - k + 1);
  for (int i = 0; i + k <= n; i++) {
    bool inmn = false, inmx = false;
    for (int j = i; j < i + k; j++) {
      assert(!(a[j] < mn[i]));
      assert(!(mx[i] < a[j]));
      if constexpr (std::is_same_v<T, P>) {
        inmn |= a[j].key == mn[i].key && a[j].tag == mn[i].tag;
        inmx |= a[j].key == mx[i].key && a[j].tag == mx[i].tag;
      } else {
        inmn |= a[j] == mn[i];
        inmx |= a[j] == mx[i];
      }
    }
    assert(inmn && inmx);
  }
}
int main() {
  std::mt19937_64 rng(20261209);
  for (int it = 0; it < 4000; it++) {
    int n = 1 + rng() % 30, k = 1 + rng() % n, vmax = 1 + rng() % 10;
    std::vector<long long> a(n);
    for (auto &x : a) x = (long long)(rng() % vmax) - 5;
    check(a, k);
    std::vector<P> b(n);
    for (int i = 0; i < n; i++) b[i] = {(int)(rng() % vmax), i};
    check(b, k);
  }
  int n = 1 << 20;
  std::vector<int> a(n);
  for (auto &x : a) x = rng() % 1000000;
  auto mn = cp::slide_min(a, 1000);
  assert((int)mn.size() == n - 999);
  std::vector<double> d = {3.5, -1.0, 2.0};
  assert(cp::slide_max(d, 2) == std::vector<double>({3.5, 2.0}));
  return 0;
}
