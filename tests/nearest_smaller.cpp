#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/array/nearest_smaller.hpp"
#include <algorithm>
#include <cassert>
#include <random>
#include <vector>

// Compared by the first component only (a strict weak order that is not total).
struct P {
  int key, tag;
  bool operator<(const P &o) const { return key < o.key; }
};
template <class T> void check(const std::vector<T> &a) {
  int n = a.size();
  auto l = cp::nearest_smaller_left(a), r = cp::nearest_smaller_right(a);
  assert((int)l.size() == n && (int)r.size() == n);
  for (int i = 0; i < n; i++) {
    int x = i - 1, y = i + 1;
    while (x >= 0 && !(a[x] < a[i])) x--;
    while (y < n && !(a[y] < a[i])) y++;
    assert(l[i] == x && r[i] == y);
  }
}
int main() {
  std::mt19937 rng(20261210);
  for (int it = 0; it < 4000; it++) {
    int n = rng() % 30, v = 1 + rng() % 12;
    std::vector<int> a(n);
    std::vector<P> b(n);
    std::vector<long long> h(n);
    for (int i = 0; i < n; i++) {
      a[i] = (int)(rng() % v) - 3;
      b[i] = {(int)(rng() % v), i};
      h[i] = rng() % v;
    }
    check(a);
    check(b);
    long long best = 0;
    for (int i = 0; i < n; i++) {
      long long m = h[i];
      for (int j = i; j < n; j++) m = std::min(m, h[j]), best = std::max(best, m * (j - i + 1));
    }
    assert(cp::largest_rectangle(h) == best);
  }
  int n = 1 << 20;
  std::vector<long long> up(n), flat(n, 1000000000LL);
  for (int i = 0; i < n; i++) up[i] = i;
  assert(cp::largest_rectangle(flat) == 1000000000LL * n);
  assert(cp::largest_rectangle(up) == (long long)(n / 2) * (n - n / 2));
  assert(cp::largest_rectangle({2, 1, 5, 6, 2, 3}) == 10);
}
