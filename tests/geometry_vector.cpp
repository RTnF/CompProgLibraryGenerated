#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/geometry/vector.hpp"
#include <algorithm>
#include <cassert>
#include <cmath>
#include <random>
#include <vector>

// Vec2<long long>: the operators against the formulas, sign with EPS, arg_zone, and the two comparators as orders
// (compare_arg orders by the angle in (-pi, pi] as atan2 does, equal directions are equivalent; compare_x is
// lexicographic). Vec2<long double> (the default) on a few exact values.

int main() {
  using V = cp::Vec2<long long>;
  std::mt19937_64 rng(20261201);
  auto rnd = [&](long long lo, long long hi) { return lo + (long long)(rng() % (unsigned long long)(hi - lo + 1)); };
  assert(cp::sign(0LL) == 0 && cp::sign(1LL) == 1 && cp::sign(-1LL) == -1);
  assert(cp::sign(1e-13L) == 0 && cp::sign(2e-12L) == 1 && cp::sign(-2e-12L) == -1);
  for (int it = 0; it < 2000; it++) {
    V a(rnd(-1000, 1000), rnd(-1000, 1000)), b(rnd(-1000, 1000), rnd(-1000, 1000));
    long long k = rnd(-50, 50);
    V s = a + b, d = a - b, m = a * b;
    assert(s.x == a.x + b.x && s.y == a.y + b.y && d.x == a.x - b.x && d.y == a.y - b.y);
    assert(m.x == a.x * b.x - a.y * b.y && m.y == a.x * b.y + a.y * b.x);
    V t = a * k;
    assert(t.x == a.x * k && t.y == a.y * k);
    if (k != 0) {
      V q = a / k;
      assert(q.x == a.x / k && q.y == a.y / k);
    }
    if (b.x != 0 || b.y != 0) {
      long long n = b.x * b.x + b.y * b.y;
      V q = a / b;
      assert(q.x == (a.x * b.x + a.y * b.y) / n && q.y == (a.y * b.x - a.x * b.y) / n);
    }
    assert((a == b) == (a.x == b.x && a.y == b.y) && (a != b) == !(a == b));
    assert(V::cross(a, b) == a.x * b.y - a.y * b.x);
    assert(V::compare_x(a, b) == (a.x != b.x ? a.x < b.x : a.y < b.y));
    if ((a.x || a.y) && (b.x || b.y)) {
      // the zones -3 ... 4 order the angles as atan2 does, in (-pi, pi] (the negative x axis last)
      long double ta = std::atan2((long double)a.y, (long double)a.x);
      long double tb = std::atan2((long double)b.y, (long double)b.x);
      if (std::fabs(ta - tb) > 1e-9L) assert(V::compare_arg(a, b) == (ta < tb));
      else if (V::cross(a, b) == 0) assert(!V::compare_arg(a, b));
    }
  }
  int zone[3][3] = {{-3, 4, 3}, {-2, 0, 2}, {-1, 0, 1}};
  for (int x = -2; x <= 2; x++)
    for (int y = -2; y <= 2; y++) assert(V(x, y).arg_zone() == zone[(x > 0) - (x < 0) + 1][(y > 0) - (y < 0) + 1]);
  V z;
  assert(z.x == 0 && z.y == 0);
  cp::Vec2<> p(1.5L, -2.0L), q(0.5L, 4.0L);
  assert((p + q) == cp::Vec2<>(2.0L, 2.0L) && cp::Vec2<>::cross(p, q) == 1.5L * 4.0L - (-2.0L) * 0.5L);
  return 0;
}
