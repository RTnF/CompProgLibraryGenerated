#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/geometry/line.hpp"
#include <cassert>
#include <random>

// Line<long double> on exact dyadic coordinates (the intersection parameters are checked against the point they give)
// and Line<long long> with integer results: crossing, parallel and collinear lines, segment endpoints, find_point.

int main() {
  using V = cp::Vec2<long double>;
  using L = cp::Line<long double>;
  {
    L a(V(0, 0), V(4, 0)), b(V(1, -1), V(1, 3));
    auto r = cp::vector_intersection(a, b);
    assert(r && r->first == 0.25L && r->second == 0.25L);
    auto p = cp::line_intersection(a, b);
    assert(p && p->x == 1 && p->y == 0);
    assert(cp::segment_intersection(a, b));
    L c(V(5, -1), V(5, 3));
    assert(cp::line_intersection(a, c) && !cp::segment_intersection(a, c));
    L d(V(0, 1), V(4, 1));
    assert(!cp::vector_intersection(a, d) && !cp::line_intersection(a, d) && !cp::segment_intersection(a, d));
    L e(V(4, 0), V(4, 5));   // touches a at its endpoint q
    auto t = cp::segment_intersection(a, e);
    assert(t && t->x == 4 && t->y == 0);
    assert(cp::find_point(L(V(0, 1), V(2, 5)), 3.0L) == 7);
  }
  std::mt19937 rng(7);
  auto rnd = [&](int lo, int hi) { return lo + (int)(rng() % (unsigned)(hi - lo + 1)); };
  for (int it = 0; it < 3000; it++) {
    using VI = cp::Vec2<long long>;
    VI p(rnd(-9, 9), rnd(-9, 9)), q(rnd(-9, 9), rnd(-9, 9)), r(rnd(-9, 9), rnd(-9, 9)), s(rnd(-9, 9), rnd(-9, 9));
    if (p == q || r == s) continue;
    cp::Line<long long> a(p, q), b(r, s);
    long long cr = VI::cross(q - p, s - r);
    auto v = cp::vector_intersection(a, b);
    assert(v.has_value() == (cr != 0));
    if (v) {
      long long A = q.x - p.x, B = -(s.x - r.x), C = q.y - p.y, D = -(s.y - r.y), E = r.x - p.x, F = r.y - p.y;
      long long g = A * D - B * C;
      assert(v->first == (D * E - B * F) / g && v->second == (A * F - C * E) / g);
      auto w = cp::line_intersection(a, b);
      assert(w && w->x == p.x + (q.x - p.x) * v->first && w->y == p.y + (q.y - p.y) * v->first);
      bool inside = 0 <= v->first && v->first <= 1 && 0 <= v->second && v->second <= 1;
      assert(cp::segment_intersection(a, b).has_value() == inside);
    }
    if (p.x != q.x) {
      long long slope = (q.y - p.y) / (q.x - p.x);
      for (long long x = -3; x <= 3; x++) assert(cp::find_point(a, x) == slope * x + (p.y - slope * p.x));
    }
  }
  return 0;
}
