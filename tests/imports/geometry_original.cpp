// The original geometry headers (experiments/library/cpp/geometry/*.hpp, compiled with -I experiments/library/cpp)
// and the public ones give the same results on Vec2<long long> and Vec2<long double> (tests/test_geometry_original.py).
#include "template/small_template.hpp"
#include "library/geometry/polygon.hpp"
#include <cassert>
#include <random>
#include "geometry/polygon.hpp"

template <class T> static Vec2<T> o(cp::Vec2<T> v) { return Vec2<T>(v.x, v.y); }
template <class T> static bool same(Vec2<T> a, cp::Vec2<T> b) { return a.x == b.x && a.y == b.y; }

template <class T> static void run(std::mt19937 &rng, int span, T scale) {
  auto rnd = [&]() { return (T)((int)(rng() % (unsigned)(2 * span + 1)) - span) / scale; };
  for (int it = 0; it < 3000; it++) {
    cp::Vec2<T> a(rnd(), rnd()), b(rnd(), rnd()), c(rnd(), rnd()), d(rnd(), rnd());
    T k = rnd();
    assert(sign(a.x) == cp::sign(a.x));
    assert(same(o(a) + o(b), a + b) && same(o(a) - o(b), a - b) && same(o(a) * k, a * k) && same(o(a) * o(b), a * b));
    if (k != 0) assert(same(o(a) / k, a / k));
    if (b.x != 0 || b.y != 0) assert(same(o(a) / o(b), a / b));
    assert((o(a) == o(b)) == (a == b) && (o(a) != o(b)) == (a != b) && o(a).arg_zone() == a.arg_zone());
    assert(Vec2<T>::cross(o(a), o(b)) == cp::Vec2<T>::cross(a, b));
    assert(Vec2<T>::compare_arg(o(a), o(b)) == cp::Vec2<T>::compare_arg(a, b));
    assert(Vec2<T>::compare_x(o(a), o(b)) == cp::Vec2<T>::compare_x(a, b));
    if (a == b || c == d) continue;
    Line<T> l(o(a), o(b)), m(o(c), o(d));
    cp::Line<T> L(a, b), M(c, d);
    auto v1 = vector_intersection(l, m);
    auto v2 = cp::vector_intersection(L, M);
    assert(v1.has_value() == v2.has_value() && (!v1 || *v1 == *v2));
    auto w1 = line_intersection(l, m);
    auto w2 = cp::line_intersection(L, M);
    assert(w1.has_value() == w2.has_value() && (!w1 || same(*w1, *w2)));
    auto s1 = segment_intersection(l, m);
    auto s2 = cp::segment_intersection(L, M);
    assert(s1.has_value() == s2.has_value() && (!s1 || same(*s1, *s2)));
    if (sign(a.x - b.x)) assert(find_point(l, k) == cp::find_point(L, k));
  }
  for (int it = 0; it < 1500; it++) {
    int n = (int)(rng() % 12);
    std::vector<cp::Vec2<T>> P(n);
    std::vector<Vec2<T>> Q(n);
    for (int i = 0; i < n; i++) {
      P[i] = cp::Vec2<T>(rnd(), rnd());
      Q[i] = o(P[i]);
    }
    for (bool strict : {true, false}) {
      auto p = P;
      auto q = Q;
      auto h1 = convex_hull(q, strict);
      auto h2 = cp::convex_hull(p, strict);
      assert(h1.size() == h2.size());
      for (std::size_t i = 0; i < h1.size(); i++) assert(same(h1[i], h2[i]));
      for (int i = 0; i < n; i++) assert(same(q[i], p[i]));
    }
    assert(area(Q) == cp::area(P));
    cp::Vec2<T> x(rnd(), rnd());
    if (n >= 3) assert(in_polygon(o(x), Q) == cp::in_polygon(x, P));
  }
}

int main() {
  std::mt19937 rng(20261204);
  run<long long>(rng, 20, 1);
  run<long double>(rng, 40, 8);
  return 0;
}
