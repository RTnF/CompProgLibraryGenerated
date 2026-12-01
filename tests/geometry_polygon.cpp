#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/geometry/polygon.hpp"
#include <algorithm>
#include <cassert>
#include <random>
#include <set>
#include <vector>

// convex_hull on integer points against the brute-force extreme points (strict) and boundary points (non-strict, on
// distinct points),
// the counter-clockwise order from the smallest (x, y); area against the shoelace formula; in_polygon against an exact
// crossing count for points off the boundary.

using V = cp::Vec2<long long>;

static long long cross3(V o, V a, V b) { return V::cross(a - o, b - o); }

int main() {
  std::mt19937 rng(11);
  auto rnd = [&](int lo, int hi) { return lo + (int)(rng() % (unsigned)(hi - lo + 1)); };
  for (int it = 0; it < 1500; it++) {
    int n = rnd(0, 12);
    std::vector<V> p(n);
    for (auto &v : p) v = V(rnd(-6, 6), rnd(-6, 6));
    std::vector<V> orig = p;
    auto h = cp::convex_hull(p, true);
    if (n <= 2) {
      assert((int)h.size() == n);   // returned as given, not sorted
      continue;
    }
    std::vector<V> sorted = orig;
    std::sort(sorted.begin(), sorted.end(), V::compare_x);
    for (int i = 0; i < n; i++) assert(p[i] == sorted[i]);   // the input is sorted in place
    std::set<std::pair<long long, long long>> distinct;
    for (auto v : orig) distinct.insert({v.x, v.y});
    // extreme points: not in the closed convex hull of the others (not on a segment between two others or inside)
    std::set<std::pair<long long, long long>> extreme;
    std::vector<V> d;
    for (auto [x, y] : distinct) d.push_back(V(x, y));
    for (auto v : d) {
      bool ext = true;
      for (auto a : d)
        for (auto b : d)
          for (auto c : d) {
            if (!ext || v == a || v == b || v == c) continue;
            long long s1 = cross3(a, b, v), s2 = cross3(b, c, v), s3 = cross3(c, a, v);
            if ((s1 >= 0 && s2 >= 0 && s3 >= 0) || (s1 <= 0 && s2 <= 0 && s3 <= 0)) {
              // inside or on the triangle a b c (degenerate triangles: on a segment between two of them)
              if (cross3(a, b, c) != 0 || (std::min(a.x, b.x) <= v.x && v.x <= std::max(a.x, b.x) &&
                                           std::min(a.y, b.y) <= v.y && v.y <= std::max(a.y, b.y) && s1 == 0))
                ext = false;
            }
          }
      if (ext) extreme.insert({v.x, v.y});
    }
    if (d.size() >= 3 && extreme.size() >= 3) {
      std::set<std::pair<long long, long long>> got;
      for (auto v : h) got.insert({v.x, v.y});
      assert(got == extreme && h.size() == extreme.size());
      assert(h[0] == d[0]);
      for (std::size_t i = 0; i < h.size(); i++) assert(cross3(h[i], h[(i + 1) % h.size()], h[(i + 2) % h.size()]) > 0);
      long long twice = 0;
      for (std::size_t i = 0; i < h.size(); i++) twice += V::cross(h[i], h[(i + 1) % h.size()]);
      assert(cp::area(h) == twice / 2);   // counter-clockwise: positive, the half truncated toward zero
      // non-strict hulls (collinear boundary points kept) need distinct points: with a repeated point the original
      // algorithm keeps interior points (docs/experiments_findings.md)
      std::vector<V> q(d);
      std::shuffle(q.begin(), q.end(), rng);
      auto hn = cp::convex_hull(q, false);
      std::set<std::pair<long long, long long>> loose;
      for (auto v : hn) {
        loose.insert({v.x, v.y});
        bool on = false;
        for (std::size_t i = 0; i < h.size(); i++) {
          V a = h[i], b = h[(i + 1) % h.size()];
          if (cross3(a, b, v) == 0 && std::min(a.x, b.x) <= v.x && v.x <= std::max(a.x, b.x) &&
              std::min(a.y, b.y) <= v.y && v.y <= std::max(a.y, b.y))
            on = true;
        }
        assert(on);
      }
      for (auto e : extreme) assert(loose.count(e));
      // in_polygon on the strict hull for lattice points strictly inside / outside (no boundary points)
      for (int x = -7; x <= 7; x++)
        for (int y = -7; y <= 7; y++) {
          V v(x, y);
          bool boundary = false, inside = true;
          for (std::size_t i = 0; i < h.size(); i++) {
            long long c = cross3(h[i], h[(i + 1) % h.size()], v);
            if (c == 0 && std::min(h[i].x, h[(i + 1) % h.size()].x) <= x &&
                x <= std::max(h[i].x, h[(i + 1) % h.size()].x) && std::min(h[i].y, h[(i + 1) % h.size()].y) <= y &&
                y <= std::max(h[i].y, h[(i + 1) % h.size()].y))
              boundary = true;
            if (c <= 0) inside = false;
          }
          // the crossing count uses find_point on Line<long long> (integer slope): only exact for slopes in Z
          bool integral = true;
          for (std::size_t i = 0; i < h.size(); i++) {
            V a = h[i], b = h[(i + 1) % h.size()];
            if (a.x != b.x && (b.y - a.y) % (b.x - a.x) != 0) integral = false;
          }
          if (!boundary && integral) assert(cp::in_polygon(v, h) == inside);
        }
    }
  }
  cp::Polygon<long double> sq{cp::Vec2<long double>(0, 0), cp::Vec2<long double>(2, 0), cp::Vec2<long double>(2, 2),
                              cp::Vec2<long double>(0, 2)};
  assert(cp::area(sq) == 4 && cp::in_polygon(cp::Vec2<long double>(1, 1), sq) &&
         !cp::in_polygon(cp::Vec2<long double>(3, 1), sq));
  return 0;
}
