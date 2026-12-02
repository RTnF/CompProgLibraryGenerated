#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/geometry/point.hpp"
#include <algorithm>
#include <cassert>
#include <random>
#include <sstream>
#include <vector>

// Point<long long>: the quadrant of every sign pattern, the setters, operator< as a strict total order on a grid
// with the origin (irreflexive, asymmetric, transitive, total on distinct points), sorting against a reference
// order by the argument in (-pi, pi] (origin and positive x-axis at 0, ties on a ray lexicographic), operator<<,
// and Point3.

namespace {
using P = cp::Point<long long>;

// 0: argument in (-pi, 0); 1: argument 0 (the origin and the positive x-axis); 2: argument in (0, pi]
int half(const P &p) {
  if (p.y < 0) return 0;
  if (p.y == 0 && p.x >= 0) return 1;
  return 2;
}

bool reference_less(const P &a, const P &b) {
  if (half(a) != half(b)) return half(a) < half(b);
  long long c = a.x * b.y - b.x * a.y;
  if (c != 0) return c > 0;
  return a.x != b.x ? a.x < b.x : a.y < b.y;
}
} // namespace

int main() {
  assert(P().x == 0 && P().y == 0 && P().quadrant == 2);
  assert(P(-1, -1).quadrant == 0 && P(0, -1).quadrant == 1 && P(1, -1).quadrant == 1);
  assert(P(1, 0).quadrant == 2 && P(0, 1).quadrant == 2 && P(-1, 0).quadrant == 3 && P(-1, 1).quadrant == 3);
  P p(3, 4);
  p.setX(-3);
  assert(p.x == -3 && p.y == 4 && p.quadrant == 3);
  p.setY(-4);
  assert(p.x == -3 && p.y == -4 && p.quadrant == 0);
  p.setX(0);
  assert(p.quadrant == 1);
  p.y = 5;
  p.setQuadrant();
  assert(p.quadrant == 2);

  std::vector<P> grid;
  for (int x = -3; x <= 3; x++)
    for (int y = -3; y <= 3; y++) grid.emplace_back(x, y);
  for (auto &a : grid) {
    assert(!(a < a));
    for (auto &b : grid) {
      bool distinct = a.x != b.x || a.y != b.y;
      assert(!(a < b && b < a));
      assert(!distinct || a < b || b < a);
      assert((a < b) == reference_less(a, b));
      for (auto &c : grid)
        if (a < b && b < c) assert(a < c);
    }
  }

  std::mt19937_64 rng(20261202);
  for (int it = 0; it < 200; it++) {
    long long r = it % 2 ? 1000000000LL : 20;
    std::vector<P> ps;
    for (int i = 0; i < 300; i++)
      ps.emplace_back((long long)(rng() % (2 * r + 1)) - r, (long long)(rng() % (2 * r + 1)) - r);
    auto qs = ps;
    std::sort(ps.begin(), ps.end());
    std::sort(qs.begin(), qs.end(), reference_less);
    for (int i = 0; i < 300; i++) assert(ps[i].x == qs[i].x && ps[i].y == qs[i].y);
  }

  std::ostringstream os;
  os << P(-2, 7);
  assert(os.str() == "-2 7");
  cp::Point3<long long> q(1, -2, 3);
  assert(q.x == 1 && q.y == -2 && q.z == 3);
  cp::Point<double> d(-0.5, 0.25);
  assert(d.quadrant == 3);
}
