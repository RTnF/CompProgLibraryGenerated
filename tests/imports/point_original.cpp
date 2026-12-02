// The public cp::Point / cp::Point3 (library/geometry/point.hpp) against the original
// experiments/library3/cpp/Geometry/Point.hpp: fields, quadrants, setters, operator<, sorting and operator<<.
#include "Geometry/Point.hpp"
#include "library/geometry/point.hpp"
#include <cassert>
#include <random>
#include <sstream>

int main() {
  std::mt19937_64 rng(20261202);
  for (int it = 0; it < 4000; it++) {
    long long r = it % 3 == 0 ? 3 : it % 3 == 1 ? 100 : 1000000000LL;
    auto rnd = [&] { return (long long)(rng() % (2 * r + 1)) - r; };
    long long ax = rnd(), ay = rnd(), bx = rnd(), by = rnd();
    Point<ll> oa(ax, ay), ob(bx, by);
    cp::Point<long long> pa(ax, ay), pb(bx, by);
    assert(oa.quadrant == pa.quadrant && ob.quadrant == pb.quadrant);
    assert((oa < ob) == (pa < pb) && (ob < oa) == (pb < pa));
    long long v = rnd();
    oa.setX(v), pa.setX(v), ob.setY(v), pb.setY(v);
    assert(oa.x == pa.x && oa.y == pa.y && oa.quadrant == pa.quadrant);
    assert(ob.x == pb.x && ob.y == pb.y && ob.quadrant == pb.quadrant);
    assert((oa < ob) == (pa < pb));
    std::ostringstream s1, s2;
    s1 << oa;
    s2 << pa;
    assert(s1.str() == s2.str());
  }
  Point<ll> o0;
  cp::Point<long long> p0;
  assert(o0.x == p0.x && o0.y == p0.y && o0.quadrant == p0.quadrant);
  Point3<ll> o3(1, 2, 3);
  cp::Point3<long long> p3(1, 2, 3);
  assert(o3.x == p3.x && o3.y == p3.y && o3.z == p3.z);
}
