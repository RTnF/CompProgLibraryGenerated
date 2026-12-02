// The public cp::library3::GroupSum / GroupAffine / Affine / MonoidMul against the originals
// experiments/library3/cpp/AlgebraicStructure/{Group,Mapping,Monoid}.hpp on long long and double values.
#include "AlgebraicStructure/Group.hpp"
#include "AlgebraicStructure/Mapping.hpp"
#include "AlgebraicStructure/Monoid.hpp"
#include "library/algebraic_structure/group_library3.hpp"
#include "library/algebraic_structure/mapping_library3.hpp"
#include "library/algebraic_structure/monoid_library3.hpp"
#include <cassert>
#include <cstring>

namespace L = cp::library3;

static bool same(double a, double b) { return std::memcmp(&a, &b, sizeof a) == 0; }

int main() {
  assert(GroupSum<ll>().x == L::GroupSum<long long>().x && GroupSum<ll>::e().x == L::GroupSum<long long>::e().x);
  assert(same(GroupSum<double>(0.0).inv().x, L::GroupSum<double>(0.0).inv().x));
  assert(MonoidMul<ll>().x == L::MonoidMul<long long>().x);
  assert(Affine<ll>().a == L::Affine<long long>().a && Affine<ll>::ide().b == L::Affine<long long>::ide().b);
  for (ll a = -6; a <= 6; a++)
    for (ll b = -6; b <= 6; b++) {
      assert(op(GroupSum<ll>(a), GroupSum<ll>(b)).x == op(L::GroupSum<long long>(a), L::GroupSum<long long>(b)).x);
      assert(GroupSum<ll>(a).inv().x == L::GroupSum<long long>(a).inv().x);
      assert(op(MonoidMul<ll>(a), MonoidMul<ll>(b)).x == op(L::MonoidMul<long long>(a), L::MonoidMul<long long>(b)).x);
      for (ll c = -3; c <= 3; c++)
        for (ll d = -3; d <= 3; d++) {
          auto o = op(GroupAffine<ll>(a, b), GroupAffine<ll>(c, d));
          auto p = op(L::GroupAffine<long long>(a, b), L::GroupAffine<long long>(c, d));
          assert(o.a == p.a && o.b == p.b);
          auto f = compose(Affine<ll>(a, b), Affine<ll>(c, d));
          auto g = compose(L::Affine<long long>(a, b), L::Affine<long long>(c, d));
          assert(f.a == g.a && f.b == g.b);
          assert(Affine<ll>(a, b).apply(c) == L::Affine<long long>(a, b).apply(c));
          assert(same(Affine<ll>(a, b).apply(c + 0.5), L::Affine<long long>(a, b).apply(c + 0.5)));
        }
      if (a != 0) {
        auto o = GroupAffine<double>(a, b).inv();
        auto p = L::GroupAffine<double>(a, b).inv();
        assert(same(o.a, p.a) && same(o.b, p.b));
        auto f = Affine<double>(a, b).inv();
        auto g = L::Affine<double>(a, b).inv();
        assert(same(f.a, g.a) && same(f.b, g.b));
        auto x = GroupAffine<ll>(a, b).inv();
        auto y = L::GroupAffine<long long>(a, b).inv();
        assert(x.a == y.a && x.b == y.b);
      }
    }
}
