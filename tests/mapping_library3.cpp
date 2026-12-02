#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/algebraic_structure/mapping_library3.hpp"
#include <cassert>

// cp::library3::Affine: ide, apply (also with a different U), compose as the composition, inv.
int main() {
  using F = cp::library3::Affine<long long>;
  assert(F().a == 1 && F().b == 0 && F::ide().a == 1 && F::ide().b == 0);
  for (long long a = -4; a <= 4; a++)
    for (long long b = -4; b <= 4; b++)
      for (long long c = -3; c <= 3; c++)
        for (long long d = -3; d <= 3; d++) {
          F p(a, b), q(c, d), pq = compose(p, q);
          for (long long x = -3; x <= 3; x++) {
            assert(p.apply(x) == a * x + b);
            assert(pq.apply(x) == q.apply(p.apply(x)));
          }
        }
  F f(3, -2);
  assert(f.apply(2.5) == 5.5);          // U = double
  assert(f.apply<int>(4) == 10);
  cp::library3::Affine<double> g(4, 2);
  auto h = compose(g, g.inv());
  assert(h.a == 1 && h.b == 0);
}
