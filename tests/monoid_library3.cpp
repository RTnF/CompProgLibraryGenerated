#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/algebraic_structure/monoid_library3.hpp"
#include <cassert>

// cp::library3::MonoidMul: e, op, the monoid laws.
int main() {
  using M = cp::library3::MonoidMul<long long>;
  assert(M().x == 1 && M::e().x == 1 && M(-3).x == -3);
  for (long long a = -5; a <= 5; a++)
    for (long long b = -5; b <= 5; b++) {
      assert(op(M(a), M(b)).x == a * b);
      assert(op(M::e(), M(a)).x == a && op(M(a), M::e()).x == a);
      for (long long c = -3; c <= 3; c++) assert(op(op(M(a), M(b)), M(c)).x == op(M(a), op(M(b), M(c))).x);
    }
}
