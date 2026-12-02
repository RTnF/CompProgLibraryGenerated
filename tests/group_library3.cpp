#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/algebraic_structure/group_library3.hpp"
#include <cassert>

// cp::library3::GroupSum / GroupAffine: the values of every member and the group laws (long long and double).
int main() {
  using S = cp::library3::GroupSum<long long>;
  using A = cp::library3::GroupAffine<double>;
  assert(S().x == 0 && S::e().x == 0 && S(5).x == 5);
  for (long long a = -5; a <= 5; a++)
    for (long long b = -5; b <= 5; b++) {
      assert(op(S(a), S(b)).x == a + b);
      assert(S(a).inv().x == -a && op(S(a), S(a).inv()).x == 0);
      for (long long c = -3; c <= 3; c++) assert(op(op(S(a), S(b)), S(c)).x == op(S(a), op(S(b), S(c))).x);
    }
  assert(A().a == 1 && A().b == 0);
  A p(2, 3), q(-0.5, 4), r(4, -1);
  A pq = op(p, q);
  assert(pq.a == -1 && pq.b == 2.5);
  for (double x : {0.0, 1.0, -2.5}) assert(pq.a * x + pq.b == q.a * (p.a * x + p.b) + q.b);
  A l = op(op(p, q), r), m = op(p, op(q, r));
  assert(l.a == m.a && l.b == m.b);
  A i = op(p, p.inv());
  assert(i.a == 1 && i.b == 0);
  cp::library3::GroupAffine<long long> z(-1, 7);
  assert(z.inv().a == -1 && z.inv().b == 7);
}
