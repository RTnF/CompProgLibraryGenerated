#pragma once
#include <algorithm>
#include <cassert>
#include <utility>

namespace cp {

// f(p, q): a condition on the fraction p / q that holds up to some value and fails above it; f(0, 1) must hold.
// Returns {{a, b}, {c, d}}: a / b is the greatest fraction with f and c / d is the least fraction without f, among the
// fractions with the numerators and the denominators 0 <= p <= n, 1 <= q <= n; {c, d} = {1, 0} if f holds for all.
// f is called O(log n) times, with coprime p and q. Precondition: 1 <= n <= 10^18.
template <class F>
std::pair<std::pair<long long, long long>, std::pair<long long, long long>> stern_brocot_search(long long n, F f) {
  assert(1 <= n);
  long long a = 0, b = 1, c = 1, d = 0;
  while (a + c <= n && b + d <= n) {
    bool side = f(a + c, b + d);
    // the end x on the side of the mediant moves to x + k y, y: the other end
    long long xp = side ? a : c;
    long long xq = side ? b : d;
    long long yp = side ? c : a;
    long long yq = side ? d : b;
    // the greatest k for which x + k y fits
    long long most_p = yp > 0 ? (n - xp) / yp : n;
    long long most_q = yq > 0 ? (n - xq) / yq : n;
    long long most = std::min(most_p, most_q);
    long long k = 1;
    while (2 * k <= most) {
      bool same = f(xp + 2 * k * yp, xq + 2 * k * yq);
      if (same != side) {
        break;
      }
      k *= 2;
    }
    long long t = k / 2;
    while (t > 0) {
      if (k + t <= most) {
        bool same = f(xp + (k + t) * yp, xq + (k + t) * yq);
        if (same == side) {
          k += t;
        }
      }
      t /= 2;
    }
    if (side) {
      a += k * c;
      b += k * d;
    } else {
      c += k * a;
      d += k * b;
    }
  }
  return {{a, b}, {c, d}};
}

} // namespace cp
