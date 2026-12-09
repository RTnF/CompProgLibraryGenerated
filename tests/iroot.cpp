#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/number_theory/iroot.hpp"
#include <cassert>
#include <random>
using u64 = unsigned long long;
using u128 = unsigned __int128;
// whether r^k <= n, exactly
bool le(u64 r, int k, u64 n) {
  u128 p = 1;
  for (int i = 0; i < k; i++) { p *= r; if (p > n) return false; if (r <= 1) break; }
  return p <= n;
}
void check(u64 n, int k) {
  u64 r = cp::iroot(n, k);
  assert(le(r, k, n));
  assert(r == ~0ULL || !le(r + 1, k, n));
  if (k == 2) assert(cp::isqrt(n) == r);
}
int main() {
  std::mt19937_64 rng(1);
  std::vector<u64> special = {0, 1, 2, 3, 4, 8, 15, 16, 17, ~0ULL, ~0ULL - 1, 1ULL << 63, (1ULL << 32) - 1,
                              (1ULL << 32), 4294967295ULL * 4294967295ULL, 4294967296ULL * 4294967295ULL};
  for (int k = 1; k <= 70; k++) {
    for (u64 n : special) check(n, k);
    for (int it = 0; it < 3000; it++) {
      u64 n = rng() >> (rng() % 64);
      check(n, k);
      u64 r = cp::iroot(n, k);
      if (r >= 2 && k <= 63) {
        u128 p = 1;
        for (int i = 0; i < k; i++) p *= r;
        check((u64)p, k);
        check((u64)p - 1, k);
      }
    }
  }
  check(~0ULL, 1000000000);
  return 0;
}
