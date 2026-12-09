#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/number_theory/discrete_log.hpp"
#include <cassert>
#include <random>
long long naive(long long x, long long y, long long m) {
  x %= m; y %= m; long long p = 1 % m;
  for (long long k = 0; k <= 2 * m + 40; k++) { if (p == y) return k; p = p * x % m; }
  return -1;
}
int main() {
  for (long long m = 1; m <= 60; m++) for (long long x = 0; x < m + 2; x++) for (long long y = 0; y < m + 2; y++)
    assert(cp::discrete_log(x, y, m) == naive(x, y, m));
  std::mt19937_64 rng(5);
  for (int t = 0; t < 3000; t++) {
    long long m = 1 + rng() % 5000, x = rng() % (3 * m), y = rng() % (2 * m);
    if (rng() % 2) { long long k = rng() % 100; y = cp::discrete_log_pow(x % m, k, m); }
    assert(cp::discrete_log(x, y, m) == naive(x, y, m));
  }
  // large modulus: answers verified by exponentiation, minimality spot-checked
  for (int t = 0; t < 200; t++) {
    long long m = (1LL << 31) - 1 - rng() % 1000, x = rng() % m; long long k0 = rng() % m;
    long long y = cp::discrete_log_pow(x, k0, m);
    long long k = cp::discrete_log(x, y, m);
    assert(k >= 0 && k <= k0 && cp::discrete_log_pow(x, k, m) == y);
  }
  assert(cp::discrete_log(2, 0, 1LL << 30) == 30);
  assert(cp::discrete_log(6, 0, 1LL << 30) == 30);
  assert(cp::discrete_log(3, 3, 4) == 1 && cp::discrete_log(3, 2, 4) == -1 && cp::discrete_log(2, 3, 4) == -1);
  return 0;
}
