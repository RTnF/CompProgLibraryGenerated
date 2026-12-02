// Random float/double/long double operands and the hardware results of + - * /, printed exactly as
// "p op a_num a_exp b_num b_exp r_num r_exp" where value = num * 2^exp (num a sign and a 64-bit magnitude).
#include <cmath>
#include <cstdio>
#include <random>

struct Ex { bool neg; unsigned long long mag; int exp; };

template <class F> Ex exact(F x, int bits) {
  if (x == 0) return {false, 0, 0};
  int e;
  F m = std::frexp(x, &e);  // x = m 2^e, 0.5 <= |m| < 1, at most `bits` significant bits
  return {m < 0, (unsigned long long)std::ldexp(m < 0 ? -m : m, bits), e - bits};
}

void put(const Ex &v) { std::printf(" %s%llu %d", v.neg ? "-" : "", v.mag, v.exp); }

template <class F> void run(std::mt19937_64 &rng, int bits, int count) {
  std::uniform_real_distribution<double> u(-1, 1);
  std::uniform_int_distribution<int> sc(-40, 40);
  for (int i = 0; i < count; i++) {
    F a = (F)std::ldexp((F)u(rng), sc(rng)) + (F)u(rng) / 3, b = (F)std::ldexp((F)u(rng), sc(rng)) - (F)u(rng) / 7;
    if (i % 5 == 0) b = (F)(long long)(u(rng) * 1e6);
    F rs[4] = {a + b, a - b, a * b, b != 0 ? a / b : a};
    const char *ops = "+-*/";
    for (int k = 0; k < 4; k++) {
      if (k == 3 && b == 0) continue;
      std::printf("%d %c", bits, ops[k]);
      put(exact(a, bits)); put(exact(b, bits)); put(exact(rs[k], bits));
      std::printf("\n");
    }
  }
}

int main() {
  std::mt19937_64 rng(20261202);
  run<float>(rng, 24, 300);
  run<double>(rng, 53, 300);
  run<long double>(rng, 64, 300);
}
