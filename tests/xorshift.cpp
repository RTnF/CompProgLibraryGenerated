#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/random/xorshift.hpp"
#include <array>
#include <bit>
#include <cstdint>
#include <limits>
#include <random>

__extension__ typedef __int128 i128;
__extension__ typedef unsigned __int128 u128;

// Verbatim copy of the original class of experiments/library/cpp/random/xorshift.hpp (the test is compiled
// without -I, so the header cannot be included as is). Its integer draws overflow when ma - mi does not fit,
// get_double() can return 1.0 and get_double(lo, hi) can return hi (docs/experiments_findings.md); the checks
// below compare with it only where it is defined and inside its documented range.
class OriginalXor64 {
  ull s;

public:
  OriginalXor64(ull s_) : s(s_) {}
  ull get() {
    ull x = s;
    x ^= x << 7;
    return s = x ^ (x >> 9);
  }
  int get_int(int mi, int ma) { return mi + get() % (ma - mi); }
  ll get_ll(ll mi, ll ma) { return mi + get() % (ma - mi); }
  double get_double() { return get() / pow(2.0, 64); }
  double get_double(double mi, double ma) { return mi + get_double() * (ma - mi); }
  double get_normal() {
    double x = get_double(), y = get_double();
    return sqrt(-2.0 * log(x)) * cos(2.0 * M_PI * y);
  }
};

// Independent oracle written as a free function over a plain state.
unsigned long long oracle_next(unsigned long long &state) {
  unsigned long long x = state;
  x ^= x << 7;
  x ^= x >> 9;
  state = x;
  return x;
}

// The state whose next word is `word` (the step is a bijection).
unsigned long long invert(unsigned long long word) {
  for (unsigned shift = 9; shift < 64; shift *= 2) word ^= word >> shift;
  for (unsigned shift = 7; shift < 64; shift *= 2) word ^= word << shift;
  return word;
}

bool same_bits(double a, double b) { return std::bit_cast<std::uint64_t>(a) == std::bit_cast<std::uint64_t>(b); }

void check_int(unsigned long long seed, int mi, int ma) {
  cp::Xor64 g(seed);
  unsigned long long state = seed;
  const unsigned long long word = oracle_next(state);
  const int got = g.get_int(mi, ma);
  const i128 width = static_cast<i128>(ma) - mi;
  assert(got == mi + static_cast<i128>(word % static_cast<unsigned long long>(width)));
  assert(mi <= got && got < ma);
  if (width <= std::numeric_limits<int>::max()) {
    OriginalXor64 o(seed);
    assert(o.get_int(mi, ma) == got);
  }
  assert(g.get() == oracle_next(state));
}

void check_ll(unsigned long long seed, long long mi, long long ma) {
  cp::Xor64 g(seed);
  unsigned long long state = seed;
  const unsigned long long word = oracle_next(state);
  const long long got = g.get_ll(mi, ma);
  const u128 width = static_cast<u128>(static_cast<i128>(ma) - mi);
  assert(static_cast<i128>(got) == mi + static_cast<i128>(word % width));
  assert(mi <= got && got < ma);
  if (static_cast<i128>(ma) - mi <= std::numeric_limits<long long>::max()) {
    OriginalXor64 o(seed);
    assert(o.get_ll(mi, ma) == got);
  }
  assert(g.get() == oracle_next(state));
}

void check_unit(unsigned long long seed) {
  cp::Xor64 g(seed);
  OriginalXor64 o(seed);
  const double got = g.get_double(), expected = o.get_double();
  assert(0.0 <= got && got < 1.0);
  assert(expected < 1.0 ? same_bits(got, expected) : got == std::nextafter(1.0, 0.0));
  assert(g.get() == o.get());
}

void check_interval(unsigned long long seed, double lo, double hi) {
  cp::Xor64 g(seed);
  OriginalXor64 o(seed);
  const double got = g.get_double(lo, hi), expected = o.get_double(lo, hi);
  if (lo < hi && std::isfinite(lo) && std::isfinite(hi)) {
    assert(lo <= got && got < hi);
    if (lo <= expected && expected < hi) assert(same_bits(got, expected));
  } else {
    assert(same_bits(got, expected) || (std::isnan(got) && std::isnan(expected)));
  }
  assert(g.get() == o.get());
}

void check_normal(unsigned long long seed) {
  cp::Xor64 g(seed);
  OriginalXor64 o(seed);
  const double got = g.get_normal(), expected = o.get_normal();
  assert(same_bits(got, expected));
  assert(seed == 0 ? std::isinf(got) && got > 0 : std::isfinite(got));
  assert(g.get() == o.get());
}

int main() {
  const unsigned long long seeds[] = {0, 1, 2, 88172645463325252ull, 0x8000000000000000ull, ~0ull, 123456789ull};
  for (auto seed : seeds) {
    cp::Xor64 generator(seed);
    unsigned long long state = seed;
    for (int i = 0; i < 100000; ++i) {
      const auto expected = oracle_next(state);
      assert(generator.get() == expected);
    }
  }
  // The all-zero state is a fixed point; any other state never reaches it in the first million steps.
  cp::Xor64 zero(0);
  for (int i = 0; i < 10; ++i) assert(zero.get() == 0);
  cp::Xor64 live(88172645463325252ull);
  for (int i = 0; i < 1000000; ++i) assert(live.get() != 0);

  constexpr int imin = std::numeric_limits<int>::min(), imax = std::numeric_limits<int>::max();
  constexpr long long lmin = std::numeric_limits<long long>::min(), lmax = std::numeric_limits<long long>::max();
  constexpr double dmax = std::numeric_limits<double>::max();
  constexpr double dmin = std::numeric_limits<double>::min();
  constexpr double denorm = std::numeric_limits<double>::denorm_min();
  constexpr double inf = std::numeric_limits<double>::infinity();
  const double nan = std::numeric_limits<double>::quiet_NaN();
  const std::array<std::pair<int, int>, 6> ints{{{imin, imax}, {imin, imin + 1}, {imax - 1, imax}, {-5, 7}, {0, 1}, {-1, imax}}};
  const std::array<std::pair<long long, long long>, 6> lls{
      {{lmin, lmax}, {lmin, lmin + 1}, {lmax - 1, lmax}, {-5, 7}, {0, 1}, {-1, lmax}}};
  const std::array<std::pair<double, double>, 15> intervals{{
      {-dmax, dmax}, {-dmax, dmax / 2}, {-dmax, -dmax / 2}, {dmax / 2, dmax}, {-dmin, dmin}, {-denorm, denorm},
      {0.0, denorm}, {-0.0, denorm}, {-denorm, -0.0}, {1.0, std::nextafter(1.0, 2.0)}, {-2.0, 3.0},
      {3.0, -2.0}, {1.0, 1.0}, {0.0, inf}, {nan, 1.0}}};
  std::mt19937_64 random(731);
  std::vector<unsigned long long> trial_seeds;
  for (int trial = 0; trial < 5000; ++trial) trial_seeds.push_back(random());
  // the words that round to 1.0 and the smallest nonzero word
  for (auto word : {0ull, 1ull, ~0ull / 2, ~0ull - 1024, ~0ull - 1, ~0ull}) trial_seeds.push_back(invert(word));
  for (auto seed : trial_seeds) {
    for (auto [mi, ma] : ints) check_int(seed, mi, ma);
    for (auto [mi, ma] : lls) check_ll(seed, mi, ma);
    const int a = static_cast<int>(random()), b = static_cast<int>(random());
    if (a != b) check_int(seed, std::min(a, b), std::max(a, b));
    const long long c = static_cast<long long>(random()), d = static_cast<long long>(random());
    if (c != d) check_ll(seed, std::min(c, d), std::max(c, d));
    check_unit(seed);
    check_normal(seed);
    for (auto [lo, hi] : intervals) check_interval(seed, lo, hi);
    double x = std::bit_cast<double>(random()), y = std::bit_cast<double>(random());
    if (std::isfinite(x) && std::isfinite(y) && x != y) check_interval(seed, std::min(x, y), std::max(x, y));
  }
  check_normal(0);
  return 0;
}
