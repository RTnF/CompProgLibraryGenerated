#pragma once
#include <cmath>
#include <vector>  // the common nested generator audits the standard vector declarations of every source

namespace cp {

// Xorshift64 generator (https://ja.wikipedia.org/wiki/Xorshift). The state must be nonzero for a full period
// (state 0 stays 0). Every method advances the state once per draw and takes O(1) time and extra space.
// - get(): the new state, in [0, 2^64).
// - get_int(mi, ma), get_ll(mi, ma): mi + (draw mod (ma - mi)), in [mi, ma). Requires mi < ma; the width is
//   computed in the unsigned type, so every pair mi < ma of the type is allowed.
// - get_double(): draw / 2^64 rounded to double, in [0, 1) (the largest draws, which round to 1, give the
//   predecessor of 1).
// - get_double(lo, hi): lo + unit * (hi - lo) for finite lo < hi, clipped into [lo, hi); if hi - lo overflows,
//   (1 - unit) * lo + unit * hi. Otherwise (lo >= hi, an infinity or a NaN) the original lo + unit * (hi - lo).
// - get_normal(): sqrt(-2 log x) cos(2 pi y) for two draws x, y (Box-Muller); +infinity for state 0.
// The binary64 contracts are in docs/xorshift.md.
class Xor64 {
  unsigned long long s;

  // The binary64 conversion can round the largest words up to one.
  double rounded_unit() { return static_cast<double>(get()) / 0x1p64; }

public:
  Xor64(unsigned long long s_) : s(s_) {}
  unsigned long long get() {
    unsigned long long x = s;
    x = x ^ (x << 7);
    s = x ^ (x >> 9);
    return s;
  }

  int get_int(int mi, int ma) {
    unsigned int lo = static_cast<unsigned int>(mi);
    unsigned int hi = static_cast<unsigned int>(ma);
    unsigned int width = hi - lo;
    unsigned long long draw = get();
    unsigned int offset = static_cast<unsigned int>(draw % static_cast<unsigned long long>(width));
    return static_cast<int>(lo + offset);
  }

  long long get_ll(long long mi, long long ma) {
    unsigned long long lo = static_cast<unsigned long long>(mi);
    unsigned long long hi = static_cast<unsigned long long>(ma);
    unsigned long long width = hi - lo;
    unsigned long long draw = get();
    return static_cast<long long>(lo + draw % width);
  }

  double get_double() {
    const double unit = rounded_unit();
    return unit < 0x1.fffffffffffffp-1 ? unit : 0x1.fffffffffffffp-1;
  }

  double get_double(double lo, double hi) {
    const double unit = rounded_unit();
    const double width = hi - lo;
    if (!(lo < hi) || !std::isfinite(lo) || !std::isfinite(hi)) {
      return lo + unit * width;
    }
    const double value = std::isfinite(width) ? lo + unit * width : (1.0 - unit) * lo + unit * hi;
    if (value >= hi) return std::nextafter(hi, lo);
    if (!(value >= lo)) return lo;
    return value;
  }

  double get_normal() {
    const double x = rounded_unit();
    const double y = rounded_unit();
    return std::sqrt(-2.0 * std::log(x)) * std::cos(0x1.921fb54442d18p2 * y);
  }
};

} // namespace cp
