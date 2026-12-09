#pragma once
#include "template/small_template.hpp"

// https://ja.wikipedia.org/wiki/Xorshift
class Xor64 {
  ull s;

  // get() / 2**64; the largest words round up to 1.0
  double rounded_unit() { return get() / pow(2.0, 64); }

public:
  Xor64(ull s_) : s(s_) {}
  // [0, 2**64)
  ull get() {
    ull x = s;
    x ^= x << 7;
    return s = x ^ (x >> 9);
  }
  // [min, max); the width is computed unsigned, so it does not overflow
  int get_int(int mi, int ma) {
    unsigned int width = (unsigned int)ma - (unsigned int)mi;
    return (int)((unsigned int)mi + (unsigned int)(get() % width));
  }
  // [min, max)
  ll get_ll(ll mi, ll ma) {
    ull width = (ull)ma - (ull)mi;
    return (ll)((ull)mi + get() % width);
  }
  // [0, 1)
  double get_double() {
    double unit = rounded_unit();
    return unit < 0x1.fffffffffffffp-1 ? unit : 0x1.fffffffffffffp-1;
  }
  // [min, max) for finite min < max
  double get_double(double mi, double ma) {
    double unit = rounded_unit(), width = ma - mi;
    if (!(mi < ma) || !isfinite(mi) || !isfinite(ma)) return mi + unit * width;
    double value = isfinite(width) ? mi + unit * width : (1.0 - unit) * mi + unit * ma;
    if (value >= ma) return nextafter(ma, mi);
    if (!(value >= mi)) return mi;
    return value;
  }
  // normal
  double get_normal() {
    double x = rounded_unit(), y = rounded_unit();
    return sqrt(-2.0 * log(x)) * cos(2.0 * M_PI * y);
  }
};
