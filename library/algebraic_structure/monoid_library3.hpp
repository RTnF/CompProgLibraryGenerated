#pragma once
// 旧版のモノイド (experiments/library3/cpp/AlgebraicStructure/Monoid.hpp)

namespace cp {
namespace library3 {

template <class T> struct MonoidMul {
  T x;
  MonoidMul(T x_) : x(x_) {}
  MonoidMul() : MonoidMul(e()) {}
  static MonoidMul e() { return 1; }
  friend MonoidMul op(const MonoidMul &a, const MonoidMul &b) { return a.x * b.x; }
};

} // namespace library3
} // namespace cp
