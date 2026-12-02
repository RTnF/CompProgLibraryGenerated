#pragma once
// 旧版の群 (experiments/library3/cpp/AlgebraicStructure/Group.hpp)

namespace cp {
namespace library3 {

template <class T> struct GroupSum {
  T x;
  GroupSum(T x_) : x(x_) {}
  GroupSum() : GroupSum(e()) {}
  static GroupSum e() { return 0; }
  friend GroupSum op(const GroupSum &a, const GroupSum &b) { return a.x + b.x; }
  GroupSum inv() const { return e().x - x; }
};

template <class T> struct GroupAffine {
  T a, b;
  GroupAffine(T a_, T b_) : a(a_), b(b_) {}
  GroupAffine() : GroupAffine(e()) {}
  static GroupAffine e() { return {1, 0}; }
  friend GroupAffine op(const GroupAffine &p, const GroupAffine &q) { return {p.a * q.a, p.b * q.a + q.b}; }
  GroupAffine inv() const { return {1 / a, -b / a}; }
};

} // namespace library3
} // namespace cp
