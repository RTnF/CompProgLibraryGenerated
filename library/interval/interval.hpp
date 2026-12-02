#pragma once
#include <algorithm>
#include <cassert>
#include <compare>
#include <istream>
#include <ostream>
#include <vector>  // the common nested generator audits the standard vector declarations of every source

namespace cp {

// The half-open interval [start, end) of values of type T, with an `empty` flag (start == end).
// Derived from experiments/library/cpp/interval/interval.hpp: the class template keeps its type parameter T (the
// verified instance is Interval<long long>, instantiated explicitly below).
// The accessors are const.
// Preconditions: Interval(start, end) requires start <= end (checked by assert). Time O(1), extra space O(1).
template <class T = long long> struct Interval {
  T s, e;
  bool is_n;
  constexpr Interval(T start_, T end_) : s(start_), e(end_), is_n(start_ == end_) { assert(start_ <= end_); }
  constexpr Interval() : s(0), e(0), is_n(true) {}
  constexpr T start() const { return s; }
  constexpr T end() const { return e; }
  constexpr bool is_null() const { return is_n; }
  constexpr T length() const { return e - s; }
  constexpr auto operator<=>(const Interval &r) const = default;
  constexpr bool operator==(const Interval &r) const = default;
  // The common part of two intervals; the empty interval [0, 0) if they do not overlap.
  Interval intersection(const Interval &b) const {
    if (b.s >= e || s >= b.e) {
      return Interval();
    }
    return Interval(std::max(s, b.s), std::min(e, b.e));
  }

  friend std::istream &operator>>(std::istream &is, Interval &m) {
    is >> m.s >> m.e;
    return is;
  }
  friend std::ostream &operator<<(std::ostream &os, const Interval &m) {
    os << '[' << m.s << ", " << m.e << ')';
    return os;
  }
};

template struct Interval<long long>;

} // namespace cp
