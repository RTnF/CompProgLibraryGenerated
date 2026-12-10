#pragma once
#include <functional>
#include <optional>
#include <queue>
#include <vector>

namespace cp {

// Slope trick: a convex piecewise linear function f, whose slopes change by 1 at the breakpoints, as two heaps of the
// breakpoints left and right of the minimum (initially f = 0).
// - min(): the minimum of f.
// - argmin_left(), argmin_right(): the minimum is attained exactly on [argmin_left(), argmin_right()]
//   (std::nullopt: unbounded on that side).
// - add_all(a): f(x) += a. add_plus(a): f(x) += max(0, x - a). add_minus(a): f(x) += max(0, a - x).
//   add_abs(a): f(x) += |x - a|.
// - clear_right(): f(x) <- min of f(y) over y <= x. clear_left(): f(x) <- min of f(y) over y >= x.
// - shift(a): f(x) <- f(x - a). slide(a, b) with a <= b: f(x) <- min of f(y) over x - b <= y <= x - a.
// Precondition: the breakpoints and the values at them fit in T (int, long long, ...). add_plus, add_minus and add_abs
// take O(log n) for n breakpoints, the others O(1) (clear_left and clear_right: O(1) plus the deallocation).
template <class T> class SlopeTrick {
  T value_, shift_left_, shift_right_;
  std::priority_queue<T> left_;                                     // breakpoints minus shift_left_
  std::priority_queue<T, std::vector<T>, std::greater<T>> right_; // breakpoints minus shift_right_

public:
  SlopeTrick() : value_(0), shift_left_(0), shift_right_(0) {}

  T min() const { return value_; }

  std::optional<T> argmin_left() const {
    if (left_.empty()) return std::nullopt;
    return left_.top() + shift_left_;
  }

  std::optional<T> argmin_right() const {
    if (right_.empty()) return std::nullopt;
    return right_.top() + shift_right_;
  }

  void add_all(T a) { value_ += a; }

  void add_plus(T a) {
    left_.push(a - shift_left_);
    T t = left_.top() + shift_left_; // t >= a
    left_.pop();
    value_ += t - a;
    right_.push(t - shift_right_);
  }

  void add_minus(T a) {
    right_.push(a - shift_right_);
    T t = right_.top() + shift_right_; // t <= a
    right_.pop();
    value_ += a - t;
    left_.push(t - shift_left_);
  }

  void add_abs(T a) {
    add_plus(a);
    add_minus(a);
  }

  void clear_left() {
    std::priority_queue<T> empty;
    left_ = empty;
  }

  void clear_right() {
    std::priority_queue<T, std::vector<T>, std::greater<T>> empty;
    right_ = empty;
  }

  void shift(T a) {
    shift_left_ += a;
    shift_right_ += a;
  }

  void slide(T a, T b) {
    shift_left_ += a;
    shift_right_ += b;
  }
};

} // namespace cp
