#pragma once
#include <algorithm>
#include <map>
#include <utility>

namespace cp {

// A set of integers, held as separated half-open intervals [l, r). insert(l, r) and erase(l, r) (l <= r) add and remove
// all the integers of [l, r): amortized O(log n), where n is the number of intervals. The queries are O(log n).
// T is a signed integer type; the bounds and size() have to fit in T.
template <class T = long long> class IntervalSet {
  std::map<T, T> seg;  // l -> r. No two intervals overlap or touch.
  T total;             // the number of the integers

public:
  IntervalSet() : total(0) {}

  // Adds the integers l, .., r - 1.
  void insert(T l, T r) {
    if (l < r) {
      auto it = seg.upper_bound(l);
      if (it != seg.begin()) {
        --it;
        if (it->second < l) {
          ++it;
        }
      }
      T a = l, b = r;
      while (it != seg.end() && it->first <= r) {
        a = std::min(a, it->first);
        b = std::max(b, it->second);
        total -= it->second - it->first;
        it = seg.erase(it);
      }
      seg[a] = b;
      total += b - a;
    }
  }

  // Removes the integers l, .., r - 1.
  void erase(T l, T r) {
    if (l < r) {
      auto it = seg.upper_bound(l);
      if (it != seg.begin()) {
        --it;
        if (it->second <= l) {
          ++it;
        }
      }
      T a = l, b = r;
      while (it != seg.end() && it->first < r) {
        a = std::min(a, it->first);
        b = std::max(b, it->second);
        total -= it->second - it->first;
        it = seg.erase(it);
      }
      if (a < l) {
        seg[a] = l;
        total += l - a;
      }
      if (r < b) {
        seg[r] = b;
        total += b - r;
      }
    }
  }

  // The interval [l, r) that contains x, or [x, x) when x is not in the set.
  std::pair<T, T> covering(T x) {
    auto it = seg.upper_bound(x);
    if (it == seg.begin()) {
      return {x, x};
    }
    --it;
    if (it->second <= x) {
      return {x, x};
    }
    return {it->first, it->second};
  }

  bool contains(T x) {
    auto it = seg.upper_bound(x);
    if (it == seg.begin()) {
      return false;
    }
    --it;
    return x < it->second;
  }

  // The least integer >= x that is not in the set.
  T mex(T x) { return covering(x).second; }

  // The number of the integers in the set.
  T size() { return total; }
};

}  // namespace cp
