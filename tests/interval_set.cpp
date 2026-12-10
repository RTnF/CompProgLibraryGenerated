#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/interval/interval_set.hpp"
#include <cassert>
#include <random>
#include <set>

// IntervalSet against a std::set of the integers.
template <class T> void run(std::mt19937 &rng, int rounds) {
  for (int round = 0; round < rounds; round++) {
    cp::IntervalSet<T> s;
    std::set<T> t;
    int w = 1 + rng() % 40;
    for (int q = 0; q < 100; q++) {
      T l = (int)(rng() % (2 * w + 1)) - w, r = l + (int)(rng() % 8);
      int k = rng() % 3;
      if (k != 0) {
        s.insert(l, r);
        for (T x = l; x < r; x++) t.insert(x);
      } else {
        s.erase(l, r);
        for (T x = l; x < r; x++) t.erase(x);
      }
      assert(s.size() == (T)t.size());
      for (int x = -w - 2; x < w + 12; x++) {
        assert(s.contains(x) == (t.count(x) > 0));
        T a = x, b = x;
        if (t.count(x)) {
          while (t.count(a - 1)) a--;
          while (t.count(b)) b++;
        }
        assert(s.covering(x) == std::make_pair(a, b));
        assert(s.mex(x) == b);
      }
    }
  }
}

int main() {
  std::mt19937 rng(20261210);
  run<int>(rng, 60);
  run<long long>(rng, 60);
  {
    cp::IntervalSet s;
    for (int i = 0; i < 200000; i++) s.insert(3LL * i, 3LL * i + 1);
    assert(s.size() == 200000);
    s.insert(0, 600000);
    assert(s.size() == 600000 && s.mex(0) == 600000);
    s.erase(1000000000000LL, 2000000000000LL);
    s.insert(5, 5);
    s.erase(5, 5);
    assert(s.size() == 600000);
  }
}
