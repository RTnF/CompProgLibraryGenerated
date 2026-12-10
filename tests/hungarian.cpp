#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/graph/hungarian.hpp"
#include <algorithm>
#include <cassert>
#include <numeric>
#include <random>
#include <vector>

// hungarian against all the assignments.
template <class T> void run(std::mt19937 &rng, int rounds, int lo, int hi) {
  for (int round = 0; round < rounds; round++) {
    int n = rng() % 6, m = n == 0 ? 0 : n + rng() % 3;
    std::vector<std::vector<T>> a(n, std::vector<T>(m));
    for (auto &r : a)
      for (auto &x : r) x = lo + (int)(rng() % (hi - lo + 1));
    auto [cost, to] = cp::hungarian(a);
    assert((int)to.size() == n);
    std::vector<int> seen(m);
    T sum = 0;
    for (int i = 0; i < n; i++) {
      assert(0 <= to[i] && to[i] < m && !seen[to[i]]);
      seen[to[i]] = 1;
      sum += a[i][to[i]];
    }
    assert(sum == cost);
    std::vector<int> p(m);
    std::iota(p.begin(), p.end(), 0);
    do {
      T s = 0;
      for (int i = 0; i < n; i++) s += a[i][p[i]];
      assert(cost <= s);
    } while (std::next_permutation(p.begin(), p.end()));
  }
}

int main() {
  std::mt19937 rng(20261210);
  run<int>(rng, 600, -10, 10);
  run<int>(rng, 600, 0, 2);
  run<long long>(rng, 600, -1000000000, 1000000000);
  {
    // The largest costs that the documented range allows for int: 8 * max|a| < 2^31.
    run<int>(rng, 600, -268435455, 268435455);
    run<int>(rng, 300, 268435454, 268435455);
    run<int>(rng, 300, -268435455, -268435454);
  }
  {
    int n = 300, m = 400;
    std::vector<std::vector<long long>> a(n, std::vector<long long>(m));
    for (int i = 0; i < n; i++)
      for (int j = 0; j < m; j++) a[i][j] = (long long)(i + 1) * (j + 1);
    auto [cost, to] = cp::hungarian(a);
    long long s = 0;
    for (int i = 0; i < n; i++) s += (long long)(i + 1) * (n - i);
    assert(cost == s);
  }
}
