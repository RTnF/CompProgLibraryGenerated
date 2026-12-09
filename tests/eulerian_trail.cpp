#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/graph/eulerian_trail.hpp"
#include <cassert>
#include <numeric>
#include <random>
#include <utility>
#include <vector>

using Edges = std::vector<std::pair<int, int>>;

// Whether the unused edges can be walked from v, by exhaustive search.
bool brute(const Edges &es, std::vector<bool> &used, int v, int left, bool directed) {
  if (left == 0) return true;
  for (size_t i = 0; i < es.size(); i++) {
    if (used[i]) continue;
    auto [a, b] = es[i];
    for (int dir = 0; dir < (directed ? 1 : 2); dir++, std::swap(a, b)) {
      if (a != v) continue;
      used[i] = true;
      bool ok = brute(es, used, b, left - 1, directed);
      used[i] = false;
      if (ok) return true;
    }
  }
  return false;
}
bool exists(int n, const Edges &es, bool directed) {
  std::vector<bool> used(es.size());
  for (int v = 0; v < n; v++)
    if (brute(es, used, v, es.size(), directed)) return true;
  return false;
}
// 1: a trail was found (and it is correct), 0: none.
int check(int n, const Edges &es, bool directed) {
  auto [vs, ids] = directed ? cp::eulerian_trail_directed(n, es) : cp::eulerian_trail_undirected(n, es);
  if (vs.empty()) {
    assert(ids.empty());
    return 0;
  }
  assert(ids.size() == es.size() && vs.size() == es.size() + 1);
  std::vector<bool> used(es.size());
  for (int v : vs) assert(0 <= v && v < n);
  for (size_t j = 0; j < ids.size(); j++) {
    auto [a, b] = es.at(ids[j]);
    assert(!used[ids[j]]);
    used[ids[j]] = true;
    assert((a == vs[j] && b == vs[j + 1]) || (!directed && b == vs[j] && a == vs[j + 1]));
  }
  return 1;
}

int main() {
  std::mt19937 rng(20261210);
  int cnt[2][2] = {};
  for (int it = 0; it < 40000; it++) {
    int n = rng() % 6, m = n == 0 ? 0 : rng() % 8;
    Edges es(m);
    for (auto &[a, b] : es) a = rng() % n, b = rng() % n;
    if (m > 0 && rng() % 2) {  // edges of a random walk
      int v = rng() % n;
      for (auto &[a, b] : es) a = v, v = b = rng() % n;
      for (auto &[a, b] : es)
        if (rng() % 16 == 0) std::swap(a, b);
      std::shuffle(es.begin(), es.end(), rng);
    }
    for (int directed = 0; directed < 2; directed++) {
      int f = check(n, es, directed);
      assert(f == (int)exists(n, es, directed));
      cnt[directed][f]++;
    }
  }
  for (auto &row : cnt)
    for (int x : row) assert(x > 1000);

  // large: random closed walks, and the same with one isolated loop
  int n = 1 << 17, m = 1 << 19;
  Edges es(m);
  int v = 0;
  for (auto &[a, b] : es) a = v, v = b = rng() % (n - 1);
  es.back().second = 0;
  std::shuffle(es.begin(), es.end(), rng);
  assert(check(n, es, true) && check(n, es, false));
  es.push_back({n - 1, n - 1});
  assert(!check(n, es, true) && !check(n, es, false));
}
