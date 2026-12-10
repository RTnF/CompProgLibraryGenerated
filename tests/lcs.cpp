#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/array/lcs.hpp"
#include <cassert>
#include <queue>
#include <map>
#include <random>
#include <string>
#include <vector>

template <class T> bool is_sub(const std::vector<T> &s, const std::vector<T> &a) {
  std::size_t k = 0;
  for (auto &x : a)
    if (k < s.size() && s[k] == x) k++;
  return k == s.size();
}
// The longest common subsequence length over all subsets of a.
template <class T> int brute_lcs(const std::vector<T> &a, const std::vector<T> &b) {
  int best = 0, n = a.size();
  for (int s = 0; s < (1 << n); s++) {
    std::vector<T> c;
    for (int i = 0; i < n; i++)
      if (s >> i & 1) c.push_back(a[i]);
    if ((int)c.size() > best && is_sub(c, b)) best = c.size();
  }
  return best;
}
// Breadth-first search over the strings of at most max_len letters below k.
std::map<std::vector<int>, int> bfs(const std::vector<int> &a, int k, int max_len) {
  std::map<std::vector<int>, int> d;
  std::queue<std::vector<int>> q;
  d[a] = 0;
  q.push(a);
  while (!q.empty()) {
    auto v = q.front();
    q.pop();
    auto go = [&](std::vector<int> w) {
      if ((int)w.size() <= max_len && !d.count(w)) {
        d[w] = d[v] + 1;
        q.push(w);
      }
    };
    for (int i = 0; i <= (int)v.size(); i++) {
      for (int c = 0; c < k; c++) {
        auto w = v;
        w.insert(w.begin() + i, c);
        go(w);
      }
      if (i < (int)v.size()) {
        auto w = v;
        w.erase(w.begin() + i);
        go(w);
        for (int c = 0; c < k; c++) {
          w = v;
          w[i] = c;
          go(w);
        }
      }
    }
  }
  return d;
}
int main() {
  std::mt19937 rng(20261210);
  for (int it = 0; it < 2000; it++) {
    int k = 1 + rng() % 4;
    std::vector<int> a(rng() % 11), b(rng() % 11);
    for (auto &x : a) x = rng() % k;
    for (auto &x : b) x = rng() % k;
    auto r = cp::lcs(a, b);
    assert(is_sub(r, a) && is_sub(r, b) && (int)r.size() == brute_lcs(a, b));
  }
  for (int it = 0; it < 30; it++) {
    std::vector<int> a(rng() % 5);
    for (auto &x : a) x = rng() % 2;
    for (auto &[b, d] : bfs(a, 2, 5)) assert(cp::edit_distance(a, b) == d);
  }
  auto vec = [](const std::string &s) { return std::vector<char>(s.begin(), s.end()); };
  assert(cp::edit_distance(vec("kitten"), vec("sitting")) == 3);
  assert(cp::lcs(vec("axyb"), vec("abyxb")).size() == 3);
  std::vector<std::string> p = {"a", "b", "c"}, q = {"b", "c", "d"};
  assert((cp::lcs(p, q) == std::vector<std::string>{"b", "c"}));
  {
    int n = 3000;
    std::vector<long long> a(n), b(n);
    for (int i = 0; i < n; i++) a[i] = i, b[i] = i + 1000;
    auto r = cp::lcs(a, b);
    assert((int)r.size() == 2000 && r[0] == 1000);
    assert(cp::edit_distance(a, b) == 2000);
  }
  return 0;
}
