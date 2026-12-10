#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/graph/biconnected_components.hpp"
#include <cassert>
#include <functional>
#include <random>
#include <set>
using namespace std;

int main() {
  mt19937 rng(20261210);
  for (int t = 0; t < 4000; t++) {
    int n = rng() % 6 + 1, m = rng() % 9;
    vector<pair<int, int>> e(m);
    for (auto &[a, b] : e) a = rng() % n, b = rng() % n;
    // by the definition: connected whichever edge is removed
    vector<vector<char>> same(n, vector<char>(n, 1));
    for (int d = 0; d <= m; d++) {
      vector<int> c(n);
      for (int v = 0; v < n; v++) c[v] = v;
      for (int r = 0; r < n; r++)
        for (int i = 0; i < m; i++)
          if (i != d) c[e[i].first] = c[e[i].second] = min(c[e[i].first], c[e[i].second]);
      for (int u = 0; u < n; u++)
        for (int v = 0; v < n; v++)
          if (c[u] != c[v]) same[u][v] = 0;
    }
    auto comp = cp::two_edge_components(n, e);
    assert(int(comp.size()) == n);
    int mx = -1;
    for (int c : comp) mx = max(mx, c);
    set<int> ids(comp.begin(), comp.end());
    assert(int(ids.size()) == mx + 1 && *ids.begin() == 0);
    for (int u = 0; u < n; u++)
      for (int v = 0; v < n; v++) assert((comp[u] == comp[v]) == bool(same[u][v]));
    // by the definition: edges on a common simple cycle
    vector<vector<char>> cyc(m, vector<char>(m));
    for (int s = 0; s < n; s++) {
      vector<char> seen(n);
      vector<int> es;
      function<void(int)> go = [&](int v) {
        for (int i = 0; i < m; i++) {
          if (e[i].first != v && e[i].second != v) continue;
          if (find(es.begin(), es.end(), i) != es.end()) continue;
          int w = e[i].first + e[i].second - v;
          if (seen[w]) continue;
          es.push_back(i);
          if (w == s) {
            for (int x : es)
              for (int y : es) cyc[x][y] = 1;
          } else {
            seen[w] = 1;
            go(w);
            seen[w] = 0;
          }
          es.pop_back();
        }
      };
      go(s);
    }
    vector<int> id(m, -1);
    auto r = cp::biconnected_components(n, e);
    for (int k = 0; k < int(r.size()); k++) {
      assert(!r[k].empty() && is_sorted(r[k].begin(), r[k].end()));
      for (int x : r[k]) assert(id[x] == -1), id[x] = k;
    }
    for (int x = 0; x < m; x++) {
      assert(id[x] >= 0);
      for (int y = 0; y < m; y++)
        if (x != y) assert((id[x] == id[y]) == bool(cyc[x][y]));
    }
  }
  assert(cp::two_edge_components(0, {}).empty());
  assert(cp::biconnected_components(0, {}).empty());
  {
    // a long path and a long cycle: no recursion
    int n = 200000;
    vector<pair<int, int>> e;
    for (int i = 0; i + 1 < n; i++) e.push_back({i, i + 1});
    assert(int(cp::biconnected_components(n, e).size()) == n - 1);
    e.push_back({n - 1, 0});
    assert(cp::biconnected_components(n, e).size() == 1);
    auto c = cp::two_edge_components(n, e);
    assert(*max_element(c.begin(), c.end()) == 0);
  }
}
