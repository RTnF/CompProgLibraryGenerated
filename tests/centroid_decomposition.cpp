#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/tree/centroid_decomposition.hpp"
#include <algorithm>
#include <cassert>
#include <random>
// Checks every property of the result on the tree with parent array pa (pa[0] = -1).
void check(int n, const std::vector<int> &pa, std::mt19937_64 &rng) {
  std::vector<std::pair<int, int>> edges;
  for (int v = 1; v < n; v++) edges.push_back(rng() % 2 ? std::make_pair(v, pa[v]) : std::make_pair(pa[v], v));
  std::shuffle(edges.begin(), edges.end(), rng);
  auto [par, dep] = cp::centroid_decomposition(n, edges);
  assert((int)par.size() == n && (int)dep.size() == n);
  int roots = 0, lg = 0;
  while ((2 << lg) <= n) lg++;
  // below[c][x]: x is below c in the centroid tree.
  std::vector<std::vector<char>> below(n, std::vector<char>(n, 0));
  for (int x = 0; x < n; x++) {
    int v = x, steps = 0;
    while (v != -1) { below[v][x] = 1; v = par[v]; assert(++steps <= n); }
  }
  std::vector<int> size(n, 0);
  for (int c = 0; c < n; c++)
    for (int x = 0; x < n; x++) size[c] += below[c][x];
  for (int c = 0; c < n; c++) {
    if (par[c] == -1) { roots++; assert(dep[c] == 0); }
    else { assert(dep[c] == dep[par[c]] + 1); assert(2 * size[c] <= size[par[c]]); }
    assert(0 <= dep[c] && dep[c] <= lg);
    // connected: exactly one vertex of the part has its tree parent outside the part.
    int tops = 0;
    for (int x = 0; x < n; x++)
      if (below[c][x] && (x == 0 || !below[c][pa[x]])) tops++;
    assert(tops == 1);
  }
  assert(roots == 1);
  for (int v = 1; v < n; v++) assert(below[v][pa[v]] || below[pa[v]][v]);
}
int main() {
  std::mt19937_64 rng(20261209);
  for (int it = 0; it < 3000; it++) {
    int n = 1 + rng() % (it < 2000 ? 12 : 80);
    std::vector<int> pa(n, -1);
    int mode = rng() % 3;
    for (int v = 1; v < n; v++) pa[v] = mode == 0 ? v - 1 : mode == 1 ? (int)(rng() % v) : (int)(rng() % std::min(v, 3));
    check(n, pa, rng);
  }
  // large inputs: a path, a star, a random tree; only the depth bound and the shape are checked.
  for (int mode = 0; mode < 3; mode++) {
    int n = 200000;
    std::vector<std::pair<int, int>> edges;
    for (int v = 1; v < n; v++) edges.push_back({mode == 0 ? v - 1 : mode == 1 ? 0 : (int)(rng() % v), v});
    auto [par, dep] = cp::centroid_decomposition(n, edges);
    int roots = 0;
    for (int v = 0; v < n; v++) { roots += par[v] == -1; assert(dep[v] <= 17); }
    assert(roots == 1);
  }
  return 0;
}
