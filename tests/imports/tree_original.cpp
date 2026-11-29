// The original Tree (experiments/library/cpp/tree/tree.hpp, compiled with -I experiments/library/cpp) and the
// public class give the same results (tests/test_tree_original.py).
#include "template/small_template.hpp"
#include "library/tree/tree.hpp"
#include <cassert>
#include <random>
#include <sstream>
#include <string>
namespace orig {
#include "array/doubling.hpp"
#include "graph/edge.hpp"
#include "tree/tree.hpp"
} // namespace orig

namespace {
struct RandomTree {
  int n, root;
  std::vector<int> par, from, to;
  std::vector<long long> cost;
};

RandomTree random_tree(std::mt19937 &rng, int n, long long max_cost) {
  RandomTree t;
  t.n = n;
  std::vector<int> perm(n);
  std::iota(perm.begin(), perm.end(), 0);
  std::shuffle(perm.begin(), perm.end(), rng);
  t.root = perm[0];
  t.par.assign(n, 0);
  t.par[t.root] = t.root;
  for (int i = 1; i < n; ++i) {
    int p = perm[rng() % i];
    t.par[perm[i]] = p;
    if (rng() % 2) {
      t.from.push_back(p), t.to.push_back(perm[i]);
    } else {
      t.from.push_back(perm[i]), t.to.push_back(p);
    }
    t.cost.push_back((long long)(rng() % (max_cost + 1)));
  }
  return t;
}

// The original and the public class give the same results (the original stores cost_depth_ as int, so the costs
// stay small, and its build_ancestor fails on one vertex, so n >= 2 there).
void test_original() {
  std::mt19937 rng(7);
  for (int iter = 0; iter < 1500; ++iter) {
    int n = rng() % 9 + 2;
    RandomTree t = random_tree(rng, n, 50);
    int r = rng() % n;
    orig::Tree<long long> A(r, t.from, t.to, t.cost);
    cp::Tree<long long> B(r, t.from, t.to, t.cost);
    assert(A.diameter() == B.diameter());
    assert(A.height() == B.height());
    A.build_ancestor();
    B.build_ancestor();
    for (int u = 0; u < n; ++u) {
      assert(A.depth(u) == B.depth(u) && A.cost_depth(u) == B.cost_depth(u));
      for (int i = 0; i < n; ++i) assert(A.ancestor(u, i) == B.ancestor(u, i));
      for (int v = 0; v < n; ++v) {
        assert(A.path(u, v) == B.path(u, v));
        assert(A.lowest_common_ancestor(u, v) == B.lowest_common_ancestor(u, v));
        assert(A.distance(u, v) == B.distance(u, v));
      }
    }
    auto op = [](std::string a, std::string b) { return a + b; };
    auto su = [](std::string a) { return "(" + a + ")"; };
    assert(A.full_tree_dp(std::string(), op, su) == B.full_tree_dp(std::string(), op, su));
    std::ostringstream oa, ob;
    oa << A;
    ob << B;
    std::string sa = oa.str(), sb = ob.str();
    // the edge ids differ (separate counters); compare the lines without the id
    auto strip = [](const std::string &s) {
      std::istringstream in(s);
      std::string line, out;
      while (std::getline(in, line)) out += line.substr(line.find(':') == std::string::npos ? 0 : line.find(':')) + "\n";
      return out;
    };
    assert(strip(sa) == strip(sb));
  }
}

} // namespace

int main() {
  test_original();
  return 0;
}
