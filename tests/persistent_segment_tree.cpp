#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/algebraic_structure/monoid.hpp"
#include "../library/segment_tree/persistent_segment_tree.hpp"
#include <cassert>
#include <random>
#include <string>
#include <vector>

// PersistentSegmentTree<M> against a list of all the versions, each a plain array.
template <class M, class Gen, class Eq> void run(std::mt19937 &rng, Gen value, Eq eq) {
  for (int round = 0; round < 200; round++) {
    int n = rng() % 20;
    std::vector<M> v(n, M::e());
    if (round % 3 != 0)
      for (auto &x : v) x = value();
    auto st = round % 3 == 0 ? cp::PersistentSegmentTree<M>(n) : cp::PersistentSegmentTree<M>(v);
    std::vector<std::vector<M>> all{v};
    for (int q = 0; q < 150; q++) {
      assert(st.versions() == (int)all.size());
      int k = rng() % all.size();
      int t = rng() % 3;
      if (t == 0 && n > 0) {
        int i = rng() % n;
        M x = value();
        auto w = all[k];
        w[i] = x;
        assert(st.set(k, i, x) == (int)all.size());
        all.push_back(w);
      } else if (t == 1 && n > 0) {
        int i = rng() % n;
        assert(eq(st.get(k, i), all[k][i]));
      } else {
        int l = rng() % (n + 1), r = l + rng() % (n - l + 1);
        M x = M::e();
        for (int i = l; i < r; i++) x = op(x, all[k][i]);
        assert(eq(st.product(k, l, r), x));
      }
    }
  }
}

// A monoid that is not commutative.
struct Str {
  std::string s;
  static Str e() { return {}; }
};
Str op(const Str &a, const Str &b) { return {a.s + b.s}; }

int main() {
  std::mt19937 rng(20261210);
  using Max = cp::MonoidMax<long long>;
  using Mul = cp::MonoidMul<long long>;
  auto eq = [](auto a, auto b) { return a.x == b.x; };
  run<Max>(rng, [&] { return Max((long long)(rng() % 100) - 50); }, eq);
  run<Mul>(rng, [&] { return Mul((long long)(rng() % 3) - 1); }, eq);
  run<Str>(rng, [&] { return Str{std::string(1, char('a' + rng() % 26))}; }, [](auto a, auto b) { return a.s == b.s; });
  {
    int n = 200000;
    cp::PersistentSegmentTree<Max> st(n);
    for (int i = 0; i < n; i++) assert(st.set(i, i, Max(i)) == i + 1);
    for (int i = 1; i <= n; i += 97) {
      assert(st.product(i, 0, n).x == i - 1);
      assert(st.product(i, i - 1, n).x == i - 1);
      if (i < n) assert(st.product(i, i, n).x == Max::e().x);
    }
  }
}
