#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/modint/modint.hpp"
#include "../library/segment_tree/fenwick_tree_2d.hpp"
#include <cassert>
#include <random>
#include <vector>

// Oracle: the sum over the rectangle by the definition.
template <class T> void check(std::mt19937_64 &rng, int h, int w, bool from_table) {
    std::vector<std::vector<T>> a(h, std::vector<T>(w, T(0)));
    if (from_table)
        for (auto &row : a)
            for (auto &x : row) x = T((int)(rng() % 2001) - 1000);
    cp::FenwickTree2D<T> t = from_table ? cp::FenwickTree2D<T>(a) : cp::FenwickTree2D<T>(h, w);
    for (int it = 0; it < 60; it++) {
        if (h > 0 && w > 0 && rng() % 2) {
            int i = rng() % h, j = rng() % w;
            T x((int)(rng() % 2001) - 1000);
            t.add(i, j, x);
            a[i][j] = a[i][j] + x;
        }
        int i1 = rng() % (h + 1), i2 = i1 + rng() % (h + 1 - i1);
        int j1 = rng() % (w + 1), j2 = j1 + rng() % (w + 1 - j1);
        T e(0), p(0);
        for (int i = 0; i < i2; i++)
            for (int j = 0; j < j2; j++) {
                p = p + a[i][j];
                if (i >= i1 && j >= j1) e = e + a[i][j];
            }
        assert(t.sum(i1, j1, i2, j2) == e);
        assert(t.sum(i2, j2) == p);
    }
}

int main() {
    std::mt19937_64 rng(20261210);
    for (int h = 0; h <= 9; h++)
        for (int w = 0; w <= 9; w++)
            for (int from = 0; from < 2; from++) {
                check<long long>(rng, h, w, from);
                check<int>(rng, h, w, from);
                check<cp::ModInt<998244353u>>(rng, h, w, from);
            }
    check<long long>(rng, 100, 63, true);
    check<long long>(rng, 64, 130, false);
}
