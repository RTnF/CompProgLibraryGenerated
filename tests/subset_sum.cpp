#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/fps/subset_sum.hpp"
#include <cassert>
#include <random>
#include <vector>

using mint = cp::ModInt<998244353>;

// Oracle: the O(|w| s) table.
std::vector<mint> naive(const std::vector<int> &w, int s) {
    std::vector<mint> d(s + 1);
    d[0] = mint(1);
    for (int x : w)
        for (int t = s; t >= x; t--) d[t] = d[t] + d[t - x];
    return d;
}

int main() {
    std::mt19937 rng(20261213);
    assert((cp::subset_sum<mint>({}, 0) == std::vector<mint>{mint(1)}));
    assert((cp::subset_sum<mint>({1, 2, 2, 5}, 5) ==
            std::vector<mint>{mint(1), mint(1), mint(2), mint(2), mint(1), mint(2)}));
    assert((cp::subset_sum<mint>({1, 2147483647}, 1) == std::vector<mint>{mint(1), mint(1)}));
    for (int it = 0; it < 400; it++) {
        int n = rng() % 12, s = rng() % 40, hi = 1 + rng() % 45;
        std::vector<int> w(n);
        for (int &x : w) x = 1 + rng() % hi;
        assert(cp::subset_sum<mint>(w, s) == naive(w, s));
    }
    for (int s : {126, 127, 128, 1000}) {
        std::vector<int> w(300);
        for (int &x : w) x = 1 + rng() % (s + 10);
        assert(cp::subset_sum<mint>(w, s) == naive(w, s));
    }
    // Equal weights: binomial coefficients, more copies than the modulus would allow naively.
    {
        std::vector<int> w(200000, 1);
        auto r = cp::subset_sum<mint>(w, 50000);
        mint b(1);
        for (int t = 0; t <= 50000; t++) {
            assert(r[t] == b);
            b = b * mint(200000 - t) * mint(t + 1).inv();
        }
    }
}
