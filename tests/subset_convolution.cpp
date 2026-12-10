#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/modint/modint.hpp"
#include "../library/fps/subset_convolution.hpp"

// Oracle: the definition, O(3^k).
template <class T> void check(std::mt19937_64 &rng, int k) {
    int n = 1 << k;
    std::vector<T> a(n), b(n);
    for (auto &x : a) x = T((int)(rng() % 2001) - 1000);
    for (auto &x : b) x = T((int)(rng() % 2001) - 1000);
    auto c = cp::subset_convolution(a, b);
    assert((int)c.size() == n);
    for (int s = 0; s < n; s++) {
        T e(0);
        for (int u = s;; u = (u - 1) & s) {
            e = e + a[u] * b[s ^ u];
            if (u == 0) break;
        }
        assert(c[s] == e);
    }
}

int main() {
    std::mt19937_64 rng(20261210);
    for (int k = 0; k <= 8; k++)
        for (int it = 0; it < 10; it++) {
            check<long long>(rng, k);
            check<cp::ModInt<998244353u>>(rng, k);
            check<cp::ModInt<2u>>(rng, k);
        }
    check<cp::ModInt<998244353u>>(rng, 12);
}
