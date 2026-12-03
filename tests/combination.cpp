#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/modint/modint.hpp"
#include "../library/modint/combination.hpp"
#include <cassert>
#include <vector>

// Independent oracle: Pascal's triangle modulo p.
int main() {
    using M = cp::ModInt<998244353u>;
    const int n = 300;
    cp::Combination<M> comb(n);
    std::vector<std::vector<M>> pascal(n + 1, std::vector<M>(n + 1, M(0)));
    for (int i = 0; i <= n; ++i) {
        pascal[i][0] = M(1);
        for (int j = 1; j <= i; ++j) pascal[i][j] = pascal[i - 1][j - 1] + (j <= i - 1 ? pascal[i - 1][j] : M(0));
    }
    M f(1);
    for (int i = 0; i <= n; ++i) {
        if (i > 0) f *= M(i);
        assert(comb.fact(i) == f);
        assert(comb.fact(i) * comb.inv_fact(i) == M(1));
    }
    for (int a = -2; a <= n; ++a)
        for (int b = -2; b <= n + 2; ++b) {
            const M expected = (a >= 0 && b >= 0 && b <= a) ? pascal[a][b] : M(0);
            assert(comb.C(a, b) == expected);
            M perm(0);
            if (a >= 0 && b >= 0 && b <= a) {
                perm = M(1);
                for (int t = 0; t < b; ++t) perm *= M(a - t);
            }
            assert(comb.P(a, b) == perm);
        }
    // H(n, k) = C(n + k - 1, k), H(0, 0) = 1.
    assert(comb.H(0, 0) == M(1));
    assert(comb.H(0, 3) == M(0));
    assert(comb.H(3, 2) == M(6));
    for (int a = 1; a <= 100; ++a)
        for (int b = 0; a + b - 1 <= n; ++b) assert(comb.H(a, b) == pascal[a + b - 1][b]);
    // A small prime modulus larger than N.
    using M7 = cp::ModInt<1000003u>;
    cp::Combination<M7> c7(1000);
    assert(c7.C(1000, 500) == c7.fact(1000) * c7.inv_fact(500) * c7.inv_fact(500));
    return 0;
}
