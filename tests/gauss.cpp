#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/modint/modint.hpp"
#include "../library/number/gauss.hpp"
using mint = cp::ModInt<7>;
// brute force over GF(7)
mint bdet(std::vector<std::vector<mint>> a) {
    int n = a.size(); if (n == 0) return 1;
    std::vector<int> p(n); std::iota(p.begin(), p.end(), 0); mint s = 0;
    do { int inv = 0; for (int i = 0; i < n; i++) for (int j = i + 1; j < n; j++) inv += p[i] > p[j];
         mint t = inv % 2 ? mint(-1) : mint(1); for (int i = 0; i < n; i++) t *= a[i][p[i]]; s += t; } while (std::next_permutation(p.begin(), p.end()));
    return s;
}
int main() {
    std::mt19937 rng(3);
    for (int it = 0; it < 3000; it++) {
        int n = rng() % 5, m = rng() % 5;
        int z = rng() % 7 + 1;
        std::vector<std::vector<mint>> a(n, std::vector<mint>(m)), sq(n, std::vector<mint>(n));
        for (auto &r : a) for (auto &v : r) v = rng() % z == 0 ? mint(rng() % 7) : mint(0);
        for (auto &r : sq) for (auto &v : r) v = rng() % z == 0 ? mint(rng() % 7) : mint(0);
        assert(cp::determinant(sq) == bdet(sq));
        // rank: number of distinct vectors in row space = 7^rank
        int rk = cp::matrix_rank(a);
        std::set<std::vector<int>> span; int tot = 1; for (int i = 0; i < n; i++) tot *= 7;
        for (int code = 0; code < tot; code++) { std::vector<int> v(m, 0); int cc = code;
            for (int i = 0; i < n; i++) { int co = cc % 7; cc /= 7; for (int k = 0; k < m; k++) v[k] = (v[k] + co * (int)a[i][k].get()) % 7; }
            span.insert(v); }
        int p7 = 1; for (int i = 0; i < rk; i++) p7 *= 7; assert((int)span.size() == p7);
        std::vector<mint> b(n); for (auto &v : b) v = rng() % 7;
        auto x = cp::linear_solve(a, b);
        // brute force solvability
        bool solv = false; int tm = 1; for (int k = 0; k < m; k++) tm *= 7;
        for (int code = 0; code < tm && !solv; code++) { std::vector<mint> y(m); int cc = code; for (int k = 0; k < m; k++) { y[k] = cc % 7; cc /= 7; }
            bool ok = true; for (int i = 0; i < n; i++) { mint s = 0; for (int k = 0; k < m; k++) s += a[i][k] * y[k]; ok &= s == b[i]; } solv |= ok; }
        if (m > 0 && n > 0) {
            assert(solv == !x.empty());
            if (!x.empty()) { assert((int)x.size() == m); for (int i = 0; i < n; i++) { mint s = 0; for (int k = 0; k < m; k++) s += a[i][k] * x[k]; assert(s == b[i]); } }
        }
    }
    puts("PASS");
}
