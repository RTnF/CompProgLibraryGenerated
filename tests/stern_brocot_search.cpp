#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/number_theory/stern_brocot_search.hpp"
#include <cassert>
#include <numeric>
#include <random>


int main() {
    std::mt19937_64 rng(20261213);
    for (ll n = 1; n <= 12; n++) { // the condition p / q < u / v or p / q <= u / v against all the fractions
        for (ll u = 0; u <= 2 * n + 1; u++) {
            for (ll v = 1; v <= 2 * n + 1; v++) {
                for (int e = 0; e < 2; e++) {
                    if (u == 0 && e == 0) continue;
                    auto f = [&](ll p, ll q) { return e ? p * v <= u * q : p * v < u * q; };
                    auto [lo, hi] = cp::stern_brocot_search(n, f);
                    ll a = 0, b = 1, c = 1, d = 0;
                    for (ll p = 0; p <= n; p++) {
                        for (ll q = 1; q <= n; q++) {
                            if (std::gcd(p, q) != 1) continue;
                            if (f(p, q)) {
                                if (p * b > a * q) a = p, b = q;
                            } else if (p * d < c * q) {
                                c = p, d = q;
                            }
                        }
                    }
                    assert(lo.first == a && lo.second == b && hi.first == c && hi.second == d);
                }
            }
        }
    }
    const ll big = 1000000000000000000LL;
    for (int it = 0; it < 3000; it++) { // large: the neighbours and the number of the calls
        ll n = it % 3 == 0 ? big : rng() % big + 1;
        ll u = it % 4 == 0 ? rng() % 10 + 1 : rng() % big + 1, v = it % 5 == 0 ? rng() % 10 + 1 : rng() % big + 1;
        int calls = 0;
        auto f = [&](ll p, ll q) {
            calls++;
            assert(0 <= p && p <= n && 1 <= q && q <= n && std::gcd(p, q) == 1);
            return (__int128)p * v <= (__int128)u * q;
        };
        auto [lo, hi] = cp::stern_brocot_search(n, f);
        auto [a, b] = lo;
        auto [c, d] = hi;
        assert(calls <= 5 * (2 * 60 + 3));
        assert((__int128)c * b - (__int128)a * d == 1 && (a + c > n || b + d > n));
        assert((__int128)a * v <= (__int128)u * b && (__int128)c * v > (__int128)u * d);
    }
    { // sqrt(2)
        auto [lo, hi] = cp::stern_brocot_search(1000, [](ll p, ll q) { return p * p <= 2 * q * q; });
        assert(lo.first == 816 && lo.second == 577);
        assert(hi.first * lo.second - lo.first * hi.second == 1);
    }
    { // all and none
        auto [lo, hi] = cp::stern_brocot_search(big, [](ll, ll) { return true; });
        assert(lo.first == big && lo.second == 1 && hi.first == 1 && hi.second == 0);
        auto [lo2, hi2] = cp::stern_brocot_search(big, [](ll p, ll) { return p == 0; });
        assert(lo2.first == 0 && lo2.second == 1 && hi2.first == 1 && hi2.second == big);
    }
}
