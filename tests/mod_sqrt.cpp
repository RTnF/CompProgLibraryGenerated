#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/number_theory/mod_sqrt.hpp"
#include <cassert>
#include <random>
#include <vector>

void check(long long a, long long p, bool exists) {
    auto r = cp::mod_sqrt(a, p);
    assert(r.has_value() == exists);
    if (r) {
        assert(0 <= *r && *r < p);
        assert((*r * *r - a) % p == 0);
    }
}

int main() {
    // Oracle: all the residues.
    for (int p = 2; p < 800; p++) {
        bool prime = true;
        for (int d = 2; d * d <= p; d++)
            if (p % d == 0) prime = false;
        if (!prime) continue;
        std::vector<char> square(p, 0);
        for (int x = 0; x < p; x++) square[x * x % p] = 1;
        for (int a = -p; a < 2 * p; a++) check(a, p, square[(a + p) % p]);
    }
    // Large primes: p - 1 = 2 * odd, and p - 1 with a large power of 2. A nonresidue times a square is no square.
    std::mt19937_64 rng(20261210);
    std::vector<std::pair<long long, long long>> primes = {
        {998244353, 3}, {1000000007, 5}, {2013265921, 31}, {469762049, 3}, {2147483647, 3}, {1000000009, 13}};
    for (auto [p, g] : primes)
        for (int it = 0; it < 300; it++) {
            long long x = rng() % (p - 1) + 1, s = x * x % p;
            check(s, p, true);
            check(s - p, p, true);
            check(s * g % p, p, false);
        }
    check(0, 998244353, true);
    assert(cp::mod_sqrt(-9223372036854775807LL - 1, 2) == 0);
}
