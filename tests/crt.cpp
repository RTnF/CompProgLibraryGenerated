#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/number_theory/crt.hpp"
#include <cassert>
#include <numeric>
#include <random>
#include <utility>
#include <vector>

// Independent oracle for small moduli: scan x in [0, lcm) for the solutions.
std::pair<long long, long long> oracle(const std::vector<long long> &r, const std::vector<long long> &m) {
    long long l = 1;
    for (long long x : m) l = std::lcm(l, x);
    for (long long x = 0; x < l; ++x) {
        bool ok = true;
        for (size_t i = 0; i < r.size(); ++i) {
            long long d = ((x - r[i]) % m[i] + m[i]) % m[i];
            if (d != 0) ok = false;
        }
        if (ok) return {x, l};
    }
    return {0, 0};
}

int main() {
    assert((cp::crt({}, {}) == std::pair<long long, long long>{0, 1}));
    // Every system of up to 3 congruences with moduli in [1, 6] and residues in [-3, 7].
    for (int n = 1; n <= 3; ++n) {
        std::vector<long long> r(n, -3), m(n, 1);
        for (;;) {
            assert(cp::crt(r, m) == oracle(r, m));
            int i = 0;
            while (i < n) {
                if (++r[i] <= 7) break;
                r[i] = -3;
                if (++m[i] <= 6) break;
                m[i] = 1;
                ++i;
            }
            if (i == n) break;
        }
    }
    // Random systems with moduli up to 12.
    std::mt19937_64 random(20261203);
    for (int t = 0; t < 3000; ++t) {
        int n = 1 + static_cast<int>(random() % 4);
        std::vector<long long> r(n), m(n);
        for (int i = 0; i < n; ++i) {
            m[i] = 1 + static_cast<long long>(random() % 12);
            r[i] = static_cast<long long>(random() % 2001) - 1000;
        }
        assert(cp::crt(r, m) == oracle(r, m));
    }
    // Large coprime moduli (lcm < 2^63): the result satisfies every congruence and the modulus is the product.
    const std::vector<long long> primes = {1000000007LL, 998244353LL, 7LL};
    for (int t = 0; t < 1000; ++t) {
        std::vector<long long> r(3);
        for (auto &x : r) x = static_cast<long long>(random() % 4000000000000000000ULL) - 2000000000000000000LL;
        auto [y, z] = cp::crt(r, primes);
        assert(z == primes[0] * primes[1] * primes[2]);
        assert(0 <= y && y < z);
        for (int i = 0; i < 3; ++i) assert(((y - r[i]) % primes[i] + primes[i]) % primes[i] == 0);
    }
    return 0;
}
