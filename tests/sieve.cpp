#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/number_theory/sieve.hpp"
#include <cassert>
#include <utility>
#include <vector>

// Independent oracle: trial division.
static bool prime_oracle(int x) {
    if (x < 2) return false;
    for (int d = 2; (long long)d * d <= x; ++d)
        if (x % d == 0) return false;
    return true;
}

static std::vector<std::pair<int, int>> factor_oracle(int x) {
    std::vector<std::pair<int, int>> r;
    for (int d = 2; (long long)d * d <= x; ++d) {
        int e = 0;
        while (x % d == 0) {
            x /= d;
            ++e;
        }
        if (e > 0) r.emplace_back(d, e);
    }
    if (x > 1) r.emplace_back(x, 1);
    return r;
}

int main() {
    // Every table size up to 300, every query.
    for (int n = 0; n <= 300; ++n) {
        cp::Sieve s(n);
        assert(s.size() == n);
        std::vector<int> primes;
        for (int x = 0; x <= n; ++x) {
            assert(s.is_prime(x) == prime_oracle(x));
            if (prime_oracle(x)) primes.push_back(x);
        }
        assert(s.primes() == primes);
        for (int x = 2; x <= n; ++x) assert(s.spf(x) == factor_oracle(x)[0].first);
        for (int x = 1; x <= n; ++x) assert(s.factorize(x) == factor_oracle(x));
    }
    // A large table: prime count below 10^6 and factorizations of sampled values.
    cp::Sieve s(1000000);
    assert(s.primes().size() == 78498);
    for (int x = 1; x <= 1000000; x += 997) assert(s.factorize(x) == factor_oracle(x));
    assert(s.factorize(999983) == (std::vector<std::pair<int, int>>{{999983, 1}}));
    assert(s.factorize(1 << 19) == (std::vector<std::pair<int, int>>{{2, 19}}));
    return 0;
}
