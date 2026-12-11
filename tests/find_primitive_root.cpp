#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/number_theory/find_primitive_root.hpp"
#include <cassert>
#include <cstdint>
#include <vector>

// The order of g is p - 1.
bool oracle(std::uint64_t g, std::uint64_t p) {
    std::uint64_t x = g % p, k = 1;
    while (x != 1) x = x * g % p, k++;
    return k == p - 1;
}

int main() {
    for (std::uint64_t p = 2; p < 2000; p++) {
        bool prime = true;
        for (std::uint64_t d = 2; d * d <= p; d++) prime = prime && p % d != 0;
        if (!prime) continue;
        std::uint64_t g = cp::find_primitive_root(p);
        assert(1 <= g && g < p && oracle(g, p));
        for (std::uint64_t h = 1; h < g; h++) assert(!oracle(h, p));
        std::vector<std::uint64_t> f = cp::factorize(p - 1);
        if (p < 300)
            for (std::uint64_t h = 1; h < p; h++) assert(cp::is_primitive_root(h, p, f) == oracle(h, p));
    }
    assert(cp::find_primitive_root(998244353) == 3);
    assert(cp::find_primitive_root(1000000007) == 5);
    assert(cp::find_primitive_root(1000000009) == 13);
    assert(cp::find_primitive_root(754974721) == 11);
    assert(cp::find_primitive_root(4179340454199820289ull) == 3); // 29 * 2^57 + 1
    assert(cp::find_primitive_root(1945555039024054273ull) == 5); // 27 * 2^56 + 1
    // the greatest prime less than 2^63
    std::uint64_t p = 9223372036854775783ull, g = cp::find_primitive_root(p);
    for (std::uint64_t q : cp::factorize(p - 1)) assert(cp::pow_mod_u128(g, (p - 1) / q, p) != 1);
    assert(cp::pow_mod_u128(g, p - 1, p) == 1);
}
