#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/number/xor_basis.hpp"
template <int B> void run(int iters, unsigned seed, unsigned long long mask, int maxn) {
    std::mt19937_64 rng(seed);
    for (int it = 0; it < iters; it++) {
        cp::XorBasis<B> xb;
        std::set<unsigned long long> span{0};
        for (int q = 0; q < 12; q++) {
            unsigned long long x = rng() & mask;
            if (rng() % 2) x &= (unsigned long long)maxn;
            int op = rng() % 3;
            if (op == 0) {
                bool in = span.count(x);
                assert(xb.insert(x) == !in);
                if (!in) { std::set<unsigned long long> ns = span; for (auto v : span) ns.insert(v ^ x); span = ns; }
            } else if (op == 1) {
                assert(xb.contains(x) == (bool)span.count(x));
            } else {
                unsigned long long best = 0; for (auto v : span) best = std::max(best, x ^ v);
                assert(xb.max_xor(x) == best);
            }
            assert((1ULL << xb.rank()) == span.size() || xb.rank() >= 63);
        }
    }
}
int main() {
    run<8>(3000, 1, 255, 15);
    run<64>(1000, 2, ~0ULL, 63);
    run<1>(300, 3, 1, 1);
    puts("PASS");
}
