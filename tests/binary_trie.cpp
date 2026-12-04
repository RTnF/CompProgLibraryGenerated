#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/set/binary_trie.hpp"
template <int B> void run(int iters, unsigned seed, unsigned long long mask) {
    std::mt19937_64 rng(seed);
    for (int it = 0; it < iters; it++) {
        cp::BinaryTrie<B> t;
        std::multiset<unsigned long long> s;
        for (int q = 0; q < 60; q++) {
            unsigned long long x = rng() & mask;
            if (rng() % 3 == 0) x &= 7;
            int op = rng() % 5;
            if (op == 0) { t.insert(x); s.insert(x); }
            else if (op == 1) { if (s.count(x)) { t.erase(x); s.erase(s.find(x)); } }
            else if (op == 2) { assert(t.count(x) == (int)s.count(x)); }
            else if (op == 3) {
                if (!s.empty()) { unsigned long long b = ~0ULL; for (auto y : s) b = std::min(b, x ^ y); assert(t.min_xor(x) == b); }
            } else {
                if (!s.empty()) { int k = rng() % s.size(); assert(t.kth(k) == *std::next(s.begin(), k)); }
            }
            assert(t.size() == (int)s.size());
        }
    }
}
int main() {
    run<30>(2000, 1, (1ULL << 30) - 1);
    run<3>(2000, 2, 7);
    run<63>(500, 3, (1ULL << 63) - 1);
    run<1>(500, 4, 1);
    puts("PASS");
}
