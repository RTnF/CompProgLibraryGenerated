#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/array/sequence_treap.hpp"
#include <algorithm>
#include <cassert>
#include <numeric>
#include <random>
#include <vector>

void run(cp::SequenceTreap t, std::vector<long long> v, int ops, std::mt19937_64 &rng) {
    for (int it = 0; it < ops; it++) {
        int n = v.size();
        assert(t.size() == n);
        int op = rng() % 5;
        int l = rng() % (n + 1), r = rng() % (n + 1);
        if (l > r) std::swap(l, r);
        if (op == 0 || n == 0) {
            long long x = (long long)(rng() % 2000000000001ULL) - 1000000000000LL;
            t.insert(l, x);
            v.insert(v.begin() + l, x);
        } else if (op == 1) {
            int i = rng() % n;
            t.erase(i);
            v.erase(v.begin() + i);
        } else if (op == 2) {
            t.reverse(l, r);
            std::reverse(v.begin() + l, v.begin() + r);
        } else if (op == 3) {
            assert(t.sum(l, r) == std::accumulate(v.begin() + l, v.begin() + r, 0LL));
        } else {
            int i = rng() % n;
            assert(t.get(i) == v[i]);
        }
    }
    for (int i = 0; i < (int)v.size(); i++) assert(t.get(i) == v[i]);
}

int main() {
    std::mt19937_64 rng(20261212);
    run(cp::SequenceTreap(), {}, 0, rng);
    for (int it = 0; it < 200; it++) {
        std::vector<long long> v(rng() % 20);
        for (auto &x : v) x = (int)rng();
        run(cp::SequenceTreap(v), v, 100, rng);
        run(cp::SequenceTreap(), {}, 100, rng);
    }
    { // a large sorted sequence, reversed and emptied
        int n = 100000;
        std::vector<long long> v(n);
        std::iota(v.begin(), v.end(), 0LL);
        cp::SequenceTreap t(v);
        t.reverse(0, n);
        for (int i = 0; i < n; i += 97) assert(t.get(i) == n - 1 - i);
        for (int i = 0; i < n; i++) t.erase(0);
        assert(t.size() == 0 && t.sum(0, 0) == 0);
        for (int i = 0; i < n; i++) t.insert(i, i);
        assert(t.sum(0, n) == (long long)n * (n - 1) / 2);
    }
}
