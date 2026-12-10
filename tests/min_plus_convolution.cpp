#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/array/min_plus_convolution.hpp"
#include <algorithm>
#include <cassert>
#include <random>
#include <vector>

template <class T> std::vector<T> convex(std::mt19937_64 &rng, int n, int range) {
    std::vector<T> d(n), a(n);
    for (auto &x : d) x = (T)(rng() % range) - range / 2;
    std::sort(d.begin(), d.end());
    a[0] = (T)(rng() % range) - range / 2;
    for (int i = 1; i < n; i++) a[i] = a[i - 1] + d[i];
    return a;
}

template <class T> void check(std::mt19937_64 &rng) {
    int n = rng() % 20 + 1, m = rng() % 20 + 1, range = rng() % 2 ? 3 : 1000;
    std::vector<T> a = convex<T>(rng, n, range), b(m);
    for (auto &x : b) x = (T)(rng() % range) - range / 2;
    std::vector<T> c = cp::min_plus_convolution(a, b);
    assert((int)c.size() == n + m - 1);
    for (int k = 0; k < n + m - 1; k++) {
        bool first = true;
        T best = 0;
        for (int j = 0; j < m; j++)
            if (0 <= k - j && k - j < n) {
                T v = a[k - j] + b[j];
                if (first || v < best) best = v;
                first = false;
            }
        assert(c[k] == best);
    }
}

int main() {
    std::mt19937_64 rng(20261210);
    for (int it = 0; it < 3000; it++) {
        check<long long>(rng);
        check<int>(rng);
    }
    // (i^2) and zeros: c[k] = max(0, k - m + 1)^2.
    int n = 200000, m = 100000;
    std::vector<long long> a(n), b(m, 0);
    for (int i = 0; i < n; i++) a[i] = (long long)i * i;
    auto c = cp::min_plus_convolution(a, b);
    for (int k = 0; k < n + m - 1; k++) {
        long long v = std::max(0, k - m + 1);
        assert(c[k] == v * v);
    }
}
