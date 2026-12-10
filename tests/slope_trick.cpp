#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/array/slope_trick.hpp"

// Independent oracle: the values of the function on a wide integer range. Every breakpoint stays inside [-W, W], so
// the minima over ranges of integers are those of the function.
int main() {
    std::mt19937_64 rng(20261210);
    const int W = 1200, N = 2 * W + 1;
    for (int iter = 0; iter < 200; iter++) {
        cp::SlopeTrick<long long> s;
        std::vector<long long> f(N, 0);  // f[i] is the value at i - W
        auto random = [&](int l, int r) { return l + (int)(rng() % (r - l + 1)); };
        for (int q = 0; q < 40; q++) {
            int a = random(-30, 30), type = rng() % 12;
            if (type < 2) {
                s.add_plus(a);
                for (int i = 0; i < N; i++) f[i] += std::max(0, i - W - a);
            } else if (type < 4) {
                s.add_minus(a);
                for (int i = 0; i < N; i++) f[i] += std::max(0, a - (i - W));
            } else if (type < 7) {
                s.add_abs(a);
                for (int i = 0; i < N; i++) f[i] += std::abs(i - W - a);
            } else if (type == 7) {
                s.add_all(a);
                for (auto &x : f) x += a;
            } else if (type == 8) {
                s.clear_right();
                for (int i = 1; i < N; i++) f[i] = std::min(f[i], f[i - 1]);
            } else if (type == 9) {
                s.clear_left();
                for (int i = N - 2; i >= 0; i--) f[i] = std::min(f[i], f[i + 1]);
            } else {
                int l = random(-10, 10), r = type == 10 ? l : l + random(0, 10);
                if (type == 10) s.shift(l);
                else s.slide(l, r);
                // outside of the range, f is extended linearly
                auto at = [&](int x) {
                    if (x < 0) return f[0] + (f[0] - f[1]) * (0 - x);
                    if (x >= N) return f[N - 1] + (f[N - 1] - f[N - 2]) * (x - (N - 1));
                    return f[x];
                };
                std::vector<long long> g(N);
                for (int i = 0; i < N; i++) {
                    g[i] = at(i - l);
                    for (int d = l; d <= r; d++) g[i] = std::min(g[i], at(i - d));
                }
                f = g;
            }
            long long m = *std::min_element(f.begin(), f.end());
            assert(s.min() == m);
            int lo = std::find(f.begin(), f.end(), m) - f.begin(), hi = lo;
            while (hi + 1 < N && f[hi + 1] == m) hi++;
            auto l = s.argmin_left(), r = s.argmin_right();
            assert(l.has_value() ? *l == lo - W : lo == 0);
            assert(r.has_value() ? *r == hi - W : hi == N - 1);
        }
    }
    {
        // minimum cost of making a sequence non-decreasing
        cp::SlopeTrick<long long> s;
        for (int x : {3, 1, 2, 1}) s.clear_right(), s.add_abs(x);
        assert(s.min() == 3);
    }
}
