#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/geometry/closest_pair.hpp"
#include <cassert>
#include <random>
#include <vector>

template <class T> T dist(const std::vector<T> &x, const std::vector<T> &y, int i, int j) {
    return (x[i] - x[j]) * (x[i] - x[j]) + (y[i] - y[j]) * (y[i] - y[j]);
}

template <class T> T solve(const std::vector<T> &x, const std::vector<T> &y) {
    auto [d, p] = cp::closest_pair(x, y);
    assert(0 <= p.first && p.first < p.second && p.second < (int)x.size());
    assert(d == dist(x, y, p.first, p.second));
    return d;
}

template <class T> void check(std::mt19937_64 &rng) {
    int n = rng() % 60 + 2, w = rng() % 3 ? 100 : 5, h = rng() % 3 ? 100 : 1;
    std::vector<T> x(n), y(n);
    for (int i = 0; i < n; i++) x[i] = (T)(rng() % w) - w / 2, y[i] = (T)(rng() % h) - h / 2;
    T best = dist(x, y, 0, 1);
    for (int j = 0; j < n; j++)
        for (int i = 0; i < j; i++) best = std::min(best, dist(x, y, i, j));
    assert(solve(x, y) == best);
}

int main() {
    std::mt19937_64 rng(20261210);
    for (int it = 0; it < 4000; it++) {
        check<long long>(rng);
        check<int>(rng);
    }
    using V = std::vector<long long>;
    assert(solve(V{-1000000000, 1000000000}, V{-1000000000, 1000000000}) == 8000000000000000000LL);
    // A lattice, and the points of a vertical line.
    V x, y;
    for (int i = 0; i < 400; i++)
        for (int j = 0; j < 400; j++) x.push_back(5 * i), y.push_back(5 * j);
    x.push_back(1001), y.push_back(1002);
    assert(solve(x, y) == 5);
    x.assign(100000, 7);
    y.resize(100000);
    for (int i = 0; i < 100000; i++) y[i] = (i * 7LL) % 100000 * 3;
    assert(solve(x, y) == 9);
}
