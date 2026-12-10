#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/graph/global_min_cut.hpp"
#include <cassert>
#include <numeric>
#include <random>
#include <vector>

template <class T>
T cut(const std::vector<int> &from, const std::vector<int> &to, const std::vector<T> &cost, const std::vector<int> &side) {
    T w = 0;
    for (int e = 0; e < (int)cost.size(); e++)
        if (side[from[e]] != side[to[e]]) w += cost[e];
    return w;
}

template <class T>
T solve(int n, const std::vector<int> &from, const std::vector<int> &to, const std::vector<T> &cost) {
    auto [w, side] = cp::global_min_cut(n, from, to, cost);
    assert((int)side.size() == n);
    int ones = std::accumulate(side.begin(), side.end(), 0);
    assert(0 < ones && ones < n);
    assert(cut(from, to, cost, side) == w);
    return w;
}

template <class T> void check(std::mt19937_64 &rng) {
    int n = rng() % 7 + 2, m = rng() % 20;
    std::vector<int> from(m), to(m);
    std::vector<T> cost(m);
    int range = rng() % 2 ? 3 : 100;
    for (int e = 0; e < m; e++) {
        from[e] = rng() % n;
        to[e] = rng() % n;
        cost[e] = rng() % range;
    }
    // Oracle: all the divisions.
    bool first = true;
    T best = 0;
    for (int f = 1; f + 1 < (1 << n); f++) {
        std::vector<int> side(n);
        for (int x = 0; x < n; x++) side[x] = f >> x & 1;
        T w = cut(from, to, cost, side);
        if (first || w < best) best = w;
        first = false;
    }
    assert(solve(n, from, to, cost) == best);
}

int main() {
    std::mt19937_64 rng(20261210);
    for (int it = 0; it < 2000; it++) {
        check<long long>(rng);
        check<int>(rng);
    }
    // Two complete graphs joined by three edges.
    int n = 80;
    std::vector<int> from, to;
    std::vector<long long> cost;
    for (int u = 0; u < n; u++)
        for (int v = 0; v < u; v++)
            if (u % 2 == v % 2) {
                from.push_back(u);
                to.push_back(v);
                cost.push_back(1);
            }
    for (int i = 0; i < 3; i++) {
        from.push_back(2 * i);
        to.push_back(2 * i + 1);
        cost.push_back(1 + i);
    }
    assert(solve(n, from, to, cost) == 6);
}
