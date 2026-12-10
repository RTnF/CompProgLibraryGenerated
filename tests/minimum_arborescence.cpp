#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/graph/minimum_arborescence.hpp"
#include <cassert>
#include <optional>
#include <random>
#include <vector>

template <class T>
bool reaches_all(int n, int r, const std::vector<int> &from, const std::vector<int> &to, const std::vector<int> &edges) {
    std::vector<int> seen(n, 0);
    seen[r] = 1;
    for (int k = 0; k < n; k++)
        for (int e : edges)
            if (seen[from[e]]) seen[to[e]] = 1;
    for (int x : seen)
        if (!x) return false;
    return true;
}

// Checks that the returned edges are an arborescence of the returned weight.
template <class T>
std::optional<T> solve(int n, int r, const std::vector<int> &from, const std::vector<int> &to, const std::vector<T> &cost) {
    auto a = cp::minimum_arborescence(n, r, from, to, cost);
    if (!a) return std::nullopt;
    std::vector<int> edges;
    T total = 0;
    assert((int)a->second.size() == n && a->second[r] == -1);
    for (int v = 0; v < n; v++)
        if (v != r) {
            int e = a->second[v];
            assert(0 <= e && e < (int)cost.size() && to[e] == v);
            edges.push_back(e);
            total += cost[e];
        }
    assert(reaches_all<T>(n, r, from, to, edges) && total == a->first);
    return total;
}

template <class T> void check(std::mt19937_64 &rng) {
    int n = rng() % 6 + 1, r = rng() % n, m = rng() % 11;
    std::vector<int> from(m), to(m);
    std::vector<T> cost(m);
    int range = rng() % 2 ? 3 : 100;
    for (int e = 0; e < m; e++) {
        from[e] = rng() % n;
        to[e] = rng() % n;
        cost[e] = (int)(rng() % (2 * range + 1)) - range;
    }
    // Oracle: all the sets of n - 1 edges.
    std::optional<T> best;
    for (int f = 0; f < (1 << m); f++) {
        if (__builtin_popcount(f) != n - 1) continue;
        std::vector<int> edges;
        T w = 0;
        for (int e = 0; e < m; e++)
            if (f >> e & 1) {
                edges.push_back(e);
                w += cost[e];
            }
        if (reaches_all<T>(n, r, from, to, edges) && (!best || w < *best)) best = w;
    }
    assert(solve(n, r, from, to, cost) == best);
}

int main() {
    std::mt19937_64 rng(20261210);
    for (int it = 0; it < 1000; it++) {
        check<long long>(rng);
        check<int>(rng);
    }
    // Many levels: the cycles 1 -> 2 -> 1, {1, 2} -> 3 -> {1, 2}, ... are contracted one after another.
    int n = 300;
    std::vector<int> from, to;
    std::vector<long long> cost;
    auto add = [&](int u, int v, long long w) {
        from.push_back(u);
        to.push_back(v);
        cost.push_back(w);
    };
    for (int v = 1; v + 1 < n; v++) {
        add(v, v + 1, 0);
        add(v + 1, v, v);
    }
    add(0, n - 1, 1000000);
    // The only edge leaving 0 enters n - 1, so every vertex is entered from the next one.
    long long expected = 1000000;
    for (int v = 1; v + 1 < n; v++) expected += v;
    assert(solve(n, 0, from, to, cost) == expected);
    assert(solve(n, 1, from, to, cost) == std::nullopt);
}
