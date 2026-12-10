#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/graph/steiner_tree.hpp"
#include <cassert>
#include <numeric>
#include <optional>
#include <random>
#include <vector>

// Oracle: all the sets of edges.
template <class T>
std::optional<T> naive(int n, const std::vector<int> &from, const std::vector<int> &to, const std::vector<T> &cost,
                       const std::vector<int> &terminals) {
    int m = cost.size();
    std::optional<T> best;
    for (int f = 0; f < (1 << m); f++) {
        std::vector<int> root(n);
        std::iota(root.begin(), root.end(), 0);
        auto find = [&](int v) {
            while (root[v] != v) v = root[v];
            return v;
        };
        T w = 0;
        for (int e = 0; e < m; e++)
            if (f >> e & 1) {
                w += cost[e];
                root[find(from[e])] = find(to[e]);
            }
        bool ok = true;
        for (int t : terminals) ok = ok && find(t) == find(terminals[0]);
        if (ok && (!best || w < *best)) best = w;
    }
    return best;
}

template <class T> void check(std::mt19937_64 &rng) {
    int n = rng() % 7 + 1, m = rng() % 10, k = rng() % 5;
    std::vector<int> from(m), to(m), terminals(k);
    std::vector<T> cost(m);
    int range = rng() % 2 ? 3 : 100;
    for (int e = 0; e < m; e++) {
        from[e] = rng() % n;
        to[e] = rng() % n;
        cost[e] = rng() % range;
    }
    for (auto &t : terminals) t = rng() % n;
    assert(cp::steiner_tree(n, from, to, cost, terminals) == naive(n, from, to, cost, terminals));
}

int main() {
    std::mt19937_64 rng(20261210);
    for (int it = 0; it < 700; it++) {
        check<long long>(rng);
        check<int>(rng);
    }
    // a path of 300 vertices: the terminals span it
    int n = 300;
    std::vector<int> from, to;
    std::vector<long long> cost;
    for (int v = 0; v + 1 < n; v++) {
        from.push_back(v);
        to.push_back(v + 1);
        cost.push_back(v % 7);
    }
    long long expected = 0;
    for (int v = 10; v < 250; v++) expected += v % 7;
    std::vector<int> terminals = {100, 10, 30, 250, 77, 200, 31, 32};
    assert(cp::steiner_tree(n, from, to, cost, terminals) == expected);
}
