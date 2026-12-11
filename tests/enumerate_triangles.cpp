#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/graph/enumerate_triangles.hpp"
#include <algorithm>
#include <cassert>
#include <random>
#include <vector>

void check(int n, const std::vector<int> &from, const std::vector<int> &to) {
    auto res = cp::enumerate_triangles(n, from, to);
    for (auto &t : res) {
        assert(t.size() == 3);
        std::sort(t.begin(), t.end());
    }
    std::sort(res.begin(), res.end());
    std::vector<std::vector<char>> adj(n, std::vector<char>(n));
    for (int e = 0; e < (int)from.size(); e++) adj[from[e]][to[e]] = adj[to[e]][from[e]] = 1;
    std::vector<std::vector<int>> expected;
    for (int a = 0; a < n; a++)
        for (int b = a + 1; b < n; b++)
            for (int c = b + 1; c < n; c++)
                if (adj[a][b] && adj[b][c] && adj[a][c]) expected.push_back({a, b, c});
    assert(res == expected);
}

int main() {
    std::mt19937_64 rng(20261212);
    check(0, {}, {});
    check(5, {}, {});
    for (int it = 0; it < 1500; it++) {
        int n = rng() % 18 + 1, p = rng() % 10;
        std::vector<std::pair<int, int>> edges;
        for (int a = 0; a < n; a++)
            for (int b = 0; b < a; b++)
                if ((int)(rng() % 10) <= p) {
                    if (rng() % 2) edges.push_back({a, b});
                    else edges.push_back({b, a});
                }
        std::shuffle(edges.begin(), edges.end(), rng);
        std::vector<int> from, to;
        for (auto [a, b] : edges) from.push_back(a), to.push_back(b);
        check(n, from, to);
    }
    { // a star with a cycle (a wheel): a vertex of a large degree
        int n = 100000;
        std::vector<int> from, to;
        for (int i = 1; i < n; i++) {
            from.push_back(0), to.push_back(i);
            from.push_back(i), to.push_back(i + 1 < n ? i + 1 : 1);
        }
        assert((int)cp::enumerate_triangles(n, from, to).size() == n - 1);
    }
    { // a complete graph
        int n = 100;
        std::vector<int> from, to;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < i; j++) from.push_back(i), to.push_back(j);
        assert((int)cp::enumerate_triangles(n, from, to).size() == n * (n - 1) * (n - 2) / 6);
    }
}
