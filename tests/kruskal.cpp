#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/graph/kruskal.hpp"

// Independent oracle: the minimum over all subsets of edges that form a spanning forest (brute force, m <= 10).
using Edges = std::vector<std::tuple<int, int, long long>>;

int find_root(std::vector<int> &p, int x) { return p[x] == x ? x : p[x] = find_root(p, p[x]); }

// Spanning forest check: acyclic and as many edges as n - (number of components of all edges).
bool spanning_forest(int n, const Edges &edges, const std::vector<int> &chosen) {
    std::vector<int> p(n), q(n);
    for (int i = 0; i < n; i++) p[i] = q[i] = i;
    for (int i : chosen) {
        auto [u, v, c] = edges[i];
        int a = find_root(p, u), b = find_root(p, v);
        if (a == b) return false;
        p[a] = b;
    }
    int comps = n;
    for (auto [u, v, c] : edges) {
        int a = find_root(q, u), b = find_root(q, v);
        if (a != b) q[a] = b, comps--;
    }
    return (int)chosen.size() == n - comps;
}

int main() {
    std::mt19937_64 rng(20261203);
    {
        Edges e = {{0, 1, 4}, {1, 2, 2}, {0, 2, 3}, {2, 3, 5}, {3, 3, -1}};
        auto [total, chosen] = cp::kruskal(5, e);
        assert(total == 10);
        assert((chosen == std::vector<int>{1, 2, 3}));
    }
    {
        auto [total, chosen] = cp::kruskal(0, Edges{});
        assert(total == 0 && chosen.empty());
    }
    for (int iter = 0; iter < 3000; iter++) {
        int n = 1 + rng() % 6, m = rng() % 9;
        Edges e;
        for (int i = 0; i < m; i++) e.emplace_back(rng() % n, rng() % n, (long long)(rng() % 7) - 3);
        auto [total, chosen] = cp::kruskal(n, e);
        assert(spanning_forest(n, e, chosen));
        long long sum = 0;
        for (int i : chosen) sum += std::get<2>(e[i]);
        assert(sum == total);
        long long best = LLONG_MAX;
        for (int mask = 0; mask < (1 << m); mask++) {
            std::vector<int> s;
            long long c = 0;
            for (int i = 0; i < m; i++)
                if (mask >> i & 1) s.push_back(i), c += std::get<2>(e[i]);
            if (spanning_forest(n, e, s)) best = std::min(best, c);
        }
        assert(total == best);
    }
    // int costs
    std::vector<std::tuple<int, int, int>> ei = {{0, 1, 7}, {1, 2, 1}, {0, 2, 1}};
    assert(cp::kruskal(3, ei).first == 2);
    return 0;
}
