#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/graph/offline_dynamic_connectivity.hpp"
#include <cassert>
#include <random>
#include <utility>
#include <vector>

// Oracle: a search in the current edges at each query.
bool connected(int n, const std::vector<std::pair<int, int>> &edges, int s, int t) {
    std::vector<bool> seen(n, false);
    seen[s] = true;
    for (bool changed = true; changed;) {
        changed = false;
        for (auto [x, y] : edges)
            if (seen[x] != seen[y]) seen[x] = seen[y] = changed = true;
    }
    return seen[t];
}

int main() {
    std::mt19937 rng(20261214);
    {
        cp::OfflineDynamicConnectivity dc(0);
        assert(dc.solve().empty());
    }
    {
        cp::OfflineDynamicConnectivity dc(3);
        dc.add(0, 1);
        dc.add(1, 0);  // parallel
        dc.erase(0, 1);
        dc.same(0, 1);
        dc.erase(0, 1);
        dc.same(0, 1);
        dc.same(2, 2);
        assert((dc.solve() == std::vector<bool>{true, false, true}));
    }
    for (int it = 0; it < 3000; it++) {
        int n = 1 + rng() % 8, q = rng() % 70, bias = 1 + rng() % 4;
        cp::OfflineDynamicConnectivity dc(n);
        std::vector<std::pair<int, int>> edges;
        std::vector<bool> expected;
        for (int i = 0; i < q; i++) {
            int c = rng() % 6, u = rng() % n, v = rng() % n;
            if (c < bias) {
                dc.add(u, v);
                edges.push_back({u, v});
            } else if (c < 4 && !edges.empty()) {
                int k = rng() % edges.size();
                if (rng() % 2) std::swap(edges[k].first, edges[k].second);
                dc.erase(edges[k].first, edges[k].second);
                edges.erase(edges.begin() + k);
            } else {
                dc.same(u, v);
                expected.push_back(connected(n, edges, u, v));
            }
            if (rng() % 50 == 0) assert(dc.solve() == expected);
        }
        assert(dc.solve() == expected);
    }
    // A long path whose edges are deleted and added again one by one.
    {
        int n = 30000;
        cp::OfflineDynamicConnectivity dc(n);
        for (int i = 0; i + 1 < n; i++) dc.add(i, i + 1);
        std::vector<bool> expected;
        for (int i = 0; i + 1 < n; i++) {
            dc.erase(i + 1, i);
            dc.same(0, n - 1);
            dc.same(0, i);
            dc.add(i, i + 1);
            dc.same(n - 1, 0);
            for (bool b : {false, true, true}) expected.push_back(b);
        }
        assert(dc.solve() == expected);
    }
}
