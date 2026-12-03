#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/graph/scc.hpp"
#include <algorithm>
#include <cassert>
#include <random>
#include <utility>
#include <vector>

// Independent oracle: the transitive closure by Warshall's algorithm.
static void check(int n, const std::vector<std::pair<int, int>> &edges) {
    std::vector<std::vector<char>> reach(n, std::vector<char>(n, 0));
    for (int i = 0; i < n; ++i) reach[i][i] = 1;
    for (auto [a, b] : edges) reach[a][b] = 1;
    for (int k = 0; k < n; ++k)
        for (int i = 0; i < n; ++i)
            if (reach[i][k])
                for (int j = 0; j < n; ++j)
                    if (reach[k][j]) reach[i][j] = 1;
    const auto res = cp::scc(n, edges);
    std::vector<int> id(n, -1);
    for (int g = 0; g < static_cast<int>(res.size()); ++g) {
        assert(!res[g].empty());
        assert(std::is_sorted(res[g].begin(), res[g].end()));
        for (int v : res[g]) {
            assert(0 <= v && v < n && id[v] == -1);
            id[v] = g;
        }
    }
    for (int v = 0; v < n; ++v) assert(id[v] != -1);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) assert((id[i] == id[j]) == (reach[i][j] && reach[j][i]));
    for (auto [a, b] : edges) assert(id[a] <= id[b]);
}

int main() {
    check(0, {});
    check(1, {});
    check(1, {{0, 0}});
    check(2, {{0, 1}, {1, 0}, {0, 1}});
    // Every graph on 3 vertices (all 2^9 arc sets, self-loops included).
    for (int mask = 0; mask < (1 << 9); ++mask) {
        std::vector<std::pair<int, int>> e;
        for (int k = 0; k < 9; ++k)
            if (mask >> k & 1) e.emplace_back(k / 3, k % 3);
        check(3, e);
    }
    // Random graphs with parallel edges and self-loops.
    std::mt19937 random(20261203);
    for (int t = 0; t < 3000; ++t) {
        const int n = 1 + static_cast<int>(random() % 12);
        const int m = static_cast<int>(random() % 30);
        std::vector<std::pair<int, int>> e(m);
        for (auto &[a, b] : e) {
            a = static_cast<int>(random() % n);
            b = static_cast<int>(random() % n);
        }
        check(n, e);
    }
    // A long path and a long cycle (deep DFS without recursion).
    const int n = 300000;
    std::vector<std::pair<int, int>> path, cycle;
    for (int i = 0; i + 1 < n; ++i) path.emplace_back(i, i + 1);
    cycle = path;
    cycle.emplace_back(n - 1, 0);
    auto r = cp::scc(n, path);
    assert(static_cast<int>(r.size()) == n);
    for (int i = 0; i < n; ++i) assert(r[i] == std::vector<int>{i});
    r = cp::scc(n, cycle);
    assert(r.size() == 1 && static_cast<int>(r[0].size()) == n);
    return 0;
}
