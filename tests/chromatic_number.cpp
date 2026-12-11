#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/graph/chromatic_number.hpp"
#include <cassert>
#include <random>
#include <utility>
#include <vector>

// Oracle: colors[v] = 0, 1, ..., (the colors used so far), by the search of all colorings up to renaming.
bool colorable(const std::vector<std::vector<int>> &adj, std::vector<int> &color, int v, int used, int k) {
    if (v == (int)adj.size()) return true;
    for (int c = 0; c < k && c <= used; c++) {
        bool ok = true;
        for (int u : adj[v]) ok = ok && !(u < v && color[u] == c);
        if (!ok) continue;
        color[v] = c;
        if (colorable(adj, color, v + 1, std::max(used, c + 1), k)) return true;
    }
    return false;
}

int oracle(int n, const std::vector<int> &from, const std::vector<int> &to) {
    std::vector<std::vector<int>> adj(n);
    for (int e = 0; e < (int)from.size(); e++) adj[from[e]].push_back(to[e]), adj[to[e]].push_back(from[e]);
    for (int k = 0;; k++) {
        std::vector<int> color(n);
        if (colorable(adj, color, 0, 0, k)) return k;
    }
}

int main() {
    std::mt19937_64 rng(20261211);
    assert(cp::chromatic_number(0, {}, {}) == 0);
    assert(cp::chromatic_number(1, {}, {}) == 1);
    for (int n = 1; n <= 13; n++) { // the complete graph, the cycle, no edges
        std::vector<int> a, b, c, d;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < i; j++) a.push_back(i), b.push_back(j);
        assert(cp::chromatic_number(n, a, b) == n);
        if (n >= 3) {
            for (int i = 0; i < n; i++) c.push_back(i), d.push_back((i + 1) % n);
            assert(cp::chromatic_number(n, c, d) == 2 + n % 2);
        }
        assert(cp::chromatic_number(n, {}, {}) == 1);
    }
    for (int it = 0; it < 1500; it++) { // random graphs, also with multiple edges
        int n = rng() % 9 + 2, m = rng() % (n * (n - 1) / 2 + 3);
        std::vector<int> from(m), to(m);
        for (int e = 0; e < m; e++) {
            from[e] = rng() % n;
            to[e] = (from[e] + 1 + rng() % (n - 1)) % n;
        }
        assert(cp::chromatic_number(n, from, to) == oracle(n, from, to));
    }
}
