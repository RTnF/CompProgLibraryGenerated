#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/tree/hld.hpp"

// Independent oracles: parents and depths by DFS, path vertices by climbing, subtree by descendant test.
int main() {
    std::mt19937_64 rng(20261203);
    for (int iter = 0; iter < 3000; iter++) {
        int n = 1 + rng() % 40, root = rng() % n;
        std::vector<std::vector<int>> g(n);
        std::vector<int> perm(n);
        std::iota(perm.begin(), perm.end(), 0);
        std::shuffle(perm.begin(), perm.end(), rng);
        for (int i = 1; i < n; i++) {
            int a = perm[i], b = perm[rng() % i];
            g[a].push_back(b), g[b].push_back(a);
        }
        for (auto &l : g) std::shuffle(l.begin(), l.end(), rng);
        cp::HLD h(g, root);
        std::vector<int> par(n, -1), dep(n, 0), st = {root};
        par[root] = root;
        while (!st.empty()) {
            int v = st.back(); st.pop_back();
            for (int w : g[v]) if (w != par[v]) par[w] = v, dep[w] = dep[v] + 1, st.push_back(w);
        }
        auto anc = [&](int a, int b) { while (dep[b] > dep[a]) b = par[b]; return a == b; };  // a is an ancestor of b
        const auto &ord = h.order();
        assert((int)ord.size() == n);
        for (int v = 0; v < n; v++) assert(ord[h.pos(v)] == v);
        int logn = 1;
        while ((1 << logn) <= n) logn++;
        for (int q = 0; q < 30; q++) {
            int u = rng() % n, v = rng() % n;
            int a = u, b = v;
            while (dep[a] > dep[b]) a = par[a];
            while (dep[b] > dep[a]) b = par[b];
            while (a != b) a = par[a], b = par[b];
            assert(h.lca(u, v) == a);
            std::vector<int> want;
            for (int x = u; x != a; x = par[x]) want.push_back(x);
            for (int x = v; x != a; x = par[x]) want.push_back(x);
            want.push_back(a);
            std::sort(want.begin(), want.end());
            std::vector<int> got;
            auto ranges = h.path(u, v);
            assert((int)ranges.size() <= 2 * logn + 1);
            for (auto [l, r] : ranges) for (int p = l; p < r; p++) got.push_back(ord[p]);
            std::sort(got.begin(), got.end());
            assert(got == want);
            auto [l, r] = h.subtree(u);
            std::vector<int> sub;
            for (int p = l; p < r; p++) sub.push_back(ord[p]);
            std::vector<int> wsub;
            for (int x = 0; x < n; x++) if (anc(u, x)) wsub.push_back(x);
            std::sort(sub.begin(), sub.end());
            assert(sub == wsub);
        }
    }
    return 0;
}
