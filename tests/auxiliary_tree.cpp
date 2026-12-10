#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/tree/auxiliary_tree.hpp"

// Independent oracle: the closure under the lowest common ancestor, by climbing in the rooted tree.
int main() {
    std::mt19937_64 rng(20261210);
    for (int iter = 0; iter < 3000; iter++) {
        int n = 1 + rng() % 40, root = rng() % n;
        std::vector<std::vector<int>> g(n);
        std::vector<int> perm(n);
        std::iota(perm.begin(), perm.end(), 0);
        std::shuffle(perm.begin(), perm.end(), rng);
        int shape = rng() % 3;
        for (int i = 1; i < n; i++) {
            int a = perm[i], b = perm[shape == 0 ? rng() % i : shape == 1 ? i - 1 : rng() % std::min(i, 3)];
            g[a].push_back(b), g[b].push_back(a);
        }
        cp::HLD h(g, root);
        std::vector<int> par(n, -1), dep(n, 0), st = {root};
        while (!st.empty()) {
            int v = st.back(); st.pop_back();
            for (int w : g[v]) if (w != par[v]) par[w] = v, dep[w] = dep[v] + 1, st.push_back(w);
        }
        auto lca = [&](int a, int b) {
            while (a != b) {
                if (dep[a] < dep[b]) std::swap(a, b);
                a = par[a];
            }
            return a;
        };
        for (int q = 0; q < 5; q++) {
            int k = rng() % 12;
            std::vector<int> vs(k);
            for (auto &v : vs) v = rng() % n;
            std::set<int> s(vs.begin(), vs.end());
            for (int a : vs) for (int b : vs) s.insert(lca(a, b));
            auto [vertices, parents] = cp::auxiliary_tree(h, vs);
            assert(vertices.size() == s.size() && parents.size() == s.size());
            assert(std::set<int>(vertices.begin(), vertices.end()) == s);
            for (int i = 0; i < (int)vertices.size(); i++) {
                if (i > 0) assert(h.pos(vertices[i - 1]) < h.pos(vertices[i]));
                int p = -1;
                for (int v = par[vertices[i]]; v != -1 && p == -1; v = par[v])
                    if (s.count(v)) p = std::find(vertices.begin(), vertices.end(), v) - vertices.begin();
                assert(parents[i] == p);
            }
        }
    }
    {
        // a long path: O(k log n), no recursion
        int n = 200000;
        std::vector<std::vector<int>> g(n);
        for (int i = 1; i < n; i++) g[i - 1].push_back(i), g[i].push_back(i - 1);
        cp::HLD h(g, 0);
        std::vector<int> vs(n);
        for (int i = 0; i < n; i++) vs[i] = n - 1 - i;
        auto [vertices, parents] = cp::auxiliary_tree(h, vs);
        assert((int)vertices.size() == n);
        for (int i = 0; i < n; i++) assert(vertices[i] == i && parents[i] == i - 1);
    }
}
