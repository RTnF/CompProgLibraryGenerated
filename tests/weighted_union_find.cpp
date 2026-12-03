#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/union_find/weighted_union_find.hpp"
int main() {
    std::mt19937_64 rng(5);
    for (int it = 0; it < 3000; it++) {
        int n = 1 + rng() % 10;
        cp::WeightedUnionFind<long long> uf(n);
        // oracle: union of constraints; component labels and potentials by brute force
        std::vector<int> comp(n); std::vector<long long> pot(n, 0);
        for (int i = 0; i < n; i++) comp[i] = i;
        for (int q = 0; q < 30; q++) {
            int a = rng() % n, b = rng() % n; long long w = (long long)(rng() % 7) - 3;
            int t = rng() % 3;
            if (t == 0) {
                bool consistent = comp[a] != comp[b] || pot[b] - pot[a] == w;
                bool got = uf.unite(a, b, w);
                assert(got == consistent);
                if (comp[a] != comp[b]) {
                    int ca = comp[a], cb = comp[b]; long long shift = pot[a] + w - pot[b];
                    for (int v = 0; v < n; v++) if (comp[v] == cb) comp[v] = ca, pot[v] += shift;
                }
            } else if (t == 1) {
                assert(uf.same(a, b) == (comp[a] == comp[b]));
                if (comp[a] == comp[b]) assert(uf.diff(a, b) == pot[b] - pot[a]);
            } else {
                int cnt = 0; for (int v = 0; v < n; v++) cnt += comp[v] == comp[a];
                assert(uf.size(a) == cnt);
            }
        }
    }
    puts("PASS");
}
