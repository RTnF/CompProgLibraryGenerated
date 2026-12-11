#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/graph/max_independent_set.hpp"
#include <cassert>
#include <chrono>
#include <random>
#include <vector>

// The result is independent and has the size.
void check(int n, const std::vector<int> &from, const std::vector<int> &to, int size) {
    std::vector<int> res = cp::max_independent_set(n, from, to), in(n, 0);
    assert((int)res.size() == size);
    for (int i = 0; i < (int)res.size(); i++) {
        assert(0 <= res[i] && res[i] < n && (i == 0 || res[i - 1] < res[i]));
        in[res[i]] = 1;
    }
    for (int e = 0; e < (int)from.size(); e++) assert(!(in[from[e]] && in[to[e]]));
}

// Oracle: all sets.
int oracle(int n, const std::vector<int> &from, const std::vector<int> &to) {
    int best = 0;
    for (int s = 0; s < (1 << n); s++) {
        bool ok = true;
        for (int e = 0; e < (int)from.size() && ok; e++) ok = !((s >> from[e] & 1) && (s >> to[e] & 1));
        if (ok) best = std::max(best, __builtin_popcount(s));
    }
    return best;
}

int main() {
    std::mt19937_64 rng(20261211);
    check(0, {}, {}, 0);
    check(62, {}, {}, 62);
    for (int n = 3; n <= 62; n++) { // the cycle, the complete graph, disjoint triangles
        std::vector<int> a, b, c, d, f, g;
        for (int i = 0; i < n; i++) a.push_back(i), b.push_back((i + 1) % n);
        for (int i = 0; i < n; i++)
            for (int j = 0; j < i; j++) {
                c.push_back(i), d.push_back(j);
                if (i / 3 == j / 3) f.push_back(i), g.push_back(j);
            }
        check(n, a, b, n / 2);
        check(n, c, d, 1);
        if (n <= 48) check(n, f, g, (n + 2) / 3);
    }
    for (int it = 0; it < 1500; it++) { // random graphs, also with multiple edges
        int n = rng() % 11 + 2, m = rng() % (n * (n - 1) / 2 + 3);
        std::vector<int> from(m), to(m);
        for (int e = 0; e < m; e++) {
            from[e] = rng() % n;
            to[e] = (from[e] + 1 + rng() % (n - 1)) % n;
        }
        check(n, from, to, oracle(n, from, to));
    }
    for (int it = 0; it < 5; it++) { // sparse graphs of 45 vertices with an independent set of 20
        int n = 45;
        std::vector<int> from, to;
        for (int i = 0; i < n; i++)
            for (int j = 0; j < i; j++)
                if (!(i < 20 && j < 20) && (i == j + 20 || rng() % 8 == 0)) from.push_back(i), to.push_back(j);
        assert((int)cp::max_independent_set(n, from, to).size() >= 20);
    }
}
