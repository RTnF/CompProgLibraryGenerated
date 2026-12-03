#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/graph/two_sat.hpp"
#include <array>
#include <cassert>
#include <random>
#include <vector>

// Independent oracle: try every assignment.
static void check(int n, const std::vector<std::array<int, 4>> &clauses) {
    cp::TwoSat ts(n);
    for (const auto &c : clauses) ts.add_clause(c[0], c[1] != 0, c[2], c[3] != 0);
    bool exists = false;
    for (int mask = 0; mask < (1 << n) && !exists; ++mask) {
        bool ok = true;
        for (const auto &c : clauses)
            if (!(((mask >> c[0]) & 1) == c[1] || ((mask >> c[2]) & 1) == c[3])) ok = false;
        exists = ok;
    }
    const bool sat = ts.satisfiable();
    assert(sat == exists);
    if (sat) {
        const std::vector<bool> ans = ts.answer();
        assert(static_cast<int>(ans.size()) == n);
        for (const auto &c : clauses) assert(ans[c[0]] == (c[1] != 0) || ans[c[2]] == (c[3] != 0));
    }
}

int main() {
    check(0, {});
    check(1, {});
    check(1, {{0, 1, 0, 1}});
    check(1, {{0, 1, 0, 1}, {0, 0, 0, 0}});
    // Every set of clauses over 2 variables (16 possible clauses).
    std::vector<std::array<int, 4>> all;
    for (int i = 0; i < 2; ++i)
        for (int f = 0; f < 2; ++f)
            for (int j = 0; j < 2; ++j)
                for (int g = 0; g < 2; ++g) all.push_back({i, f, j, g});
    for (int mask = 0; mask < (1 << 16); mask += 7) {
        std::vector<std::array<int, 4>> cl;
        for (int k = 0; k < 16; ++k)
            if (mask >> k & 1) cl.push_back(all[k]);
        check(2, cl);
    }
    // Random instances.
    std::mt19937 random(20261203);
    for (int t = 0; t < 3000; ++t) {
        const int n = 1 + static_cast<int>(random() % 8);
        const int m = static_cast<int>(random() % 20);
        std::vector<std::array<int, 4>> cl(m);
        for (auto &c : cl)
            c = {static_cast<int>(random() % n), static_cast<int>(random() % 2), static_cast<int>(random() % n),
                 static_cast<int>(random() % 2)};
        check(n, cl);
    }
    // A large satisfiable chain x_0 -> x_1 -> ... (clauses !x_i or x_{i+1}) with x_0 forced.
    const int n = 200000;
    cp::TwoSat ts(n);
    ts.add_clause(0, true, 0, true);
    for (int i = 0; i + 1 < n; ++i) ts.add_clause(i, false, i + 1, true);
    assert(ts.satisfiable());
    const auto ans = ts.answer();
    for (int i = 0; i < n; ++i) assert(ans[i]);
    return 0;
}
