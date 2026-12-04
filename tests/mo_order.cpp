#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/array/mo_order.hpp"
int main() {
    std::mt19937 rng(9);
    for (int it = 0; it < 2000; it++) {
        int n = rng() % 200, q = rng() % 300;
        std::vector<std::pair<int, int>> qs(q);
        for (auto &[l, r] : qs) { l = rng() % (n + 1); r = rng() % (n + 1); if (l > r) std::swap(l, r); }
        auto ord = cp::mo_order(n, qs);
        assert((int)ord.size() == q);
        std::vector<int> seen(q, 0); for (int x : ord) { assert(0 <= x && x < q); seen[x]++; } for (int c : seen) assert(c == 1);
        long long cost = 0; for (int t = 1; t < q; t++) cost += std::abs(qs[ord[t]].first - qs[ord[t - 1]].first) + std::abs(qs[ord[t]].second - qs[ord[t - 1]].second);
        long long s = 0; while ((s + 1) * (s + 1) <= q) s++;
        assert(cost <= q + 8LL * (n + 1) * (s + 1));
    }
    // large: 2e5 x 2e5
    { int n = 200000, q = 200000; std::vector<std::pair<int,int>> qs(q); for (auto &[l, r] : qs) { l = rng() % (n + 1); r = rng() % (n + 1); if (l > r) std::swap(l, r); }
      auto ord = cp::mo_order(n, qs); long long cost = 0; for (int t = 1; t < q; t++) cost += std::abs(qs[ord[t]].first - qs[ord[t - 1]].first) + std::abs(qs[ord[t]].second - qs[ord[t - 1]].second);
      printf("cost %lld bound %lld\n", cost, q + 8LL * (n + 1) * 448); }
    puts("PASS");
}
