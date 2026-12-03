#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/string/manacher.hpp"
int main() {
    std::mt19937_64 rng(1);
    for (int it = 0; it < 20000; it++) {
        int n = rng() % 25, k = 1 + rng() % 3;
        std::string s(n, 'a');
        for (auto &c : s) c = 'a' + rng() % k;
        auto L = cp::manacher(s);
        assert((int)L.size() == (n == 0 ? 0 : 2 * n - 1));
        for (int i = 0; i < 2 * n - 1; i++) {
            int best = 0;
            for (int len = 0; len <= n; len++) {
                if ((len % 2) != (i % 2 == 0 ? 1 : 0)) continue;
                // center i: chars from (i+1-len)/2 .. 
                int lo = (i + 1 - len) / 2, hi = lo + len;
                if ((i + 1 - len) < 0 || (i + 1 - len) % 2 != 0 || hi > n) continue;
                bool ok = true;
                for (int a = 0; a < len; a++) ok = ok && s[lo + a] == s[hi - 1 - a];
                if (ok) best = len;
            }
            assert(L[i] == best);
        }
    }
    std::vector<long long> v = {1, -2, 1, 1, -2, 1};
    assert((cp::manacher(v) == std::vector<int>{1, 0, 3, 0, 1, 6, 1, 0, 3, 0, 1}));
    assert(cp::manacher(std::vector<int>()).empty());
}
