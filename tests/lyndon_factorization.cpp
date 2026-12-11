#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/string/lyndon_factorization.hpp"
#include <algorithm>
#include <cassert>
#include <random>
#include <string>
#include <vector>

void check(const std::string &s) {
    int n = s.size();
    std::vector<int> v(s.begin(), s.end());
    std::vector<int> st = cp::lyndon_factorization(s);
    assert(st == cp::lyndon_factorization(v));
    assert(n == 0 ? st.empty() : st[0] == 0);
    std::string last;
    for (int a = 0; a < (int)st.size(); a++) {
        int l = st[a], r = a + 1 < (int)st.size() ? st[a + 1] : n;
        assert(l < r);
        std::string w = s.substr(l, r - l);
        for (int i = 1; i < (int)w.size(); i++) assert(w < w.substr(i));
        if (a > 0) assert(w <= last);
        last = w;
    }
    int best = 0;
    for (int i = 1; i < n; i++)
        if (s.substr(i) + s.substr(0, i) < s.substr(best) + s.substr(0, best)) best = i;
    assert(cp::minimal_rotation(s) == best && cp::minimal_rotation(v) == best);
}

int main() {
    std::mt19937_64 rng(20261212);
    check("");
    for (int n = 1; n <= 8; n++) { // all the words over three letters
        int all = 1;
        for (int i = 0; i < n; i++) all *= 3;
        for (int x = 0; x < all; x++) {
            std::string s;
            for (int i = 0, y = x; i < n; i++, y /= 3) s += char('a' + y % 3);
            check(s);
        }
    }
    for (int it = 0; it < 1000; it++) {
        int n = rng() % 60 + 1, k = rng() % 3 + 1, period = rng() % n + 1;
        std::string s(n, 'a');
        for (int i = 0; i < n; i++) s[i] = i < period || rng() % 30 == 0 ? char('a' + rng() % k) : s[i - period];
        check(s);
    }
    { // large
        int n = 1000000;
        std::string s(n, 'a');
        assert((int)cp::lyndon_factorization(s).size() == n && cp::minimal_rotation(s) == 0);
        s[n - 2] = 'b';
        assert(cp::lyndon_factorization(s).size() == 2 && cp::minimal_rotation(s) == n - 1);
        for (int i = 0; i < n; i++) s[i] = char('a' + i % 2);
        assert((int)cp::lyndon_factorization(s).size() == n / 2 && cp::minimal_rotation(s) == 0);
    }
}
