#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/string/prefix_function.hpp"

// Independent oracles: the longest proper border by brute force, and naive substring search.
template <class Sequence>
void check_pi(const Sequence& s) {
    const int n = s.size();
    const auto pi = cp::prefix_function(s);
    assert((int)pi.size() == n);
    for (int i = 0; i < n; i++) {
        int best = 0;
        for (int l = 1; l <= i; l++) {
            bool ok = true;
            for (int t = 0; t < l; t++) ok = ok && s[t] == s[i + 1 - l + t];
            if (ok) best = l;
        }
        assert(pi[i] == best);
    }
}

template <class Sequence>
void check_find(const Sequence& text, const Sequence& pat) {
    const int n = text.size(), m = pat.size();
    std::vector<int> expected;
    for (int p = 0; p + m <= n; p++) {
        bool ok = true;
        for (int u = 0; u < m; u++) ok = ok && text[p + u] == pat[u];
        if (ok) expected.push_back(p);
    }
    assert(cp::find_all(text, pat) == expected);
}

int main() {
    std::mt19937_64 rng(20261203);
    check_pi(std::string(""));
    check_pi(std::string("abacaba"));
    assert((cp::prefix_function(std::string("aabaaab")) == std::vector<int>{0, 1, 0, 1, 2, 2, 3}));
    assert((cp::find_all(std::string("abababa"), std::string("aba")) == std::vector<int>{0, 2, 4}));
    assert((cp::find_all(std::string("abc"), std::string("")) == std::vector<int>{0, 1, 2, 3}));
    assert(cp::find_all(std::string("ab"), std::string("abc")).empty());
    for (int iter = 0; iter < 2000; iter++) {
        const int k = 1 + rng() % 3, n = rng() % 30, m = rng() % 5;
        std::string text(n, 'a'), pat(m, 'a');
        for (auto& c : text) c = 'a' + rng() % k;
        for (auto& c : pat) c = 'a' + rng() % k;
        check_pi(text);
        check_find(text, pat);
        std::vector<long long> vt(n), vp(m);
        for (auto& x : vt) x = (long long)(rng() % k) - 1;
        for (auto& x : vp) x = (long long)(rng() % k) - 1;
        check_pi(vt);
        check_find(vt, vp);
    }
    // Signed characters (negative char values) behave like any other symbol.
    check_find(std::string("\xff\x01\xff\x01\xff"), std::string("\xff\x01\xff"));
    return 0;
}
