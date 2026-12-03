#pragma once
#include <string>
#include <vector>

namespace cp {

// Prefix function (Knuth-Morris-Pratt failure function). prefix_function(s)[i] is the length of the longest proper
// border of s[0..i] (a prefix of s[0..i] shorter than i + 1 that is also its suffix). T needs ==.
// find_all(text, pat) lists, in increasing order, every position p with text[p .. p + |pat|) == pat (every
// position 0..|text| when pat is empty).
// Preconditions: sizes < 2^30. Time O(n) for prefix_function, O(|text| + |pat|) for find_all.
template <class T>
inline std::vector<int> prefix_function(const std::vector<T>& s) {
    int n = s.size();
    std::vector<int> pi(n, 0);
    for (int i = 1; i < n; i++) {
        int k = pi[i - 1];
        while (k > 0 && !(s[k] == s[i])) {
            k = pi[k - 1];
        }
        if (s[k] == s[i]) {
            k++;
        }
        pi[i] = k;
    }
    return pi;
}

inline std::vector<int> prefix_function(const std::string& s) {
    int n = s.size();
    std::vector<int> symbols(n);
    for (int i = 0; i < n; i++) {
        symbols[i] = s[i];
    }
    return prefix_function(symbols);
}

template <class T>
inline std::vector<int> find_all(const std::vector<T>& text, const std::vector<T>& pat) {
    int n = text.size();
    int m = pat.size();
    std::vector<int> res;
    if (m == 0) {
        for (int p = 0; p <= n; p++) {
            res.push_back(p);
        }
        return res;
    }
    std::vector<int> pi = prefix_function(pat);
    int k = 0;
    for (int i = 0; i < n; i++) {
        while (k > 0 && !(pat[k] == text[i])) {
            k = pi[k - 1];
        }
        if (pat[k] == text[i]) {
            k++;
        }
        if (k == m) {
            res.push_back(i - m + 1);
            k = pi[k - 1];
        }
    }
    return res;
}

inline std::vector<int> find_all(const std::string& text, const std::string& pat) {
    int n = text.size();
    int m = pat.size();
    std::vector<int> t(n);
    std::vector<int> q(m);
    for (int i = 0; i < n; i++) {
        t[i] = text[i];
    }
    for (int i = 0; i < m; i++) {
        q[i] = pat[i];
    }
    return find_all(t, q);
}

} // namespace cp
