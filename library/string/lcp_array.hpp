#pragma once
#include <string>
#include <vector>

namespace cp {

// Kasai's algorithm. sa is the suffix array of s and n = s.size() >= 1.
// Result entry r describes the pair of suffixes at ranks r and r + 1.
template <class T>
inline std::vector<int> lcp_array(const std::vector<T>& s, const std::vector<int>& sa) {
    int n = s.size();
    std::vector<int> rank(n);
    for (int r = 0; r < n; r++) {
        rank[sa[r]] = r;
    }
    std::vector<int> lcp(n - 1);
    int h = 0;
    for (int i = 0; i < n; i++) {
        int r = rank[i];
        if (r == 0) {
            h = 0;
        } else {
            int j = sa[r - 1];
            while (i + h < n && j + h < n && s[i + h] == s[j + h]) {
                h++;
            }
            lcp[r - 1] = h;
            if (h > 0) {
                h--;
            }
        }
    }
    return lcp;
}

inline std::vector<int> lcp_array(const std::string& s, const std::vector<int>& sa) {
    int n = s.size();
    std::vector<int> symbols(n);
    for (int i = 0; i < n; i++) {
        int byte = s[i];
        if (byte < 0) {
            byte += 256;
        }
        symbols[i] = byte;
    }
    return lcp_array(symbols, sa);
}
}  // namespace cp
