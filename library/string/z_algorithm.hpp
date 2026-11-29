#pragma once
#include <algorithm>
#include <string>
#include <vector>

namespace cp {

// After processing [0, i), [left, right) is the rightmost positive-position
// interval known to match a prefix of the same length.
template <class T>
inline std::vector<int> z_algorithm(const std::vector<T>& s) {
    int n = s.size();
    std::vector<int> z(n, 0);
    if (n == 0) {
        return z;
    }
    z[0] = n;
    int left = 0;
    int right = 0;
    for (int i = 1; i < n; i++) {
        int h = i < right ? std::min(right - i, z[i - left]) : 0;
        while (i + h < n && s[h] == s[i + h]) {
            h++;
        }
        z[i] = h;
        if (right < i + h) {
            left = i;
            right = i + h;
        }
    }
    return z;
}

inline std::vector<int> z_algorithm(const std::string& s) {
    int n = s.size();
    std::vector<int> symbols(n);
    for (int i = 0; i < n; i++) {
        symbols[i] = s[i];
    }
    return z_algorithm(symbols);
}
}  // namespace cp
