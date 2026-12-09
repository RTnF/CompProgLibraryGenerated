#pragma once
#include <algorithm>
#include <vector>

namespace cp {

// x^e mod m by binary exponentiation (0 <= x < m, 1 <= m < 2^31).
inline long long discrete_log_pow(long long x, long long e, long long m) {
    long long r = 1 % m;
    long long b = x;
    while (e > 0) {
        if (e % 2 == 1) r = r * b % m;
        b = b * b % m;
        e /= 2;
    }
    return r;
}

// Giant steps of discrete_log: baby is the sorted table of (y x^j mod m) * 2^16 + j for 0 <= j < s, and p = x^32 mod m.
// Returns the smallest k > 32 with x^k = y (mod m) if one exists, otherwise -1 (when y x^j mod m never equals
// x^(32 + i s) mod m for 1 <= i <= s, or the first match does not verify).
inline long long discrete_log_giant(const std::vector<long long> &baby, long long x, long long y, long long m,
                                    long long s, long long p) {
    long long xs = discrete_log_pow(x, s, m);
    long long g = p;
    for (long long i = 1; i <= s; i++) {
        g = g * xs % m;
        long long lo = std::lower_bound(baby.begin(), baby.end(), (g + 1) * 65536) - baby.begin();
        if (lo > 0 && baby[lo - 1] / 65536 == g) {
            long long k = 32 + i * s - baby[lo - 1] % 65536;
            if (discrete_log_pow(x, k, m) == y) return k;
            return -1;
        }
    }
    return -1;
}

// discrete_log(x, y, m) is the smallest k >= 0 with x^k = y (mod m), or -1 if there is none (0^0 = 1).
// x and m need not be coprime. Preconditions: 0 <= x, 0 <= y, 1 <= m < 2^31.
// Time O(sqrt(m) log m): the exponents k <= 32 are tried directly; beyond them x^k mod m is periodic with a period at
// most m, and a baby-step giant-step search over a sorted table finds the smallest k <= 32 + s^2 (s = ceil(sqrt(m))),
// which is checked by one exponentiation.
inline long long discrete_log(long long x, long long y, long long m) {
    x %= m;
    y %= m;
    long long p = 1 % m;
    for (long long k = 0; k <= 32; k++) {
        if (p == y) return k;
        if (k < 32) p = p * x % m;
    }
    // p = x^32 mod m
    long long s = 1;
    while (s * s < m) {
        s += 1;
    }
    // baby[j] = (y x^j mod m) * 2^16 + j for 0 <= j < s (s <= 46341 < 2^16)
    std::vector<long long> baby(s);
    long long v = y;
    for (long long j = 0; j < s; j++) {
        baby[j] = v * 65536 + j;
        v = v * x % m;
    }
    std::sort(baby.begin(), baby.end());
    return discrete_log_giant(baby, x, y, m, s, p);
}

} // namespace cp
