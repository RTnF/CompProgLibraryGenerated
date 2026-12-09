#pragma once
#include <vector>

namespace cp {

// WaveletMatrix<B>(a): static range queries over values 0 <= a[i] < 2^B (1 <= B <= 62, n < 2^31).
// Level d (B-1 >= d >= 0) stores, for the sequence before level d is applied, zc[d][i] = the number of the first i
// elements whose bit d is 0; the sequence of the next level puts those elements first and the others after them,
// each part keeping its order. Build O(n B) time and space; every query O(B).
template <int B = 30>
struct WaveletMatrix {
    int n;
    std::vector<std::vector<int>> zc;
    std::vector<int> nz;

    explicit WaveletMatrix(const std::vector<long long> &a) : n(a.size()), zc(B, std::vector<int>(a.size() + 1, 0)), nz(B, 0) {
        std::vector<long long> cur = a;
        std::vector<long long> nxt = a;
        for (int d = B - 1; d >= 0; d--) {
            for (int i = 0; i < n; i++) {
                zc[d][i + 1] = zc[d][i] + ((cur[i] >> d) % 2 == 0 ? 1 : 0);
            }
            nz[d] = zc[d][n];
            int p0 = 0;
            int p1 = nz[d];
            for (int i = 0; i < n; i++) {
                if ((cur[i] >> d) % 2 == 0) {
                    nxt[p0] = cur[i];
                    p0++;
                } else {
                    nxt[p1] = cur[i];
                    p1++;
                }
            }
            cur = nxt;
        }
    }

    // The number of i in [l, r) with a[i] < x (0 <= l <= r <= n, any x).
    int count_less(int l, int r, long long x) const {
        if (x <= 0) return 0;
        if (x >= (1LL << B)) return r - l;
        int res = 0;
        for (int d = B - 1; d >= 0; d--) {
            int l0 = zc[d][l];
            int r0 = zc[d][r];
            if ((x >> d) % 2 == 1) {
                res += r0 - l0;
                l = nz[d] + (l - l0);
                r = nz[d] + (r - r0);
            } else {
                l = l0;
                r = r0;
            }
        }
        return res;
    }

    // The number of i in [l, r) with a[i] == x (0 <= l <= r <= n, any x).
    int count(int l, int r, long long x) const {
        if (x < 0 || x >= (1LL << B)) return 0;
        return count_less(l, r, x + 1) - count_less(l, r, x);
    }

    // The k-th smallest (0-indexed) of a[l..r) (0 <= l <= r <= n, 0 <= k < r - l).
    long long kth_smallest(int l, int r, int k) const {
        long long res = 0;
        for (int d = B - 1; d >= 0; d--) {
            int l0 = zc[d][l];
            int r0 = zc[d][r];
            if (k < r0 - l0) {
                l = l0;
                r = r0;
            } else {
                k -= r0 - l0;
                res += 1LL << d;
                l = nz[d] + (l - l0);
                r = nz[d] + (r - r0);
            }
        }
        return res;
    }
};

} // namespace cp
