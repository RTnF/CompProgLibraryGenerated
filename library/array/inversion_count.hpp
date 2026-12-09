#pragma once
#include <vector>

namespace cp {

// Merge the sorted runs src[lo, mid) and src[mid, hi) into dst[lo, hi); returns the number of pairs (i, j)
// with i in the left run, j in the right run and src[j] < src[i].
template <class T>
long long inversion_merge_runs(const std::vector<T> &src, std::vector<T> &dst, int lo, int mid, int hi) {
    long long inv = 0;
    int i = lo;
    int j = mid;
    for (int k = lo; k < hi; k++) {
        if (j < hi && (i == mid || src[j] < src[i])) {
            dst[k] = src[j];
            j++;
            inv += mid - i;
        } else {
            dst[k] = src[i];
            i++;
        }
    }
    return inv;
}

// inversion_count(a) is the number of pairs i < j with a[j] < a[i]. T needs a strict weak order <
// (equal elements are not inversions). Preconditions: |a| < 2^30. Time O(n log n), extra space O(n).
template <class T>
long long inversion_count(const std::vector<T> &a) {
    int n = a.size();
    std::vector<T> cur = a;
    std::vector<T> tmp = a;
    long long inv = 0;
    for (int w = 1; w < n; w *= 2) {
        for (int lo = 0; lo < n; lo += 2 * w) {
            int mid = lo + w < n ? lo + w : n;
            int hi = lo + 2 * w < n ? lo + 2 * w : n;
            inv += inversion_merge_runs(cur, tmp, lo, mid, hi);
        }
        cur = tmp;
    }
    return inv;
}

} // namespace cp
