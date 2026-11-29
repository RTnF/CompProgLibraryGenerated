#pragma once
#include <algorithm>
#include <string>
#include <vector>

namespace cp {
namespace suffix_array_detail {

// S-type suffixes are smaller than the suffix starting one position later.
// The final symbol is the unique sentinel, smaller than every input symbol.
inline std::vector<bool> s_types(const std::vector<int>& text) {
    int n = text.size();
    std::vector<bool> type(n, false);
    type[n - 1] = true;
    for (int i = n - 2; i >= 0; i--) {
        type[i] = text[i] < text[i + 1] ||
                  (text[i] == text[i + 1] && type[i + 1]);
    }
    return type;
}

// Place the supplied LMS suffixes at the ends of their buckets.
inline std::vector<int> seed_buckets(const std::vector<int>& text,
                                     const std::vector<int>& boundaries,
                                     const std::vector<int>& lms) {
    int n = text.size();
    int m = lms.size();
    std::vector<int> sa(n, -1);
    std::vector<int> tail = boundaries;
    for (int q = m - 1; q >= 0; q--) {
        int i = lms[q];
        int c = text[i];
        tail[c + 1]--;
        sa[tail[c + 1]] = i;
    }
    return sa;
}

// Induce L-type predecessors toward the right.
inline void induce_l(const std::vector<int>& text, const std::vector<bool>& type,
                      const std::vector<int>& boundaries, std::vector<int>& sa) {
    int n = text.size();
    std::vector<int> head = boundaries;
    for (int q = 0; q < n; q++) {
        int i = sa[q] - 1;
        if (i >= 0 && !type[i]) {
            int c = text[i];
            sa[head[c]] = i;
            head[c]++;
        }
    }
}

// Induce S-type predecessors toward the left.
inline void induce_s(const std::vector<int>& text, const std::vector<bool>& type,
                      const std::vector<int>& boundaries, std::vector<int>& sa) {
    int n = text.size();
    std::vector<int> tail = boundaries;
    for (int q = n - 1; q >= 0; q--) {
        int i = sa[q] - 1;
        if (i >= 0 && type[i]) {
            int c = text[i];
            tail[c + 1]--;
            sa[tail[c + 1]] = i;
        }
    }
}

inline std::vector<int> induce(const std::vector<int>& text,
                               const std::vector<bool>& type,
                               const std::vector<int>& boundaries,
                               const std::vector<int>& lms) {
    std::vector<int> sa = seed_buckets(text, boundaries, lms);
    induce_l(text, type, boundaries, sa);
    induce_s(text, type, boundaries, sa);
    return sa;
}

// Compare two LMS substrings, including their terminating LMS symbols.
inline bool same_lms(const std::vector<int>& text,
                     int a, int a_end, int b, int b_end) {
    int distance = a_end - a;
    if (distance != b_end - b) {
        return false;
    }
    for (int d = 0; d <= distance; d++) {
        if (text[a + d] != text[b + d]) {
            return false;
        }
    }
    return true;
}

inline int lms_end(const std::vector<int>& lms, int id) {
    int m = lms.size();
    if (id + 1 < m) {
        return lms[id + 1];
    }
    return lms[id];
}

inline std::vector<int> bucket_boundaries(const std::vector<int>& text, int upper) {
    int n = text.size();
    std::vector<int> boundaries(upper + 2, 0);
    for (int i = 0; i < n; i++) {
        boundaries[text[i] + 1]++;
    }
    for (int i = 1; i < upper + 2; i++) {
        boundaries[i] += boundaries[i - 1];
    }
    return boundaries;
}

inline std::vector<int> lms_positions(const std::vector<bool>& type, std::vector<int>& lms_id) {
    int n = type.size();
    std::vector<int> lms;
    for (int i = 1; i < n; i++) {
        if (!type[i - 1] && type[i]) {
            lms_id[i] = lms.size();
            lms.push_back(i);
        }
    }
    return lms;
}

inline std::vector<int> collect_lms(const std::vector<int>& sa, const std::vector<int>& lms_id) {
    int n = sa.size();
    std::vector<int> order;
    for (int q = 0; q < n; q++) {
        int i = sa[q];
        if (i >= 0 && lms_id[i] >= 0) {
            order.push_back(i);
        }
    }
    return order;
}

inline bool equal_lms(const std::vector<int>& text, const std::vector<int>& lms,
                      const std::vector<int>& lms_id, int a, int b) {
    int ae = lms_end(lms, lms_id[a]);
    int be = lms_end(lms, lms_id[b]);
    return same_lms(text, a, ae, b, be);
}

inline std::vector<int> name_lms(const std::vector<int>& text,
                                const std::vector<int>& order,
                                const std::vector<int>& lms,
                                const std::vector<int>& lms_id, int& name) {
    int m = lms.size();
    std::vector<int> reduced(m, 0);
    name = 0;
    for (int q = 0; q < m; q++) {
        int i = order[q];
        int id = lms_id[i];
        if (q > 0) {
            int last = order[q - 1];
            bool equal = equal_lms(text, lms, lms_id, last, i);
            if (!equal) {
                name++;
            }
        }
        reduced[id] = name;
    }

    return reduced;
}

inline std::vector<int> reorder_lms(const std::vector<int>& lms,
                                   const std::vector<int>& reduced_sa) {
    int m = lms.size();
    std::vector<int> ordered_lms(m);
    for (int i = 0; i < m; i++) {
        ordered_lms[i] = lms[reduced_sa[i]];
    }
    return ordered_lms;
}

// SA-IS on a sequence ending in zero whose earlier symbols are in [1, upper].
inline std::vector<int> sort_suffixes(const std::vector<int>& text, int upper) {
    int n = text.size();
    if (n == 1) {
        return std::vector<int>(1, 0);
    }
    std::vector<bool> type = s_types(text);
    std::vector<int> boundaries = bucket_boundaries(text, upper);
    std::vector<int> lms_id(n, -1);
    std::vector<int> lms = lms_positions(type, lms_id);

    // The first induced pass orders LMS substrings. Name them in that
    // order and recursively sort the suffixes of the sequence of names.
    std::vector<int> sa = induce(text, type, boundaries, lms);
    std::vector<int> order = collect_lms(sa, lms_id);
    int name = 0;
    std::vector<int> reduced = name_lms(text, order, lms, lms_id, name);
    std::vector<int> reduced_sa = sort_suffixes(reduced, name);
    std::vector<int> ordered_lms = reorder_lms(lms, reduced_sa);
    return induce(text, type, boundaries, ordered_lms);
}

inline std::vector<int> drop_sentinel(const std::vector<int>& with_sentinel) {
    int n = with_sentinel.size() - 1;
    std::vector<int> answer(n);
    for (int i = 0; i < n; i++) {
        answer[i] = with_sentinel[i + 1];
    }
    return answer;
}

inline std::vector<int> without_sentinel(const std::vector<int>& text, int upper) {
    std::vector<int> with_sentinel = sort_suffixes(text, upper);
    return drop_sentinel(with_sentinel);
}

}  // namespace suffix_array_detail

// 0 <= upper <= 100000000, and every character is in [0, upper].
inline std::vector<int> suffix_array(const std::vector<int>& s, int upper) {
    int n = s.size();
    if (n == 0) {
        return std::vector<int>();
    }
    std::vector<int> text(n + 1, 0);
    for (int i = 0; i < n; i++) {
        text[i] = s[i] + 1;
    }
    return suffix_array_detail::without_sentinel(text, upper + 1);
}

// Byte order is the unsigned order used by std::string comparisons.
inline std::vector<int> suffix_array(const std::string& s) {
    int n = s.size();
    std::vector<int> text(n + 1, 0);
    for (int i = 0; i < n; i++) {
        int byte = s[i];
        if (byte < 0) {
            byte += 256;
        }
        text[i] = byte + 1;
    }
    return suffix_array_detail::without_sentinel(text, 256);
}

// Comparison-based coordinate compression works for the full range of T.
template <class T>
inline std::vector<int> suffix_array(const std::vector<T>& s) {
    int n = s.size();
    std::vector<T> alphabet = s;
    std::sort(alphabet.begin(), alphabet.end());
    alphabet.erase(std::unique(alphabet.begin(), alphabet.end()), alphabet.end());
    std::vector<int> text(n + 1, 0);
    for (int i = 0; i < n; i++) {
        int rank = std::lower_bound(alphabet.begin(), alphabet.end(), s[i]) - alphabet.begin();
        text[i] = rank + 1;
    }
    int upper = alphabet.size();
    return suffix_array_detail::without_sentinel(text, upper);
}
}  // namespace cp
