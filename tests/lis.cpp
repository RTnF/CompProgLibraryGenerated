#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/array/lis.hpp"
#include <cassert>
#include <climits>
#include <random>
#include <set>
#include <string>
#include <vector>

// Independent oracle: enumerate every subset of indices, keep the strictly increasing ones of maximal length and
// collect, for each position, the indices that occur there.
template <class T> std::vector<std::vector<int>> oracle(const std::vector<T> &a) {
    const int n = static_cast<int>(a.size());
    int best = 0;
    std::vector<std::set<int>> pos(n + 1);
    for (int mask = 0; mask < (1 << n); ++mask) {
        std::vector<int> ix;
        for (int i = 0; i < n; ++i)
            if (mask >> i & 1) ix.push_back(i);
        bool ok = true;
        for (size_t j = 1; j < ix.size(); ++j)
            if (!(a[ix[j - 1]] < a[ix[j]])) ok = false;
        if (!ok) continue;
        const int len = static_cast<int>(ix.size());
        if (len > best) {
            best = len;
            for (auto &s : pos) s.clear();
        }
        if (len == best)
            for (int j = 0; j < len; ++j) pos[j].insert(ix[j]);
    }
    std::vector<std::vector<int>> ret(best);
    for (int j = 0; j < best; ++j) ret[j].assign(pos[j].begin(), pos[j].end());
    return ret;
}

// The rows of a correct result: sizes add up to at most n, each row increasing with non-increasing values, and the
// fronts (and the backs) form an increasing subsequence of length L.
template <class T> void check_shape(const std::vector<T> &a, const std::vector<std::vector<int>> &r) {
    size_t total = 0;
    for (const auto &row : r) {
        assert(!row.empty());
        total += row.size();
        for (size_t p = 1; p < row.size(); ++p) {
            assert(row[p - 1] < row[p]);
            assert(!(a[row[p - 1]] < a[row[p]]));
        }
    }
    assert(total <= a.size());
    for (size_t j = 1; j < r.size(); ++j) {
        assert(r[j - 1].front() < r[j].front() && a[r[j - 1].front()] < a[r[j].front()]);
        assert(r[j - 1].back() < r[j].back() && a[r[j - 1].back()] < a[r[j].back()]);
    }
}

int main() {
    // Every vector over {0, 1, 2, 3} of length at most 6.
    for (int n = 0; n <= 6; ++n) {
        std::vector<int> v(n, 0);
        for (;;) {
            const auto r = cp::lis(v);
            assert(r == oracle(v));
            check_shape(v, r);
            int index = 0;
            while (index < n && ++v[index] == 4) v[index++] = 0;
            if (index == n) break;
        }
    }
    // Random vectors of length up to 12, several value ranges and element types.
    std::mt19937 random(20261203);
    for (int t = 0; t < 1500; ++t) {
        const int n = static_cast<int>(random() % 13);
        const int range = 1 + static_cast<int>(random() % 20);
        std::vector<long long> a(n);
        for (auto &x : a) x = static_cast<long long>(random() % range) - range / 2;
        assert(cp::lis(a) == oracle(a));
        std::vector<std::string> s(n);
        for (int i = 0; i < n; ++i) s[i] = std::string(1, static_cast<char>('a' + a[i] + range / 2));
        assert(cp::lis(s) == oracle(s));
    }
    // Extreme values.
    {
        const std::vector<int> a = {INT_MAX, INT_MIN, 0, INT_MAX, INT_MIN};
        assert(cp::lis(a) == oracle(a));
    }
    // Large inputs: increasing, decreasing, constant and random.
    {
        const int n = 200000;
        std::vector<int> inc(n), dec(n), con(n, 7), rnd(n);
        for (int i = 0; i < n; ++i) {
            inc[i] = i;
            dec[i] = n - i;
            rnd[i] = static_cast<int>(random() % 1000000);
        }
        auto r = cp::lis(inc);
        assert(static_cast<int>(r.size()) == n);
        for (int i = 0; i < n; ++i) assert(r[i] == std::vector<int>{i});
        r = cp::lis(dec);
        assert(r.size() == 1 && static_cast<int>(r[0].size()) == n);
        r = cp::lis(con);
        assert(r.size() == 1 && static_cast<int>(r[0].size()) == n);
        r = cp::lis(rnd);
        check_shape(rnd, r);
    }
    return 0;
}
