#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/string/lcp_array.hpp"

template <class Sequence, class Less>
void check_lcp(const Sequence& s, Less suffix_less) {
    const int n = s.size();
    std::vector<int> sa(n);
    std::iota(sa.begin(), sa.end(), 0);
    std::sort(sa.begin(), sa.end(), suffix_less);

    const auto lcp = cp::lcp_array(s, sa);
    assert(lcp.size() == s.size() - 1);
    for (int r = 0; r + 1 < n; r++) {
        const int i = sa[r], j = sa[r + 1];
        int expected = 0;
        while (i + expected < n && j + expected < n && s[i + expected] == s[j + expected]) {
            expected++;
        }
        assert(lcp[r] == expected);
    }
}

template <class T>
void check_integers(std::mt19937_64& rng) {
    const T alphabet[] = {std::numeric_limits<T>::min(), 0, 1, std::numeric_limits<T>::max()};
    for (int n = 1; n < 150; n++) {
        std::vector<T> s(n);
        for (T& x : s) {
            x = alphabet[rng() % std::size(alphabet)];
        }
        check_lcp(s, [&](int i, int j) {
            return std::lexicographical_compare(s.begin() + i, s.end(), s.begin() + j, s.end());
        });
    }
}

int main() {
    for (int n = 1, limit = 3; n <= 8; n++, limit *= 3) {
        for (int code = 0; code < limit; code++) {
            std::string s(n, '\0');
            int digits = code;
            for (char& x : s) {
                constexpr char alphabet[] = {'\0', '\x7F', '\xFF'};
                x = alphabet[digits % 3];
                digits /= 3;
            }
            check_lcp(s, [&](int i, int j) {
                return std::string_view(s).substr(i) < std::string_view(s).substr(j);
            });
        }
    }

    std::mt19937_64 rng(703);
    check_integers<int>(rng);
    check_integers<unsigned int>(rng);
    check_integers<ll>(rng);
    check_integers<ull>(rng);
    check_integers<long long>(rng);
    check_integers<unsigned long long>(rng);

    const int n = 400000;
    std::vector<int> sa(n);
    std::iota(sa.rbegin(), sa.rend(), 0);
    const auto lcp = cp::lcp_array(std::string(n, 'a'), sa);
    assert(lcp.size() == n - 1);
    for (int i = 0; i + 1 < n; i++) {
        assert(lcp[i] == i + 1);
    }
}
