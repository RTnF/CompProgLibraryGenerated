#include "../experiments/library/cpp/template/small_template.hpp"

#include "../library/string/lcp_array.hpp"
#include "../library/string/suffix_array.hpp"
#include "../library/string/z_algorithm.hpp"

template <class Sequence>
std::vector<int> naive_suffix_array(const Sequence& s) {
    std::vector<int> sa(s.size());
    std::iota(sa.begin(), sa.end(), 0);
    std::sort(sa.begin(), sa.end(), [&](int i, int j) {
        return std::lexicographical_compare(s.begin() + i, s.end(), s.begin() + j, s.end());
    });
    return sa;
}

template <class Sequence>
int common_prefix(const Sequence& s, std::size_t i, std::size_t j) {
    int h = 0;
    while (i < s.size() && j < s.size() && s[i] == s[j]) {
        i++;
        j++;
        h++;
    }
    return h;
}

template <class Sequence>
void check_prefixes(const Sequence& s, const std::vector<int>& sa) {
    std::vector<int> z;
    std::vector<int> lcp;
    for (int i = 0; i < static_cast<int>(s.size()); i++) {
        z.push_back(common_prefix(s, 0, i));
        if (i > 0) {
            lcp.push_back(common_prefix(s, sa[i - 1], sa[i]));
        }
    }
    assert(cp::z_algorithm(s) == z);
    if (!s.empty()) {
        assert(cp::lcp_array(s, sa) == lcp);
    }
}

void check_small_alphabet(const std::vector<int>& s, int upper) {
    const auto expected = naive_suffix_array(s);
    assert(cp::suffix_array(s, upper) == expected);
    assert(cp::suffix_array(s) == expected);
    check_prefixes(s, expected);
}

void exhaustive(std::vector<int>& s, int remaining) {
    check_small_alphabet(s, 2);
    if (remaining == 0) {
        return;
    }
    for (int symbol = 0; symbol < 3; symbol++) {
        s.push_back(symbol);
        exhaustive(s, remaining - 1);
        s.pop_back();
    }
}

template <class T>
void check_integers(std::mt19937_64& random) {
    const std::vector<T> alphabet = {
        std::numeric_limits<T>::min(), static_cast<T>(1),
        std::numeric_limits<T>::max(), static_cast<T>(0), static_cast<T>(8)
    };
    for (int trial = 0; trial < 1000; trial++) {
        std::vector<T> s(random() % 128);
        for (T& symbol : s) {
            symbol = alphabet[random() % alphabet.size()];
        }
        const auto expected = naive_suffix_array(s);
        assert(cp::suffix_array<T>(s) == expected);
        check_prefixes(s, expected);
    }
}

void check_bytes(std::mt19937_64& random) {
    for (int trial = 0; trial < 2000; trial++) {
        std::string s(random() % 96, '\0');
        for (char& symbol : s) {
            symbol = static_cast<char>(random());
        }
        std::vector<unsigned int> bytes;
        for (unsigned char symbol : s) {
            bytes.push_back(symbol);
        }
        const auto expected = naive_suffix_array(bytes);
        assert(cp::suffix_array(s) == expected);
        check_prefixes(s, expected);
    }
    const std::string binary("\x80\x00\xFF\x80\x00\xFF\x80", 7);
    const std::vector<int> expected = {4, 1, 6, 3, 0, 5, 2};
    assert(cp::suffix_array(binary) == expected);
    check_prefixes(binary, expected);
}

void check_large_repetitions() {
    const int n = 400000;
    const std::string s(n, 'a');
    const auto sa = cp::suffix_array(s);
    const auto lcp = cp::lcp_array(s, sa);
    const auto z = cp::z_algorithm(s);
    assert(sa.size() == n);
    assert(lcp.size() == n - 1);
    assert(z.size() == n);
    for (int i = 0; i < n; i++) {
        assert(sa[i] == n - 1 - i);
        assert(z[i] == n - i);
        if (i > 0) {
            assert(lcp[i - 1] == i);
        }
    }

    std::vector<int> alternating(n);
    for (int i = 0; i < n; i++) {
        alternating[i] = i % 2;
    }
    const auto alternating_sa = cp::suffix_array(alternating, 1);
    assert(alternating_sa.size() == n);
    for (int i = 0; i < n / 2; i++) {
        assert(alternating_sa[i] == n - 2 - 2 * i);
        assert(alternating_sa[i + n / 2] == n - 1 - 2 * i);
    }
}

int main() {
    assert(cp::suffix_array(std::string()).empty());
    assert(cp::z_algorithm(std::string()).empty());
    std::vector<int> s;
    exhaustive(s, 10);
    check_small_alphabet({0, 100003, 0, 100002, 100003, 0}, 100003);

    std::mt19937_64 random(1761048243);
    check_integers<int>(random);
    check_integers<unsigned int>(random);
    check_integers<ll>(random);
    check_integers<ull>(random);
    check_integers<long long>(random);
    check_integers<unsigned long long>(random);
    check_bytes(random);
    check_large_repetitions();
}
