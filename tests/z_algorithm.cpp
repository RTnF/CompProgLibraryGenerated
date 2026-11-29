#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/string/z_algorithm.hpp"

template <class Sequence>
void check_z(const Sequence& s) {
    const int n = s.size();
    const auto z = cp::z_algorithm(s);
    assert(z.size() == s.size());
    for (int i = 0; i < n; i++) {
        int expected = 0;
        while (i + expected < n && s[expected] == s[i + expected]) {
            expected++;
        }
        assert(z[i] == expected);
    }
}

template <class T>
void check_integers(std::mt19937_64& rng) {
    const T alphabet[] = {std::numeric_limits<T>::min(), 0, 1, std::numeric_limits<T>::max()};
    for (int n = 0; n < 100; n++) {
        std::vector<T> s(n);
        for (T& x : s) {
            x = alphabet[rng() % std::size(alphabet)];
        }
        check_z(s);
    }
}

int main() {
    for (int n = 0, limit = 1; n <= 8; n++, limit *= 3) {
        for (int code = 0; code < limit; code++) {
            std::string s(n, '\0');
            int digits = code;
            for (char& x : s) {
                constexpr char alphabet[] = {'\0', '\x80', '\xFF'};
                x = alphabet[digits % 3];
                digits /= 3;
            }
            check_z(s);
        }
    }

    std::mt19937_64 rng(702);
    check_integers<int>(rng);
    check_integers<unsigned int>(rng);
    check_integers<ll>(rng);
    check_integers<ull>(rng);
    check_integers<long long>(rng);
    check_integers<unsigned long long>(rng);

    const int n = 400000;
    const auto z = cp::z_algorithm(std::string(n, 'a'));
    assert(z.size() == n);
    for (int i = 0; i < n; i++) {
        assert(z[i] == n - i);
    }
}
