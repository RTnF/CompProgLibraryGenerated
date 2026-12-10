#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/geometry/rectangle_union_area.hpp"
#include <cassert>
#include <random>
#include <vector>

template <class T> void check(std::mt19937_64 &rng) {
    int n = rng() % 12, w = rng() % 12 + 1;
    std::vector<T> x1(n), y1(n), x2(n), y2(n);
    for (int i = 0; i < n; i++) {
        auto pick = [&](T &a, T &b) {
            a = (T)(rng() % w) - 5;
            b = (T)(rng() % w) - 5;
            if (a > b) std::swap(a, b);
        };
        pick(x1[i], x2[i]);
        pick(y1[i], y2[i]);
    }
    // Oracle: the unit cells.
    T cells = 0;
    for (T x = -5; x < 8; x++)
        for (T y = -5; y < 8; y++) {
            bool in = false;
            for (int i = 0; i < n; i++)
                if (x1[i] <= x && x < x2[i] && y1[i] <= y && y < y2[i]) in = true;
            cells += in;
        }
    assert(cp::rectangle_union_area(x1, y1, x2, y2) == cells);
}

int main() {
    std::mt19937_64 rng(20261210);
    for (int it = 0; it < 3000; it++) {
        check<long long>(rng);
        check<int>(rng);
    }
    using V = std::vector<long long>;
    assert(cp::rectangle_union_area(V{}, V{}, V{}, V{}) == 0);
    const long long B = 1000000000;
    assert(cp::rectangle_union_area(V{-B, 0}, V{-B, 0}, V{B, B}, V{0, B}) == 3 * B * B);
    // Disjoint and nested rectangles.
    int n = 100000;
    V x1, y1, x2, y2;
    for (int i = 0; i < n; i++) {
        x1.push_back(i), x2.push_back(2 * n - i);
        y1.push_back(i), y2.push_back(2 * n - i);
        x1.push_back(3 * n + 2 * i), x2.push_back(3 * n + 2 * i + 1);
        y1.push_back(-i), y2.push_back(5);
    }
    assert(cp::rectangle_union_area(x1, y1, x2, y2) == 4LL * n * n + 5LL * n + (long long)n * (n - 1) / 2);
}
