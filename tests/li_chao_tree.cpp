#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/segment_tree/li_chao_tree.hpp"
template <class T> void run(int iters, unsigned seed) {
    std::mt19937_64 rng(seed);
    {
        cp::LiChaoTree<T> t(std::vector<T>{});
        t.add_line(1, 2);  // no coordinates: nothing to query
    }
    for (int it = 0; it < iters; it++) {
        int n = 1 + rng() % 12;
        std::vector<T> xs;
        T x = (T)(rng() % 7) - 10;
        for (int i = 0; i < n; i++) { x += 1 + rng() % 4; xs.push_back(x); }
        cp::LiChaoTree<T> t(xs);
        std::vector<std::pair<T, T>> lines;
        for (int q = 0; q < 30; q++) {
            if (rng() % 2) {
                T a = (T)(rng() % 11) - 5, b = (T)(rng() % 21) - 10;
                t.add_line(a, b);
                lines.push_back({a, b});
            } else {
                int i = rng() % n;
                T best = std::numeric_limits<T>::max();
                for (auto [a, b] : lines) best = std::min(best, a * xs[i] + b);
                assert(t.get_min(i) == best);
            }
        }
    }
}
int main() {
    run<long long>(3000, 7);
    run<int>(1000, 11);
    puts("PASS");
}
