#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/string/aho_corasick.hpp"
#include <cassert>
#include <random>
#include <string>
#include <vector>

// Independent oracle: count the end positions where the pattern matches.
static long long naive(const std::vector<int> &p, const std::vector<int> &text) {
    long long e = 0;
    for (int end = (int)p.size(); end <= (int)text.size(); end++)
        if (std::equal(p.begin(), p.end(), text.begin() + end - p.size())) e++;
    return e;
}

int main() {
    // Fixed cases: no patterns, the empty pattern, duplicates, overlaps.
    {
        cp::AhoCorasick ac(3, std::vector<std::vector<int>>{});
        assert(ac.count_all(std::vector<int>{0, 1, 2}).empty());
    }
    {
        cp::AhoCorasick ac(2, {{}, {0}, {0, 0}, {0}, {1, 0, 1}});
        std::vector<long long> want = {6, 3, 1, 3, 0};
        assert(ac.count_all(std::vector<int>{0, 0, 1, 1, 0}) == want);
        std::vector<long long> empty_text = {1, 0, 0, 0, 0};
        assert(ac.count_all(std::vector<int>{}) == empty_text);
    }
    {
        cp::AhoCorasick ac(std::vector<std::string>{"he", "she", "his", "hers", "", "s"}, 'a', 26);
        std::vector<long long> want = {2, 2, 0, 1, 11, 3};
        assert(ac.count_all(std::string("ushersheis")) == want);
    }
    {
        cp::AhoCorasick ac(std::vector<std::string>{"11", "0"}, '0', 2);
        std::vector<long long> want = {2, 1};
        assert(ac.count_all(std::string("11101")) == want);
    }
    // Random cases against the oracle, both overloads.
    std::mt19937 rng(6081);
    for (int trial = 0; trial < 3000; ++trial) {
        int sigma = 1 + rng() % 6;
        std::vector<std::vector<int>> patterns(rng() % 20);
        for (auto &p : patterns) {
            p.resize(rng() % 7);
            for (auto &x : p) x = rng() % sigma;
        }
        std::vector<int> text(rng() % 60);
        for (auto &x : text) x = rng() % sigma;
        cp::AhoCorasick ac(sigma, patterns);
        auto got = ac.count_all(text);
        assert(got.size() == patterns.size());
        for (int id = 0; id < (int)patterns.size(); id++) assert(got[id] == naive(patterns[id], text));
        std::vector<std::string> sp;
        for (auto &p : patterns) {
            std::string s;
            for (int x : p) s += char('a' + x);
            sp.push_back(s);
        }
        std::string st;
        for (int x : text) st += char('a' + x);
        cp::AhoCorasick as(sp, 'a', sigma);
        assert(as.count_all(st) == got);
    }
    // A larger instance: 2000 patterns, text of length 200000.
    {
        int sigma = 4;
        std::vector<std::vector<int>> patterns(2000);
        for (auto &p : patterns) {
            p.resize(1 + rng() % 10);
            for (auto &x : p) x = rng() % sigma;
        }
        std::vector<int> text(200000);
        for (auto &x : text) x = rng() % sigma;
        cp::AhoCorasick ac(sigma, patterns);
        auto got = ac.count_all(text);
        for (int id = 0; id < 50; id++) assert(got[id] == naive(patterns[id], text));
    }
    return 0;
}
