#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/tree/tree_isomorphism.hpp"
#include <algorithm>
#include <cassert>
#include <numeric>
#include <random>
#include <string>
#include <vector>

// Oracle: the canonical bracket strings.
std::string code(const std::vector<std::vector<int>> &kids, int v) {
    std::vector<std::string> c;
    for (int x : kids[v]) c.push_back(code(kids, x));
    std::sort(c.begin(), c.end());
    std::string s = "(";
    for (auto &x : c) s += x;
    return s + ")";
}

void check(const std::vector<int> &parent) {
    int n = parent.size();
    std::vector<std::vector<int>> kids(n);
    for (int v = 0; v < n; v++)
        if (parent[v] >= 0) kids[parent[v]].push_back(v);
    std::vector<int> num = cp::tree_isomorphism(parent);
    assert((int)num.size() == n);
    std::vector<std::string> s(n);
    for (int v = 0; v < n; v++) s[v] = code(kids, v);
    for (int u = 0; u < n; u++)
        for (int v = 0; v < n; v++) assert((num[u] == num[v]) == (s[u] == s[v]));
}

int main() {
    std::mt19937_64 rng(20261212);
    check({});
    check({-1});
    check({-1, 0, 0, -1, 3, 3});
    // all forests on at most 5 vertices with parent[v] < v
    for (int n = 1; n <= 5; n++) {
        std::vector<int> p(n, -1);
        while (true) {
            check(p);
            int i = n - 1;
            while (i >= 0 && p[i] == i - 1) p[i--] = -1;
            if (i < 0) break;
            p[i]++;
        }
    }
    for (int it = 0; it < 1500; it++) { // random forests, random labels
        int n = rng() % 40 + 1;
        std::vector<int> label(n), p(n, -1);
        std::iota(label.begin(), label.end(), 0);
        std::shuffle(label.begin(), label.end(), rng);
        for (int i = 1; i < n; i++)
            if (rng() % 8) p[label[i]] = label[it % 2 ? i - 1 - rng() % std::min(i, 4) : rng() % i];
        check(p);
    }
    for (int shape = 0; shape < 3; shape++) { // a path, a star, a complete binary tree
        int n = 200000;
        std::vector<int> p(n, -1);
        for (int v = 1; v < n; v++) p[v] = shape == 0 ? v - 1 : shape == 1 ? 0 : (v - 1) / 2;
        std::vector<int> num = cp::tree_isomorphism(p);
        if (shape == 0)
            for (int v = 1; v < n; v++) assert(num[v] != num[v - 1]);
        if (shape == 1) assert(num[1] == num[n - 1] && num[0] != num[1]);
    }
}
