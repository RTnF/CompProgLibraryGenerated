#pragma once
#include <utility>
#include <vector>
#include "scc.hpp"

namespace cp {

// 2-SAT (the AtCoder Library's two_sat contract). TwoSat(n) has variables x_0, ..., x_{n-1};
// add_clause(i, f, j, g) adds the clause (x_i == f) || (x_j == g); satisfiable() decides whether some assignment
// satisfies every clause added so far, and when it returns true, answer() is such an assignment.
// Vertex 2k of the implication graph is the literal x_k == false, vertex 2k + 1 the literal x_k == true.
// Preconditions: 0 <= n, every i, j in [0, n), 2 n + 2 (number of clauses) < 2^31. answer() is meaningful after a
// satisfiable() call that returned true.
// Time: add_clause O(1) amortized, satisfiable O(n + m) for m clauses, answer O(n).
class TwoSat {
  int n_;
  std::vector<std::pair<int, int>> edges_;
  std::vector<bool> answer_;

public:
  explicit TwoSat(int n) : n_(n), edges_(), answer_(n) {}
  void add_clause(int i, bool f, int j, bool g) {
    edges_.emplace_back(2 * i + (f ? 0 : 1), 2 * j + (g ? 1 : 0));
    edges_.emplace_back(2 * j + (g ? 0 : 1), 2 * i + (f ? 1 : 0));
  }
  bool satisfiable() {
    std::vector<std::vector<int>> groups = scc(2 * n_, edges_);
    int k = groups.size();
    std::vector<int> id(2 * n_, 0);
    for (int c = 0; c < k; c++) {
      int len = groups[c].size();
      for (int t = 0; t < len; t++) {
        id[groups[c][t]] = c;
      }
    }
    for (int i = 0; i < n_; i++) {
      if (id[2 * i] == id[2 * i + 1]) {
        return false;
      }
      answer_[i] = id[2 * i] < id[2 * i + 1];
    }
    return true;
  }
  std::vector<bool> answer() const { return answer_; }
};

} // namespace cp
