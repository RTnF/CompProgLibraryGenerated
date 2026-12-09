#pragma once
#include <string>
#include <vector>

namespace cp {

// Aho-Corasick automaton over the symbols 0..sigma-1.
// AhoCorasick(sigma, patterns) builds the trie of the patterns with complete transitions and failure links.
// count_all(text)[id] is the number of positions where patterns[id] occurs in text (overlapping occurrences
// count separately; an empty pattern occurs at all |text| + 1 positions; equal patterns get equal counts).
// The std::string overloads use the symbols c - base for the characters c.
// Preconditions: every symbol is in [0, sigma); the total pattern length and |text| are below 2^30.
// Time: construction O(sigma * (1 + total pattern length)), count_all O(|text| + total pattern length + #patterns).
class AhoCorasick {
  int sigma;
  char base;
  std::vector<std::vector<int>> next;
  std::vector<int> fail;
  std::vector<int> order;
  std::vector<int> node_of;

  // Insert one pattern into the trie (missing transitions are -1) and record its node.
  void add(const std::vector<int> &p) {
    int v = 0;
    for (int c : p) {
      if (next[v][c] == -1) {
        next[v][c] = next.size();
        next.push_back(std::vector<int>(sigma, -1));
        fail.push_back(0);
      }
      v = next[v][c];
    }
    node_of.push_back(v);
  }

  // Complete the row of v (its failure link is final): queue its children and set their failure links.
  void link_row(int v) {
    for (int c = 0; c < sigma; c++) {
      int u = next[v][c];
      int w = next[fail[v]][c];
      if (u == -1) {
        next[v][c] = w;
      } else {
        fail[u] = w;
        order.push_back(u);
      }
    }
  }

  // Breadth-first over the trie: the root row first, then every queued node in order.
  void link() {
    order.push_back(0);
    for (int c = 0; c < sigma; c++) {
      int u = next[0][c];
      if (u == -1) {
        next[0][c] = 0;
      } else {
        order.push_back(u);
      }
    }
    for (int i = 1; i < (int)order.size(); i++) link_row(order[i]);
  }

  void build(const std::vector<std::vector<int>> &patterns) {
    next.push_back(std::vector<int>(sigma, -1));
    fail.push_back(0);
    for (const auto &p : patterns) add(p);
    link();
  }

  static std::vector<int> symbols(const std::string &s, char base) {
    std::vector<int> r(s.size());
    for (int i = 0; i < (int)s.size(); i++) r[i] = s[i] - base;
    return r;
  }

public:
  AhoCorasick(int sigma_, const std::vector<std::vector<int>> &patterns) : sigma(sigma_), base(0) { build(patterns); }

  AhoCorasick(const std::vector<std::string> &patterns, char base_, int sigma_) : sigma(sigma_), base(base_) {
    std::vector<std::vector<int>> p;
    for (const auto &s : patterns) p.push_back(symbols(s, base));
    build(p);
  }

  std::vector<long long> count_all(const std::vector<int> &text) const {
    std::vector<long long> visits(next.size(), 0);
    int v = 0;
    visits[0]++;
    for (int c : text) {
      v = next[v][c];
      visits[v]++;
    }
    for (int i = (int)order.size() - 1; i > 0; i--) {
      int u = order[i];
      visits[fail[u]] += visits[u];
    }
    std::vector<long long> res(node_of.size());
    for (int id = 0; id < (int)node_of.size(); id++) res[id] = visits[node_of[id]];
    return res;
  }

  std::vector<long long> count_all(const std::string &text) const { return count_all(symbols(text, base)); }
};

} // namespace cp
