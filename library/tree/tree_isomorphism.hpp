#pragma once
#include <algorithm>
#include <map>
#include <vector>

namespace cp {

// Numbers for sequences: equal sequences get the same number, and different ones get different numbers (a trie; the
// empty sequence is 0). The elements of the sequences are in [0, n), and the numbers times n fit in long long.
// O(log k) time for an element, k: the number of the nodes of the trie.
class SequenceNumbers {
  long long n_;
  std::map<long long, int> next_; // (the number of a sequence) n + (an element) -> the number of the longer sequence

  int append(int s, int x) {
    long long key = s * n_ + x;
    int r = next_.size();
    r++;
    auto it = next_.lower_bound(key);
    if (!(it == next_.end()) && it->first == key) {
      r = it->second;
    } else {
      next_[key] = r;
    }
    return r;
  }

public:
  explicit SequenceNumbers(int n) : n_(n) {}

  int number(const std::vector<int> &seq) {
    int s = 0;
    for (int x : seq) {
      s = append(s, x);
    }
    return s;
  }
};

// Numbers num[v] of the vertices of a rooted forest: num[u] = num[v] if and only if the subtrees of u and v are
// isomorphic (as rooted trees, the children are not ordered). parent[v] is the parent of v, -1 for a root.
// O(n log n) time, O(n) space. Preconditions: parent[v] < n, parent is acyclic, n < 2^31 - 1.
inline std::vector<int> tree_isomorphism(const std::vector<int> &parent) {
  int n = parent.size();
  std::vector<int> rest(n, 0); // the number of the children that have no number yet
  for (int v = 0; v < n; v++) {
    if (parent[v] >= 0) {
      rest[parent[v]]++;
    }
  }
  std::vector<int> order;
  for (int v = 0; v < n; v++) {
    if (rest[v] == 0) {
      order.push_back(v);
    }
  }
  SequenceNumbers numbers(n + 1);
  std::vector<std::vector<int>> below(n); // the numbers of the children
  std::vector<int> num(n, 0);
  int i = 0;
  while (i < (int)order.size()) {
    int v = order[i];
    std::vector<int> seq = below[v];
    std::sort(seq.begin(), seq.end());
    num[v] = numbers.number(seq);
    int p = parent[v];
    if (p >= 0) {
      below[p].push_back(num[v]);
      rest[p]--;
      if (rest[p] == 0) {
        order.push_back(p);
      }
    }
    i++;
  }
  return num;
}

} // namespace cp
