#pragma once
#include <utility>
#include <vector>

namespace cp {

// A node of SequenceTreap. The node 0 is the empty tree.
struct SequenceNode {
  int left;
  int right;
  int size; // the number of the nodes of the subtree
  bool rev; // the subtree is to be reversed
  long long value;
  long long sum; // the sum of the subtree
  unsigned long long priority;

  SequenceNode(int s, long long x, unsigned long long p)
      : left(0), right(0), size(s), rev(false), value(x), sum(x), priority(p) {}
};

// Reverses the subtree t.
inline void sequence_toggle(std::vector<SequenceNode> &a, int t) {
  if (t != 0) {
    a[t].rev = !a[t].rev;
  }
}

// Passes the reversal of t != 0 on to the children.
inline void sequence_push(std::vector<SequenceNode> &a, int t) {
  if (a[t].rev) {
    int l = a[t].left;
    int r = a[t].right;
    a[t].left = r;
    a[t].right = l;
    a[t].rev = false;
    sequence_toggle(a, l);
    sequence_toggle(a, r);
  }
}

// The size and the sum of t != 0 from the children.
inline void sequence_update(std::vector<SequenceNode> &a, int t) {
  int l = a[t].left;
  int r = a[t].right;
  a[t].size = a[l].size + 1 + a[r].size;
  a[t].sum = a[l].sum + a[t].value + a[r].sum;
}

// Splits t into the first k elements and the others.
inline std::pair<int, int> sequence_split(std::vector<SequenceNode> &a, int t, int k) {
  if (t == 0) {
    return std::pair<int, int>(0, 0);
  }
  sequence_push(a, t);
  int l = a[t].left;
  int r = a[t].right;
  if (k <= a[l].size) {
    std::pair<int, int> p = sequence_split(a, l, k);
    a[t].left = p.second;
    sequence_update(a, t);
    return std::pair<int, int>(p.first, t);
  }
  std::pair<int, int> p = sequence_split(a, r, k - a[l].size - 1);
  a[t].right = p.first;
  sequence_update(a, t);
  return std::pair<int, int>(t, p.second);
}

// Concatenates l and r.
inline int sequence_merge(std::vector<SequenceNode> &a, int l, int r) {
  if (l == 0) {
    return r;
  }
  if (r == 0) {
    return l;
  }
  if (a[l].priority > a[r].priority) {
    sequence_push(a, l);
    int m = sequence_merge(a, a[l].right, r);
    a[l].right = m;
    sequence_update(a, l);
    return l;
  }
  sequence_push(a, r);
  int m = sequence_merge(a, l, a[r].left);
  a[r].left = m;
  sequence_update(a, r);
  return r;
}

// A sequence of integers with insertions, deletions, reversals of intervals and sums of intervals (a treap with the
// priorities of xorshift). size <= n: the number of the elements, i: 0-indexed.
// - insert(i, x): inserts x before the element i (0 <= i <= size). erase(i): deletes the element i (0 <= i < size).
// - reverse(l, r): reverses the elements of [l, r). sum(l, r): their sum (0 <= l <= r <= size).
// - get(i): the element i (0 <= i < size). size(): the number of the elements.
// Expected O(log n) time for an operation, O(q) space for q insertions in all (q < 2^31 - 1).
class SequenceTreap {
  std::vector<SequenceNode> a_;
  int root_;
  unsigned long long state_;

  // A new tree of one element.
  int make(long long x) {
    state_ ^= state_ << 13;
    state_ ^= state_ >> 7;
    state_ ^= state_ << 17;
    int t = a_.size();
    a_.push_back(SequenceNode(1, x, state_));
    return t;
  }

public:
  SequenceTreap() : root_(0), state_(88172645463325252ULL) { a_.push_back(SequenceNode(0, 0, 0)); }

  explicit SequenceTreap(const std::vector<long long> &v) : root_(0), state_(88172645463325252ULL) {
    a_.push_back(SequenceNode(0, 0, 0));
    for (long long x : v) {
      int t = make(x);
      root_ = sequence_merge(a_, root_, t);
    }
  }

  int size() const { return a_[root_].size; }

  void insert(int i, long long x) {
    std::pair<int, int> p = sequence_split(a_, root_, i);
    int t = make(x);
    int l = sequence_merge(a_, p.first, t);
    root_ = sequence_merge(a_, l, p.second);
  }

  void erase(int i) {
    std::pair<int, int> p = sequence_split(a_, root_, i);
    std::pair<int, int> q = sequence_split(a_, p.second, 1);
    root_ = sequence_merge(a_, p.first, q.second);
  }

  void reverse(int l, int r) {
    std::pair<int, int> p = sequence_split(a_, root_, r);
    std::pair<int, int> q = sequence_split(a_, p.first, l);
    sequence_toggle(a_, q.second);
    int t = sequence_merge(a_, q.first, q.second);
    root_ = sequence_merge(a_, t, p.second);
  }

  long long sum(int l, int r) {
    std::pair<int, int> p = sequence_split(a_, root_, r);
    std::pair<int, int> q = sequence_split(a_, p.first, l);
    long long s = a_[q.second].sum;
    int t = sequence_merge(a_, q.first, q.second);
    root_ = sequence_merge(a_, t, p.second);
    return s;
  }

  long long get(int i) { return sum(i, i + 1); }
};

} // namespace cp
