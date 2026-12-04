#pragma once
#include <algorithm>
#include <utility>
#include <vector>

namespace cp {

// Mo's algorithm: an order to process the queries [l, r) (0 <= l <= r <= n) so that moving both ends one step at a
// time costs O(n sqrt(q) + q) steps in total. Queries are grouped by l / w with the block width w = max(1, n / s),
// s = floor(sqrt(q)); within a group r increases in even groups and decreases in odd groups.
// Returns the permutation of 0 .. q-1 to process. Preconditions: n < 2^30, q < 2^30. Time O(q log q).
std::vector<int> mo_order(int n, const std::vector<std::pair<int, int>> &qs) {
  int q = qs.size();
  int s = 0;
  while ((long long)(s + 1) * (s + 1) <= q) {
    s++;
  }
  int w = s == 0 ? 1 : (n / s == 0 ? 1 : n / s);
  std::vector<std::pair<long long, int>> key;
  for (int i = 0; i < q; i++) {
    long long blk = qs[i].first / w;
    long long r = qs[i].second;
    long long k = blk * (n + 1) + (blk % 2 == 0 ? r : n - r);
    key.push_back(std::pair<long long, int>(k, i));
  }
  std::sort(key.begin(), key.end());
  std::vector<int> ord(q);
  for (int i = 0; i < q; i++) {
    ord[i] = key[i].second;
  }
  return ord;
}

}  // namespace cp
