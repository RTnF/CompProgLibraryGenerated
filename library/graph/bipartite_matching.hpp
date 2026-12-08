#pragma once
#include <cassert>
#include <utility>
#include <vector>

namespace cp {
namespace bipartite_matching_detail {

inline void seed_layers(const std::vector<int>& left_match, std::vector<int>& distance,
                        std::vector<int>& queue) {
  distance.assign(left_match.size(), -1);
  queue.clear();
  for (int u = 0; u < int(left_match.size()); ++u) {
    if (left_match[u] == -1) {
      distance[u] = 0;
      queue.push_back(u);
    }
  }
}

inline void scan_layer_row(const std::vector<int>& row, const std::vector<int>& right_match,
                           int next_distance, int& shortest, std::vector<int>& distance,
                           std::vector<int>& queue) {
  for (int v : row) {
    int matched = right_match[v];
    if (matched == -1) {
      shortest = next_distance;
    } else if (shortest == -1 && distance[matched] == -1) {
      distance[matched] = next_distance;
      queue.push_back(matched);
    }
  }
}

// The work arrays are owned by the caller and reused across phases.
inline int alternating_layers(const std::vector<std::vector<int>>& rows,
                              const std::vector<int>& left_match,
                              const std::vector<int>& right_match,
                              std::vector<int>& distance,
                              std::vector<int>& queue) {
  seed_layers(left_match, distance, queue);

  int shortest = -1;
  for (int pos = 0; pos < int(queue.size()); ++pos) {
    int u = queue[pos];
    int next_distance = distance[u] + 1;
    if (shortest != -1 && next_distance > shortest) break;
    scan_layer_row(rows[u], right_match, next_distance, shortest, distance, queue);
  }
  return shortest;
}

inline void flip_path(const std::vector<int>& path, int v, std::vector<int>& left_match,
                      std::vector<int>& right_match, std::vector<int>& distance) {
  for (int k = int(path.size()) - 1; k >= 0; --k) {
    int left = path[k];
    int previous = left_match[left];
    left_match[left] = v;
    right_match[v] = left;
    distance[left] = -1;
    v = previous;
  }
}

inline bool augment(int start, int shortest, const std::vector<std::vector<int>>& rows,
                    std::vector<int>& left_match, std::vector<int>& right_match,
                    std::vector<int>& distance, std::vector<int>& next_edge,
                    std::vector<int>& path) {
  path.clear();
  path.push_back(start);
  while (!path.empty()) {
    int u = path.back();
    if (next_edge[u] == int(rows[u].size())) {
      distance[u] = -1;
      path.pop_back();
      continue;
    }
    int v = rows[u][next_edge[u]++];
    int matched = right_match[v];
    int next_distance = distance[u] + 1;
    if (matched == -1 && next_distance == shortest) {
      flip_path(path, v, left_match, right_match, distance);
      return true;
    }
    if (matched != -1 && next_distance < shortest && distance[matched] == next_distance) {
      path.push_back(matched);
    }
  }
  return false;
}

inline void augment_phase(const std::vector<std::vector<int>>& rows, int shortest,
                          std::vector<int>& left_match, std::vector<int>& right_match,
                          std::vector<int>& distance, std::vector<int>& next_edge,
                          std::vector<int>& path) {
  next_edge.assign(rows.size(), 0);
  for (int u = 0; u < int(rows.size()); ++u) {
    if (left_match[u] != -1 || distance[u] != 0) continue;
    augment(u, shortest, rows, left_match, right_match, distance, next_edge, path);
  }
}

inline void solve(const std::vector<std::vector<int>>& rows, std::vector<int>& left_match,
                 std::vector<int>& right_match) {
  std::vector<int> distance, queue, path;
  std::vector<int> next_edge(rows.size());
  while (true) {
    int shortest = alternating_layers(rows, left_match, right_match, distance, queue);
    if (shortest == -1) return;
    augment_phase(rows, shortest, left_match, right_match, distance, next_edge, path);
  }
}

inline std::vector<std::vector<int>> make_rows(int left_size, int right_size,
                                               const std::vector<std::pair<int, int>>& edges) {
  std::vector<std::vector<int>> rows(left_size);
  for (const auto& edge : edges) {
    assert(0 <= edge.first && edge.first < left_size);
    assert(0 <= edge.second && edge.second < right_size);
    rows[edge.first].push_back(edge.second);
  }
  return rows;
}

}  // namespace bipartite_matching_detail

inline std::pair<std::vector<int>, std::vector<int>>
bipartite_matching(int left_size, int right_size, const std::vector<std::pair<int, int>>& edges) {
  assert(0 <= left_size && 0 <= right_size);
  auto rows = bipartite_matching_detail::make_rows(left_size, right_size, edges);
  std::vector<int> left(left_size, -1), right(right_size, -1);
  bipartite_matching_detail::solve(rows, left, right);
  return {std::move(left), std::move(right)};
}

}  // namespace cp
