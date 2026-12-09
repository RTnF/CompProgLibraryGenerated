#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/array/inversion_count.hpp"
#include <cassert>
#include <random>
#include <string>
template <class T> long long naive(const std::vector<T>& a) {
  long long r = 0; for (size_t i = 0; i < a.size(); i++) for (size_t j = i + 1; j < a.size(); j++) if (a[j] < a[i]) r++; return r;
}
int main() {
  std::mt19937 rng(1);
  for (int t = 0; t < 3000; t++) {
    int n = rng() % 40; std::vector<int> a(n); for (auto& x : a) x = (int)(rng() % 7) - 3;
    assert(cp::inversion_count(a) == naive(a));
    std::vector<std::string> s(n); for (auto& x : s) x = std::string(rng() % 3, 'a' + rng() % 3);
    assert(cp::inversion_count(s) == naive(s));
  }
  std::vector<int> big(200000); for (int i = 0; i < 200000; i++) big[i] = 200000 - i;
  assert(cp::inversion_count(big) == 200000LL * 199999 / 2);
  assert(cp::inversion_count(std::vector<int>{}) == 0);
  return 0;
}
