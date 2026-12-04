#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/number_theory/divisors_trial.hpp"
int main() {
    for (long long n = 1; n <= 3000; n++) {
        std::vector<long long> ex; for (long long d = 1; d <= n; d++) if (n % d == 0) ex.push_back(d);
        assert(cp::divisors_trial(n) == ex);
    }
    long long big = (1LL << 62) - 57;  // a prime? check consistency only
    auto d = cp::divisors_trial(999999999989LL); assert(d.size() == 2);
    (void)big;
    puts("PASS");
}
