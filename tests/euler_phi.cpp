#include "../experiments/library/cpp/template/small_template.hpp"
#include "../library/number_theory/euler_phi.hpp"
int main() {
    for (long long n = 1; n <= 3000; n++) {
        long long ph = 0; for (long long k = 1; k <= n; k++) ph += std::gcd(k, n) == 1; assert(cp::euler_phi(n) == ph);
    }
    long long big = (1LL << 62) - 57;  // a prime? check consistency only
    assert(cp::euler_phi(999999999989LL) == 999999999988LL);
    assert(cp::euler_phi(1LL << 61) == 1LL << 60);
    (void)big;
    puts("PASS");
}
