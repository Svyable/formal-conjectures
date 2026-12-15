/* Independent finite replay of OEIS A234360 conjecture_4 at n=3998.
 * Prior counterexample and Lean proof: Dev Pratap Singh, 2026-11-26.
 * Build: cc -O3 -Wall -Wextra replay.c -lgmp -o replay && ./replay
 * No probable-prime acceptance: every candidate must fail a necessary
 * primality condition or have a proper divisor, or have no integral root.
 */
#include <gmp.h>
#include <stdio.h>

int main(void) {
    enum { N = 3998 };
    int phi[N + 1];
    for (int i = 0; i <= N; ++i) phi[i] = i;
    for (int p = 2; p <= N; ++p)
        if (phi[p] == p)
            for (int j = p; j <= N; j += p) phi[j] -= phi[j] / p;

    mpz_t x, e, r, b;
    mpz_inits(x, e, r, b, NULL);
    mpz_set_ui(b, 2);
    unsigned divisors = 0, fermat = 0, nonsquares = 0;
    for (unsigned k = 1; k < N; ++k) {
        unsigned t = phi[N - k];
        if (t % 2) {
            mpz_ui_pow_ui(x, k + 1, t);
            mpz_mul_ui(x, x, k);
            mpz_mul_ui(x, x, k);
            if (mpz_perfect_square_p(x)) {
                fprintf(stderr, "uncovered square at %u\n", k);
                return 1;
            }
            ++nonsquares;
            continue;
        }
        mpz_ui_pow_ui(x, k + 1, t / 2);
        mpz_mul_ui(x, x, k);
        mpz_sub_ui(x, x, 1);
        if (mpz_cmp_ui(x, 2) <= 0) {
            fprintf(stderr, "unexpected small candidate at %u\n", k);
            return 1;
        }
        unsigned d;
        for (d = 2; d <= 10000; ++d)
            if (mpz_divisible_ui_p(x, d) && mpz_cmp_ui(x, d) > 0) break;
        if (d <= 10000) {
            ++divisors;
            continue;
        }
        mpz_sub_ui(e, x, 1);
        mpz_powm(r, b, e, x);
        if (mpz_cmp_ui(r, 1) == 0) {
            fprintf(stderr, "uncovered Fermat candidate at %u\n", k);
            return 1;
        }
        ++fermat;
    }
    printf("n=%d proper divisors=%u Fermat base 2=%u nonsquares=%u total=%u\n",
           N, divisors, fermat, nonsquares, divisors + fermat + nonsquares);
    mpz_clears(x, e, r, b, NULL);
    return divisors + fermat + nonsquares == N - 1 ? 0 : 1;
}
