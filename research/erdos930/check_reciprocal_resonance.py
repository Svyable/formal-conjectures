#!/usr/bin/env python3
"""Exact finite checks of Batch 6's local residue implications, not its theorem."""
from math import isqrt

def main():
    checks = first = other = square = 0
    for H in range(2, 121):
        for p in range((3 * H + 1) // 2, 2 * H + 1):
            if p < 2 or any(p % d == 0 for d in range(2, isqrt(p) + 1)):
                continue
            for a in range(p):
                if 4 * a > 3 * p and 8 * a < 7 * p:
                    assert (a + H) // p == 1
                    first += 1
                if 8 * a > p and 4 * a < p:
                    # Monotonicity extends this from H to every h <= H.
                    assert (a + H) // p == 0
                    other += 1
            for b in range(p * p):
                if 100 * b > p * p and 100 * b < 99 * p * p and p * p >= 100 * H:
                    assert (b + H) // (p * p) == 0
                    square += 1
            checks += 1
    print(dict(prime_length_pairs=checks, first_hit_checks=first,
               other_miss_checks=other, square_exclusion_checks=square))

if __name__ == "__main__":
    main()
