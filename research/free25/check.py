#!/usr/bin/env python3
"""Exact finite falsifier search for CollisionBudget.lean.

This is a regression search over rational vectors, not a substitute for the
Lean proof. It computes gcds directly, counts prime incidence by index, and
checks the stated inequalities without using their totient/Laplacian proof.
Only the Python standard library is required.
"""

from fractions import Fraction
from itertools import product
from math import gcd


def require(condition: bool, details: object) -> None:
    if not condition:
        raise AssertionError(details)


def prime_support(n: int) -> set[int]:
    """Distinct prime divisors of a positive integer."""
    if n < 1:
        raise ValueError("the theorem requires positive moduli")
    support: set[int] = set()
    p = 2
    while p * p <= n:
        if n % p == 0:
            support.add(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        support.add(n)
    return support


def prime_incidence(moduli: tuple[int, ...]) -> int:
    counts: dict[int, int] = {}
    for modulus in moduli:
        for p in prime_support(modulus):
            counts[p] = counts.get(p, 0) + 1
    return max(counts.values(), default=0)


def kernel(a: int, b: int) -> int:
    # The max reproduces Lean's natural-number subtraction, including the
    # deliberately invalid zero-modulus boundary example below.
    return max(gcd(a, b) - 1, 0)


def quadratic_sides(
    moduli: tuple[int, ...], vector: tuple[Fraction, ...], incidence: int
) -> tuple[Fraction, Fraction]:
    require(len(moduli) == len(vector), ("vector length", moduli, vector))
    left = sum(
        (kernel(a, b) * vector[i] * vector[j]
         for i, a in enumerate(moduli) for j, b in enumerate(moduli)),
        Fraction(0),
    )
    right = incidence * sum(
        (max(a - 1, 0) * vector[i] ** 2 for i, a in enumerate(moduli)),
        Fraction(0),
    )
    return left, right


def main() -> None:
    family_count = 0
    row_checks = 0
    vector_checks = 0
    reciprocal_checks = 0
    coordinates = (Fraction(-1, 2), Fraction(0), Fraction(1, 2))

    for size in range(4):
        for moduli in product(range(1, 9), repeat=size):
            family_count += 1
            incidence = prime_incidence(moduli)
            for a in range(1, 13):
                left = sum(kernel(a, b) for b in moduli)
                right = incidence * (a - 1)
                require(left <= right, ("row", a, moduli, incidence, left, right))
                row_checks += 1
            for vector in product(coordinates, repeat=size):
                left, right = quadratic_sides(moduli, vector, incidence)
                require(left <= right, ("quadratic", moduli, vector, incidence, left, right))
                vector_checks += 1
            if size == 3:
                vector = (Fraction(1, 2), Fraction(-2, 3), Fraction(3, 5))
                left, right = quadratic_sides(moduli, vector, incidence)
                require(left <= right, ("mixed rational", moduli, vector, incidence, left, right))
                vector_checks += 1
            left = sum(
                (Fraction(kernel(a, b), a * b) for a in moduli for b in moduli),
                Fraction(0),
            )
            right = incidence * sum(
                (Fraction(a - 1, a * a) for a in moduli), Fraction(0)
            )
            require(left <= right, ("reciprocal", moduli, incidence, left, right))
            reciprocal_checks += 1

    # Equality and coefficient falsifier: repeated moduli count separately.
    for incidence in range(1, 9):
        moduli = (2,) * incidence
        vector = (Fraction(1),) * incidence
        require(prime_incidence(moduli) == incidence, ("incidence", moduli, incidence))
        left, right = quadratic_sides(moduli, vector, incidence)
        require(left == right == incidence * incidence, ("sharpness", incidence, left, right))
        _, weakened_right = quadratic_sides(moduli, vector, incidence - 1)
        require(left > weakened_right, ("coefficient falsifier", incidence, left, weakened_right))

    # Positivity cannot be removed from the spectral theorem. For (0, 2),
    # every prime divides at most two indices, yet 3 > 2. This uses only the
    # polynomial theorem; the reciprocal specialization assumes positivity.
    left, right = quadratic_sides((0, 2), (Fraction(1), Fraction(1)), 2)
    require((left, right) == (3, 2), ("zero-modulus calculation", left, right))
    require(left > right, ("zero-modulus falsifier", left, right))

    print(
        f"PASS: {family_count} indexed positive-modulus families; "
        f"{row_checks} row checks; {vector_checks} rational-vector checks; "
        f"{reciprocal_checks} reciprocal checks."
    )
    print("SHARP: r=2, moduli=(2,2), vector=(1,1): lhs=4, rhs=4.")
    print("FALSIFIER: replacing coefficient r=2 by 1 gives lhs=4 > rhs=2.")
    print("FALSIFIER: allowing moduli=(0,2), r=2 gives lhs=3 > rhs=2.")


if __name__ == "__main__":
    main()
