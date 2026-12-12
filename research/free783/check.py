#!/usr/bin/env python3
"""Exact finite replay and hypothesis falsifiers for the free783 specification.

This does not call Lean and is not an unrestricted proof. Small optima are
found by exhaustive subset search, independently of the inductive proof.
All arithmetic and primality checks are exact; there are no Python asserts.
"""

from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd, isqrt
import json
import sys


ZERO = Fraction(0)


class ReplayFailure(Exception):
    """A named mathematical check failed."""


class Checks:
    def __init__(self):
        self.comparisons = 0
        self.groups = {}

    def require(self, condition, label, **witness):
        self.comparisons += 1
        if not condition:
            detail = {key: str(value) for key, value in witness.items()}
            raise ReplayFailure(f"{label}: {json.dumps(detail, sort_keys=True)}")

    def record(self, group, count=1):
        self.groups[group] = self.groups.get(group, 0) + count


def subsets(vertices):
    for mask in range(1 << len(vertices)):
        yield tuple(v for i, v in enumerate(vertices) if mask & (1 << i))


def product_edges(vertices, threshold):
    return tuple((i, j) for i, j in combinations(range(len(vertices)), 2)
                 if vertices[i] * vertices[j] <= threshold)


def energy(weights, edges):
    return sum((weights[i] * weights[j] for i, j in edges), ZERO)


def minimum_cover(weights, edges):
    """Return the exact optimum and a witness, checking all vertex subsets."""
    costs = [ZERO] * (1 << len(weights))
    edge_masks = tuple((1 << i) | (1 << j) for i, j in edges)
    best, best_mask = None, None
    for mask in range(1 << len(weights)):
        if mask:
            bit = mask & -mask
            costs[mask] = costs[mask ^ bit] + weights[bit.bit_length() - 1]
        if all(mask & edge for edge in edge_masks):
            if best is None or costs[mask] < best:
                best, best_mask = costs[mask], mask
    if best is None:
        raise ReplayFailure("exhaustive search did not find the full vertex cover")
    return best, best_mask


def check_graph(checks, vertices, threshold, weights):
    edges = product_edges(vertices, threshold)
    tau, witness = minimum_cover(weights, edges)
    total = energy(weights, edges)
    checks.require(tau * tau <= 2 * total, "weighted removal inequality",
                   A=vertices, N=threshold, weights=weights, tau=tau, E=total)
    checks.require(all(witness & ((1 << i) | (1 << j)) for i, j in edges),
                   "cover witness", A=vertices, N=threshold, witness=witness)
    return tau, total


def generic_exhaustion(checks):
    # All subsets of {0,...,6}, all N=0,...,36, three rational weight profiles.
    # Includes zero labels, zero thresholds, zero weights and non-coprime sets.
    for vertices in subsets(tuple(range(7))):
        profiles = (
            tuple(Fraction(1) for _ in vertices),
            tuple(Fraction(1, a + 1) for a in vertices),
            tuple(Fraction(a % 3, a + 1) for a in vertices),
        )
        for threshold, weights in product(range(37), profiles):
            check_graph(checks, vertices, threshold, weights)
            checks.record("product_graph_instances")


def threshold_and_weight_perturbations(checks):
    grid = (ZERO, Fraction(1, 5), Fraction(1, 2), Fraction(1), Fraction(2))
    for a, b in combinations(range(1, 10), 2):
        for weights in product(grid, repeat=2):
            before_tau, before_energy = check_graph(checks, (a, b), a * b - 1, weights)
            after_tau, after_energy = check_graph(checks, (a, b), a * b, weights)
            checks.require(before_tau == 0 and before_energy == 0,
                           "edge absent immediately before threshold", a=a, b=b)
            checks.require(after_energy == weights[0] * weights[1]
                           and after_tau == min(weights),
                           "single edge at exact threshold", a=a, b=b, weights=weights)
            checks.record("threshold_weight_perturbation_pairs")
    for a in range(10):
        tau, total = check_graph(checks, (a,), a * a, (Fraction(1, 2),))
        checks.require(tau == 0 and total == 0, "singleton has no loop", a=a)
        checks.record("singleton_boundaries")


def arithmetic_data(vertices, threshold):
    weights = tuple(Fraction(1, a) for a in vertices)
    hit_counts = tuple(sum(n % a == 0 for a in vertices)
                       for n in range(1, threshold + 1))
    mu = sum(weights, ZERO)
    mean = Fraction(sum(hit_counts), threshold)
    deficit = Fraction(sum(max(y - 1, 0) for y in hit_counts), threshold)
    pairs = Fraction(sum(comb(y, 2) for y in hit_counts), threshold)
    triples = Fraction(sum(comb(y, 3) for y in hit_counts), threshold)
    survivors = Fraction(sum(y == 0 for y in hit_counts), threshold)
    return weights, mu, mean, deficit, pairs, triples, survivors


def arithmetic_bridge_replay(checks):
    # All pairwise-coprime subsets of {2,...,10}, max(A)<=N<=50.
    for vertices in subsets(tuple(range(2, 11))):
        if any(gcd(a, b) != 1 for a, b in combinations(vertices, 2)):
            continue
        for threshold in range(max(vertices, default=1), 51):
            weights, mu, mean, deficit, pairs, triples, survivors = arithmetic_data(
                vertices, threshold)
            tau, total = check_graph(checks, vertices, threshold, weights)
            floor_pairs = Fraction(sum(threshold // (a * b)
                                       for a, b in combinations(vertices, 2)), threshold)
            checks.require(pairs == floor_pairs, "coprime pair count",
                           A=vertices, N=threshold)
            checks.require(3 * triples <= mu * pairs, "third moment recurrence",
                           A=vertices, N=threshold)
            checks.require(deficit <= pairs <= (1 + mu / 2) * deficit,
                           "Cauchy moment bridge", A=vertices, N=threshold)
            checks.require(deficit <= total <= (2 + mu) * deficit,
                           "energy and excess comparison", A=vertices, N=threshold)
            checks.require((3 - mu) * total <= 6 * deficit,
                           "Bonferroni energy bridge", A=vertices, N=threshold)
            checks.require((3 - mu) * tau * tau <= 12 * deficit,
                           "finite removal and excess bridge", A=vertices, N=threshold)
            checks.require(deficit <= tau, "charge excess hits to removed moduli",
                           A=vertices, N=threshold)
            checks.require(mu - mean >= 0
                           and survivors == 1 - mu + (mu - mean) + deficit,
                           "exact survivor identity", A=vertices, N=threshold)
            checks.record("coprime_arithmetic_instances")


def primes_from(start, count):
    found = []
    candidate = max(start, 2)
    while len(found) < count:
        if all(candidate % d for d in range(2, isqrt(candidate) + 1)):
            found.append(candidate)
        candidate += 1
    return tuple(found)


def sharpness_families(checks):
    previous = ZERO
    for size in (2, 3, 4, 8, 16, 64, 256, 1024):
        tau = Fraction(size - 1)
        total = Fraction(size * (size - 1), 2)
        ratio = tau * tau / total
        checks.require(ratio == Fraction(2 * (size - 1), size)
                       and previous < ratio < 2,
                       "complete graph ratio", size=size, ratio=ratio)
        if size <= 8:
            actual_tau, actual_energy = check_graph(
                checks, tuple(range(1, size + 1)), size * size,
                tuple(Fraction(1) for _ in range(size)))
            checks.require(actual_tau == tau and actual_energy == total,
                           "exhaustive complete graph optimum", size=size)
        previous = ratio
        checks.record("complete_graph_sharpness_sizes")
    checks.require(previous > Fraction(199, 100), "ratio approaches 2", ratio=previous)

    # A concrete reciprocal-weight clique in the actual coprime model.
    # Its optimum uses the clique formula, not exhaustive search over 2^128 sets.
    vertices = primes_from(10000, 128)
    weights = tuple(Fraction(1, p) for p in vertices)
    threshold = vertices[-1] ** 2
    edges = product_edges(vertices, threshold)
    total = energy(weights, edges)
    tau = sum(weights, ZERO) - max(weights)
    checks.require(len(edges) == comb(len(vertices), 2)
                   and all(gcd(a, b) == 1 for a, b in combinations(vertices, 2)),
                   "reciprocal clique hypotheses")
    checks.require(Fraction(19, 10) * total < tau * tau <= 2 * total,
                   "reciprocal clique rules out coefficient 1.9")
    checks.record("reciprocal_prime_clique")


def expected_falsifiers(checks):
    weights = tuple(Fraction(1) for _ in range(6))
    edges = ((0, 1), (2, 3), (4, 5))
    tau, _ = minimum_cover(weights, edges)
    total = energy(weights, edges)
    checks.require(tau == 3 and total == 3 and tau * tau > 2 * total,
                   "expected falsifier to arbitrary-graph extension")
    checks.record("expected_falsifiers")

    signed_weights = (Fraction(-1), Fraction(1))
    signed_energy = energy(signed_weights, ((0, 1),))
    costs = (signed_weights[0], signed_weights[1], sum(signed_weights, ZERO))
    checks.require(signed_energy == -1
                   and all(cost * cost > 2 * signed_energy for cost in costs),
                   "expected falsifier without nonnegative weights")
    checks.record("expected_falsifiers")

    vertices, threshold = (2, 4), 4
    weights, _, _, deficit, _, _, _ = arithmetic_data(vertices, threshold)
    total = energy(weights, product_edges(vertices, threshold))
    checks.require(total == 0 and deficit == Fraction(1, 4) and deficit > total,
                   "expected falsifier without coprimality")
    checks.record("expected_falsifiers")


def main():
    checks = Checks()
    try:
        generic_exhaustion(checks)
        threshold_and_weight_perturbations(checks)
        arithmetic_bridge_replay(checks)
        sharpness_families(checks)
        expected_falsifiers(checks)
    except ReplayFailure as error:
        print(json.dumps({"status": "FAIL", "error": str(error),
                          "completed_groups": checks.groups,
                          "comparisons": checks.comparisons}, sort_keys=True))
        return 1
    print(json.dumps({"status": "PASS", "evidence": "bounded exact-rational replay",
                      "groups": checks.groups, "comparisons": checks.comparisons,
                      "kernel_proof": False, "novelty_certificate": False}, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
