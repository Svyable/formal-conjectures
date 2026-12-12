#!/usr/bin/env python3
"""Exact finite regression checks for the Sidon moment and extension mechanisms.

Only Python's standard library is used. All probabilities and moments use
fractions.Fraction. These finite checks are regression evidence, not proofs of
the universal Lean declarations and not a claim of mathematical novelty.

Run:
    python finite_regression_checks.py
    python finite_regression_checks.py --output regression-results.json
"""
from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction as F
import hashlib
from itertools import combinations, combinations_with_replacement, product
import json
from math import comb
from pathlib import Path
from typing import Iterable


class RegressionFailure(AssertionError):
    pass


def check(condition: bool, message: str, **context) -> None:
    """Do not rely on assert: checks must also run under python -O."""
    if not condition:
        raise RegressionFailure(
            message + "\n" + json.dumps(context, sort_keys=True, default=str)
        )


def subsets(n: int) -> Iterable[tuple[int, ...]]:
    for mask in range(1 << n):
        yield tuple(i + 1 for i in range(n) if (mask >> i) & 1)


def first_sidon_collision(values: Iterable[int]):
    """Strong Sidon convention: unordered sums include diagonal pairs."""
    seen = {}
    for pair in combinations_with_replacement(sorted(set(values)), 2):
        total = sum(pair)
        if total in seen:
            return {"sum": total, "left": seen[total], "right": pair}
        seen[total] = pair
    return None


def is_sidon(values: Iterable[int]) -> bool:
    return first_sidon_collision(values) is None


def scaled_moments(counts: dict[int, int], scale: int) -> dict[str, F]:
    """Moments of z/scale, where integer z has the indicated multiplicity."""
    total = sum(counts.values())
    check(total > 0 and scale > 0, "Moment law must be nonempty", total=total)
    first_sum = sum(multiplicity * z for z, multiplicity in counts.items())
    raw = {
        j: F(sum(multiplicity * z**j for z, multiplicity in counts.items()),
             scale**j * total)
        for j in (1, 2, 3, 4)
    }
    centered = {
        j: F(sum(multiplicity * (total * z - first_sum)**j
                 for z, multiplicity in counts.items()),
             scale**j * total**(j + 1))
        for j in (2, 4)
    }
    return {
        "mean": raw[1], "raw_second": raw[2], "raw_third": raw[3],
        "raw_fourth": raw[4], "variance": centered[2],
        "centered_fourth": centered[4],
    }


def grid_moments(n: int) -> dict[str, F]:
    return scaled_moments({2 * i - n - 1: 1 for i in range(1, n + 1)}, 2 * n)


def tv_against_interval(counts: Counter[int], n: int) -> tuple[F, F, F]:
    """Keep all signed-triple outputs, including values outside [1,n]."""
    total = sum(counts.values())
    uniform = F(1, n)
    overlap = sum(
        (min(F(counts.get(i, 0), total), uniform) for i in range(1, n + 1)),
        F(0),
    )
    support = set(counts) | set(range(1, n + 1))
    half_l1 = sum(
        (abs(F(counts.get(i, 0), total) -
             (uniform if 1 <= i <= n else F(0))) for i in support),
        F(0),
    ) / 2
    outside = F(sum(m for i, m in counts.items() if not 1 <= i <= n), total)
    check(1 - overlap == half_l1, "TV normalization mismatch", n=n)
    check(half_l1 >= outside, "Outside mass omitted from TV", n=n)
    return half_l1, overlap, outside


def check_grid_regressions() -> dict:
    rows = []
    for n in range(1, 13):
        m = grid_moments(n)
        check(m["mean"] == 0 and m["raw_third"] == 0,
              "Odd grid moment", n=n, moments=m)
        check(m["variance"] == F(n * n - 1, 12 * n * n),
              "Grid second-moment formula", n=n, moments=m)
        check(m["raw_fourth"] ==
              F((n * n - 1) * (3 * n * n - 7), 240 * n**4),
              "Grid fourth-moment formula", n=n, moments=m)
        check(m["variance"] <= F(1, 12) and m["raw_fourth"] <= F(1, 80),
              "Grid upper moment profile", n=n, moments=m)
        if n >= 10:
            check(m["variance"] >= F(33, 400),
                  "Grid lower variance profile", n=n, moments=m)
        rows.append({"n": n, **m})
    ten, nine = grid_moments(10), grid_moments(9)
    check(ten["variance"] == F(33, 400), "N=10 threshold equality")
    check(ten["raw_fourth"] == F(9669, 800000), "N=10 exact fourth moment")
    check(nine["variance"] == F(20, 243) < F(33, 400),
          "N=9 must falsify the stated lower profile")
    return {"sizes": list(range(1, 13)), "rows": rows,
            "n9_profile_falsifier": nine["variance"]}


def audit_maximal_seed(a: tuple[int, ...], n: int,
                       triple_counts: Counter[int], overlap: F) -> bool:
    if not is_sidon(a):
        return False
    aset = set(a)
    if any(is_sidon((*a, x)) for x in range(1, n + 1) if x not in aset):
        return False
    k = len(a)
    midpoint = {(u + v) // 2 for u, v in combinations(a, 2) if (u + v) % 2 == 0}
    diagonal = {2 * u - v for u in a for v in a if u != v}
    exceptional = aset | midpoint | diagonal
    check(len(exceptional) <= (3 * k * k - k) // 2,
          "Exceptional-blocker count", n=n, seed=a)
    for x in range(1, n + 1):
        if x not in exceptional:
            check(triple_counts[x] >= 2, "Missing doubled off-diagonal blocker",
                  n=n, seed=a, x=x, count=triple_counts[x])
    common_lower = (n - 2 * k * k) * min(F(1, n), F(2, k**3))
    check(overlap >= common_lower, "Common-mass lower bound",
          n=n, seed=a, overlap=overlap, lower=common_lower)
    check(2 * n <= k**3 + k, "Classical maximal-Sidon counting bound", n=n, seed=a)
    check(4000 * n + k < 1999 * k**3 + 6000 * k * k,
          "Candidate finite moment improvement", n=n, seed=a)
    return True


def check_all_seeds() -> dict:
    tested = ordered_triples = maximal_count = 0
    rows = []
    for n in (10, 11, 12):
        minimum = None
        witness = None
        local_maximal = 0
        local_count = 0
        for a in subsets(n):
            if not a:
                continue
            k = len(a)
            counts = Counter(u + v - w for u, v, w in product(a, repeat=3))
            check(sum(counts.values()) == k**3, "Signed triple multiplicity total")
            source = scaled_moments({2 * u - n - 1: 1 for u in a}, 2 * n)
            signed = scaled_moments(
                {2 * r - n - 1: multiplicity for r, multiplicity in counts.items()},
                2 * n,
            )
            check(signed["mean"] == source["mean"],
                  "Signed triple mean", n=n, seed=a)
            check(signed["variance"] == 3 * source["variance"],
                  "Signed triple variance", n=n, seed=a)
            check(signed["centered_fourth"] ==
                  3 * source["centered_fourth"] + 18 * source["variance"]**2,
                  "Signed triple fourth-moment identity", n=n, seed=a)
            check(7 * signed["variance"]**2 <= 3 * signed["centered_fourth"],
                  "Signed triple kurtosis", n=n, seed=a)
            check(all(-3 * n <= 2 * r - n - 1 <= 3 * n for r in counts),
                  "Common-support coordinate bound", n=n, seed=a)
            tv, overlap, outside = tv_against_interval(counts, n)
            check(tv > F(1, 2000), "Finite TV barrier counterexample",
                  n=n, seed=a, tv=tv, outside_mass=outside)
            if minimum is None or (tv, a) < (minimum, witness):
                minimum, witness = tv, a
            if audit_maximal_seed(a, n, counts, overlap):
                local_maximal += 1
            tested += 1
            local_count += 1
            ordered_triples += k**3
        maximal_count += local_maximal
        rows.append({
            "n": n, "nonempty_seeds": local_count, "minimum_tv": minimum,
            "minimum_tv_seed": witness,
            "margin_over_1_over_2000": minimum - F(1, 2000),
            "maximal_sidon_seeds": local_maximal,
        })
    check(tested == 7165 and ordered_triples == 1705984,
          "Seed coverage drift", tested=tested, ordered_triples=ordered_triples)
    return {"nonempty_seeds": tested, "ordered_triples": ordered_triples,
            "maximal_sidon_seeds": maximal_count, "by_interval": rows}


def check_moment_falsifiers() -> dict:
    # X takes ±1/6 with equal probability. Its independent signed triple has
    # masses 1/8 at ±1/2 and 3/8 at ±1/6.
    source = scaled_moments({-1: 1, 1: 1}, 6)
    signed_counts = Counter(x + y - z for x, y, z in product((-1, 1), repeat=3))
    signed = scaled_moments(dict(signed_counts), 6)
    check(signed_counts == Counter({-3: 1, -1: 3, 1: 3, 3: 1}),
          "Two-point sharpness multiplicities")
    check(7 * signed["variance"]**2 == 3 * signed["centered_fourth"],
          "The 7/3 kurtosis constant must be attained")
    check(source["centered_fourth"] == source["variance"]**2,
          "Input Cauchy-Schwarz equality")
    check(signed["mean"] == signed["raw_third"] == 0,
          "Sharp-law odd moments")
    check(signed["variance"] == F(1, 12) and
          signed["raw_fourth"] == F(7, 432) > F(1, 80),
          "Target-fourth-profile ablation")
    # If the target equals this law, TV = 0. All target-profile hypotheses
    # hold except the fourth-moment upper bound, so that hypothesis is needed.
    coupled = grid_moments(10)
    check(7 * coupled["variance"]**2 > 3 * coupled["centered_fourth"],
          "Dependent-copy example should violate signed-triple kurtosis")
    t, radius = F(1, 2000), F(151, 100)
    lower_variance = F(33, 400) - radius**2 * t
    lower_fourth = F(7, 3) * lower_variance**2
    upper_fourth = F(1, 80) + F(1, 2) * (3 * t)**2 + (3 * t)**4 + radius**4 * t
    check(lower_variance > 0 and lower_fourth > upper_fourth,
          "Exact scalar moment contradiction", lower=lower_fourth, upper=upper_fourth)
    check(lower_fourth == F(18534436099207, 1200000000000000) and
          upper_fourth == F(241608848161, 16000000000000),
          "Exact rational separation constants drifted")
    return {
        "rational_separation_certificate": {
            "tv_assumption": t, "centered_radius": radius,
            "lower_variance": lower_variance,
            "forced_fourth_lower": lower_fourth,
            "forced_fourth_upper": upper_fourth,
            "contradiction_gap": lower_fourth - upper_fourth,
        },
        "sharp_two_point_input": source,
        "sharp_independent_signed_triple": signed,
        "drop_target_fourth_bound": {
            "source_equals_target_tv": F(0),
            "fourth_moment": signed["raw_fourth"],
            "required_upper_bound": F(1, 80),
        },
        "drop_independence": {
            "coupling": "X = Y = Z = the uniform ten-point grid",
            "signed_sum": "X + Y - Z = X",
            "tv_to_target": F(0),
            "seven_variance_squared": 7 * coupled["variance"]**2,
            "three_centered_fourth": 3 * coupled["centered_fourth"],
        },
    }


def collision_witnesses(a: tuple[int, ...], b: tuple[int, ...], t: int,
                        include_diagonal: bool = True) -> list[tuple[int, ...]]:
    return [
        (old, mixed, u, v)
        for old, mixed, u, v in product(a, b, b, b)
        if (include_diagonal or u != v)
        and old + (mixed + t) == (u + t) + (v + t)
    ]


def difference_witnesses(a: tuple[int, ...], b: tuple[int, ...]) -> list[tuple[int, ...]]:
    return [
        (alo, ahi, blo, bhi)
        for alo, ahi in combinations(a, 2)
        for blo, bhi in combinations(b, 2)
        if alo + bhi == ahi + blo
    ]


def cleanup(a: tuple[int, ...], b: tuple[int, ...], t: int,
            remove_differences: bool = True,
            include_diagonal: bool = True) -> tuple[tuple[int, ...], list, list]:
    collisions = collision_witnesses(a, b, t, include_diagonal)
    differences = difference_witnesses(a, b) if remove_differences else []
    removed = {q[1] for q in collisions} | {q[3] for q in differences}
    return tuple(x for x in b if x not in removed), collisions, differences


def check_extensions() -> dict:
    sidon_sets = {n: [a for a in subsets(n) if is_sidon(a)] for n in range(1, 8)}
    expected_counts = [2, 4, 7, 13, 22, 36, 57]
    check([len(sidon_sets[n]) for n in range(1, 8)] == expected_counts,
          "Small strong-Sidon classification drift")
    cases = windows = nonzero_loss = diagonal_collision_cases = 0
    maximum_loss = 0
    for n in range(1, 6):
        for length in range(1, 8):
            t0 = 2 * n
            shifts = tuple(range(t0, t0 + 4))
            for a in sidon_sets[n]:
                for b in sidon_sets[length]:
                    windows += 1
                    upper = tuple(x for x in b if x >= t0 - n + 2)
                    lower = tuple(x for x in b if x <= length + n - t0 - 1)
                    clipped = len(a) * len(upper) * len(lower)**2
                    choose_budget = comb(len(a), 2)
                    per_shift = []
                    for t in shifts:
                        c, collisions, differences = cleanup(a, b, t)
                        for old, mixed, u, v in collisions:
                            check(old + mixed - u - v == t,
                                  "Collision shift identity", witness=(old, mixed, u, v))
                            check(mixed in upper and u in lower and v in lower,
                                  "Geometric collision clipping",
                                  n=n, length=length, t=t, witness=(old, mixed, u, v))
                        check(len(differences) <= choose_budget,
                              "Difference witness budget", seed=a, donor=b)
                        old_pair_fibers = Counter((q[0], q[1]) for q in differences)
                        check(all(m == 1 for m in old_pair_fibers.values()),
                              "Donor positive-difference uniqueness", donor=b)
                        loss = len(b) - len(c)
                        check(loss <= len(collisions) + choose_budget,
                              "Deletion cost", seed=a, donor=b, shift=t)
                        union = tuple(sorted(set(a) | {x + t for x in c}))
                        check(is_sidon(union), "Cleaned extension is not Sidon",
                              n=n, length=length, seed=a, donor=b, shift=t,
                              cleaned=c, collision=first_sidon_collision(union))
                        check(len(union) == len(a) + len(c),
                              "Translated extension is not disjoint", seed=a, donor=b, shift=t)
                        check(all(1 <= x <= length + t for x in union),
                              "Extension escapes its claimed interval", union=union)
                        check(not collision_witnesses(a, c, t),
                              "Mixed-versus-new collision survived", seed=a, cleaned=c, shift=t)
                        check(not difference_witnesses(a, c),
                              "Mixed-difference collision survived", seed=a, cleaned=c)
                        per_shift.append((len(collisions), t, loss))
                        cases += 1
                        nonzero_loss += int(loss > 0)
                        diagonal_collision_cases += int(any(q[2] == q[3] for q in collisions))
                        maximum_loss = max(maximum_loss, loss)
                    total_collisions = sum(row[0] for row in per_shift)
                    direct_support_count = sum(
                        int(old + mixed - u - v in shifts)
                        for old, mixed, u, v in product(a, b, b, b)
                    )
                    check(total_collisions == direct_support_count,
                          "Collision fiber counting", seed=a, donor=b)
                    check(total_collisions <= clipped,
                          "Summed clipped collision budget", seed=a, donor=b,
                          total=total_collisions, clipped=clipped)
                    count, chosen_shift, loss = min(per_shift)
                    check(4 * count <= clipped, "Averaged collision budget")
                    check(4 * loss <= clipped + 4 * choose_budget,
                          "Exact clipped-plus-choose deletion budget",
                          seed=a, donor=b, shift=chosen_shift, loss=loss,
                          clipped=clipped, choose=choose_budget)
    check(cases == 27072 and windows == 6768,
          "Extension coverage drift", cases=cases, windows=windows)
    return {
        "n_range": [1, 5], "donor_length_range": [1, 7],
        "translation_window": "T = {2*N, 2*N+1, 2*N+2, 2*N+3}",
        "sidon_subset_counts_including_empty": expected_counts,
        "translation_windows": windows, "individual_extensions": cases,
        "extensions_requiring_deletion": nonzero_loss,
        "extensions_with_diagonal_collision": diagonal_collision_cases,
        "maximum_actual_deletion": maximum_loss,
        "certified_finite_budget":
            "4*(|B|-|C|) <= |A|*|B_high|*|B_low|^2 + 4*choose(|A|,2)",
    }


def check_extension_falsifiers() -> dict:
    # Spacing t >= 2*N holds in both cases.
    diagonal_seed, diagonal_donor, diagonal_shift = (1,), (1, 3), 2
    diagonal_bad, _, _ = cleanup(
        diagonal_seed, diagonal_donor, diagonal_shift, include_diagonal=False
    )
    diagonal_union = tuple(sorted(set(diagonal_seed) |
                                  {x + diagonal_shift for x in diagonal_bad}))
    diagonal_collision = first_sidon_collision(diagonal_union)
    check(diagonal_collision is not None, "Diagonal-ablation falsifier disappeared")
    diagonal_good, _, _ = cleanup(diagonal_seed, diagonal_donor, diagonal_shift)
    check(is_sidon((*diagonal_seed,
                    *(x + diagonal_shift for x in diagonal_good))),
          "Full cleanup must repair the diagonal falsifier")

    difference_seed, difference_donor, difference_shift = (1, 2), (1, 2), 4
    difference_bad, _, _ = cleanup(
        difference_seed, difference_donor, difference_shift, remove_differences=False
    )
    difference_union = tuple(sorted(set(difference_seed) |
                                    {x + difference_shift for x in difference_bad}))
    difference_collision = first_sidon_collision(difference_union)
    check(difference_collision is not None, "Difference-ablation falsifier disappeared")
    difference_good, _, _ = cleanup(
        difference_seed, difference_donor, difference_shift
    )
    check(is_sidon((*difference_seed,
                    *(x + difference_shift for x in difference_good))),
          "Full cleanup must repair the difference falsifier")
    return {
        "omit_diagonal_new_new_sums": {
            "N": 1, "A": diagonal_seed, "B": diagonal_donor,
            "shift": diagonal_shift, "bad_union": diagonal_union,
            "collision": diagonal_collision, "full_cleaned_donor": diagonal_good,
        },
        "omit_difference_cleanup": {
            "N": 2, "A": difference_seed, "B": difference_donor,
            "shift": difference_shift, "bad_union": difference_union,
            "collision": difference_collision, "full_cleaned_donor": difference_good,
        },
    }


def run() -> dict:
    return {
        "status": "passed",
        "scope": "Exact finite regression evidence; not a replacement for universal proofs.",
        "arithmetic": "fractions.Fraction and arbitrary-precision integers",
        "source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "grid_regressions": check_grid_regressions(),
        "signed_triple_seeds": check_all_seeds(),
        "moment_falsifiers": check_moment_falsifiers(),
        "sidon_extensions": check_extensions(),
        "extension_falsifiers": check_extension_falsifiers(),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="also write the exact JSON report here")
    args = parser.parse_args()
    report = json.dumps(run(), indent=2, sort_keys=True, default=str) + "\n"
    if args.output is not None:
        args.output.write_text(report, encoding="utf-8")
    print(report, end="")


if __name__ == "__main__":
    main()
