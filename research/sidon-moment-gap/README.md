# Finite Sidon moment and translation mechanisms

## Status

This research branch contains a complete written proof of a finite lower-constant variant of Erdős #156, finite Lean proof candidates, and independently executed exact regression checks. The current sources are **not Lean-certified**: no complete compilation or axiom audit has succeeded. GitHub's Actions page reports that workflows on this fork are disabled because of Actions usage. No parent conjecture or Palomar submission is marked resolved.

See [PROOF.md](PROOF.md) for the complete #156 mathematical argument and [regression-results.json](regression-results.json) for executed finite evidence.

## Targets

### Erdős #156: maximal-Sidon lower constant

For every maximal strong Sidon set A in {1,...,N}, N ≥ 10, with k = |A|, the written argument proves

    4000*N + k < 1999*k^3 + 6000*k^2.

Consequently 4000*N < 1999*k^3 + 9999*k^2, and liminf s(N)^3/N ≥ 4000/1999 > 2.

The Lean candidate `SidonMoment.signed_grid_tv_gap` isolates the quantitative obstruction: for any finite nonempty empirical law on the N-point grid, its independent signed triple X+Y−Z has probability total variation greater than 1/2000 from the uniform grid, for N ≥ 10. It retains the mass outside the target interval. This declaration assumes no Sidon, maximality, injectivity, or moment hypotheses.

The maximality-to-coverage/cardinality transfer and the final asymptotic theorem are written in PROOF.md but **not formalized** in this project.

### Erdős #44: an actual finite extension

For finite strong Sidon sets A ⊆ [1,N], B ⊆ [1,L], and a finite nonempty translation set T with t ≥ t0 ≥ 2N, put

    B_high = {b in B : t0-N+2 ≤ b}
    B_low  = {b in B : b ≤ L+N-t0-1}.

The candidate `SidonMoment.ShiftDelete.exists_sidon_extension` produces t in T and C ⊆ B such that A ∪ (C+t) is Sidon and

    |T|*(|B|-|C|) ≤ |A|*|B_high|*|B_low|^2 + |T|*choose(|A|,2).

All ordered donor pairs are counted, including diagonals. The exact large-donor/equidistribution and asymptotic bridges are not formalized. A strict finite-seed gain does not by itself give a uniform improvement for an infinite Sidon sequence, because its proposed gain depends on the seed size.

## Module map

| Module | Exact role | Status |
| --- | --- | --- |
| SignedMoments | Independent second/fourth moments, sharp 7/3 kurtosis, exact pushforward masses | Lean candidate |
| TotalVariation | Common-mass distance, half-L1 normalization, quantitative rational moment contradiction | Lean candidate |
| GridMoments | Exact finite grid moments, N=10 boundary and N=9 profile falsifier | Lean candidate |
| GridBarrier | Unconditional finite signed-grid TV and L1 gap | Lean candidate |
| ShiftDelete | Clipped translation fibers, both deletion classes, actual Sidon union | Lean candidate |

Pyramid → Bridge → Clone: the pointwise coordinate and pushforward bridges are explicit in source; neither they nor a transplanted plan inherit a proof status before compilation.

## Reproduction

Lean: `leanprover/lean4:v4.33.1`.
Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
Dependencies are pinned in lake-manifest.json.

```bash
lake exe cache get Mathlib/Algebra/Order/BigOperators/Expect.lean Mathlib/Data/Real/Basic.lean Mathlib/Tactic/Linarith.lean Mathlib/Tactic/Ring.lean Mathlib/Tactic/NormNum.lean Mathlib/Algebra/BigOperators/Fin.lean Mathlib/Algebra/BigOperators/Field.lean Mathlib/Tactic/FieldSimp.lean Mathlib/Data/Finset/Prod.lean Mathlib/Data/Finset/Max.lean Mathlib/Data/Int/Basic.lean
lake --wfail build
lake env lean Audit.lean > audit.log
python3 verify_audit.py audit.log
python3 scripts/finite_regression_checks.py --output regression-results.json
```

The dedicated workflow adds all required cache roots and checks every declaration listed in Audit.lean. The audit must report only propext, Classical.choice and Quot.sound; a source scan alone is not an axiom audit.

## Executed evidence

The Python checker completed with exit 0 using Fraction and arbitrary-precision integers:

- 7,165 nonempty seeds for N = 10,11,12; 1,705,984 ordered signed triples.
- 350 maximal Sidon seeds, including direct checks of the blocker/common-mass transfer.
- 27,072 extension constructions in 6,768 translation windows.
- Explicit failures when independence, the fourth-moment target bound, diagonal collisions, or difference cleanup are omitted.
- The 7/3 inequality is sharp on a balanced two-point input.
- Exact scalar contradiction gap: 103443121783/300000000000000 > 0.

These finite checks do not establish the universal declarations.

## Novelty and provenance

The finite moment identities, finite grid formulas, seed-difference cleanup, and the classical insertion-blocker count are established ingredients. Candidate novelty is restricted to:

1. The quantitative signed-triple shape obstruction transferred to near-saturated maximal Sidon coverage, giving a lower leading constant beyond 2.
2. The geometrically clipped translation average that pays for mixed-versus-donor collisions while allowing closer translations.

The closest primary comparison for #44 is Ruzsa's [2026 survey, §4](https://doi.org/10.1112/jlms.70702), which uses translated donors and difference deletion with larger separation. [Howe–Huffman–Kohlmeyer–Kruer](https://hexagonmath.org/2611.00767v1) supplies a separate upper construction for #156. A focused duplicate search found no exact overlap for the two candidate applications; priority remains unestablished.

Proof source was independently written for this branch under the repository's Apache 2.0 license. External prose and code were not copied.
