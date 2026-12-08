# Erdős #855: RH-conditional subadditivity and exception counting

This project targets Corollaries 1.2 and 1.5 of [Chahal, Elma, Fellini, Vatwani and Vo](https://arxiv.org/abs/2503.02766). It does **not** settle the open conjecture. The contribution sought is a checked formalization of published mathematics, not a new prime-counting theorem.

## Scan

- [Formal Conjectures PR #8223](https://github.com/google-deepmind/formal-conjectures/pull/8223) is the existing statement PR. Its inspected revision, d44020663943244a6912c75edd74ded3d25dd760, has both statements but no proofs. Coordinate with that PR rather than sending a competing statement PR.
- Variant 1: for each epsilon > 0, eventually in x, subadditivity holds for all natural y between the exact published threshold and x. Variant 2: count ordered pairs with 2 ≤ y ≤ x ≤ X and a strict failure, at order X^(3/2) log² X.
- The relevant Schoenfeld input is the exact bound for **π − li**, not the similarly named ψ or θ inequality. Candidate prior formalizations: [conjectures-lean](https://github.com/senamakel/conjectures-lean) and [Schoenfeld Lean audit](https://github.com/HaveMindHive/schoenfeld-lean). Their published theorem statements, normalization, pins and axiom closures must be checked before reuse. A weaker constant would not establish variant 1. Native-evaluation axioms, if in the dependency closure, are not standard-axiom certificates.

## Plan

Write c = 1/(8π), S(x) = √x log x and let L(t) = integral from 2 to t of 1/log u. A fixed change in logarithmic-integral normalization costs only O(1) in the error; keep that cost until extracting the eventual margins. The gap M_x(y) = L(x) + L(y) − L(x+y) is increasing in y ≥ 2 for x ≥ 2: its increment over [v,w] is the integral of 1/log u − 1/log(x+u), a nonnegative integrand.

A short two-cutoff proof avoids relying on a separately formalized Dusart bound. Take a = ceil((2+ε)c√x log²x), b = ceil((8+2ε)c√x log²x). Both are eventually between 2 and x. At either cutoff t, M_x(t) ≥ (t−2)/log t − t/log x, because 1/log is decreasing. Since log t/log x → 1/2, this lower bound is (1+o(1))t/log x. Thus M_x(a) ≥ (2+ε+o(1))c S(x) and M_x(b) ≥ (8+2ε+o(1))c S(x).

- For a ≤ y ≤ b, monotonicity of S on [2,∞) bounds the sum of the three Schoenfeld errors by c[S(x)+S(b)+S(x+b)]+O(1) = (2+o(1))c S(x).
- For b ≤ y ≤ x, that sum is at most c[2S(x)+S(2x)]+O(1) = (2+√2+o(1))c S(x).

In either range the gap pays the three errors. This is a written route, not a Lean-checked analytic proof. The Lean work below checks the abstract assembly. For the exception count fix ε = 1. Beyond a fixed cutoff A, monotonicity of √x log²x lets us use one integer ceiling H(X) for all x ≤ X. The finite bound A²+(X+1)H(X) then has the advertised order, including ceiling and small-x costs.

## Push and review

[Reduction.lean](Reduction.lean) proves:
1. The exact finite ordered-pair bound, using the same exception predicate as PR #8223.
2. A general three-error subadditivity transfer.
3. A two-cutoff assembly lemma, requiring monotonicity only on the relevant upper interval.
4. The eventual Big-O count for any monotone lower cutoff growing past 1, with rounding and the finite initial range absorbed.
5. The exact exception exponent and logarithm in #8223, conditional on the exact subadditivity window at ε = 1.

Checked locally with warnings as errors on Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Each declaration reports only propext, Classical.choice and Quot.sound. This is not yet replayed against the upstream PR's current pins. The integral/log limits and exact Schoenfeld import for the first variant remain open in Lean. The second variant's deduction is now kernel-checked from the first at ε = 1; the final imported RH wrappers and upstream statement comparison remain to be checked.

## Ship gate

Keep the long proof on a Svyable-owned public project. Build the two exact upstream statements (not just threshold and finite helper lemmas), independently review normalization and proof closure, pin one public proof commit, and verify matching Challenge/Solution declarations, Comparator and the allowed axioms for [Palomar](https://palomar-registry.org/how-to-submit). Then add the registered Palomar URLs to the corresponding variants, build the upstream module with warnings and the standard Palomar linter enabled, and coordinate the proof-link PR with #8223. Do not change the main conjecture's status. No registry claim, submission, or upstream approval is implied by this branch.
