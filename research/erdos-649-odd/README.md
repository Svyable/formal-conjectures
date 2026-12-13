# Erdős 649: independent odd-prime obstruction

## Exact scope

This standalone research file proves the current distinct-prime statement of
`FormalConjectures/ErdosProblems/649.lean` (definition and quantifiers unchanged)
and the stronger amendment restricting both primes to be odd:

    ¬ ∀ p q : ℕ, p.Prime → q.Prime → Odd p → Odd q → p ≠ q →
        ∃ n : ℕ, n.maxPrimeFac = p ∧ (n + 1).maxPrimeFac = q

The witness pair is (3,23), with no such n even under the weaker second
condition 23 | n+1. The reversed pair (23,3) exists at n=23.

This is a complete formalization of known mathematics, not a novel
resolution of an open conjecture. The original statement is already
disproved and linked to plby/lean-proofs at upstream
https://github.com/google-deepmind/formal-conjectures/blob/f35ed296fa0afc69dbb1706cc6f8f0120698d24e/FormalConjectures/ErdosProblems/649.lean.
The original question's odd-prime amendment also follows from Alan Tong's
general obstruction described there. Upstream PR #9914 independently
inlines the original (2,7) argument. This branch does not claim priority
or propose a duplicate upstream PR. The proof is independent and uses
the existing Apache-licensed greatest-prime-factor API directly.

## Proof

If every prime divisor p of a positive integer n has p^e = 1 modulo q,
multiplicativity and strong induction give n^e = 1 modulo q. For
q=23 and e=11, both 2^11 and 3^11 are 1 modulo 23, but 22^11 is not.
If the largest prime factor of n is 3 and 23 divides n+1, then all prime
divisors are 2 or 3, whereas n is 22 modulo 23. Contradiction.

The general modular criterion is formalized with explicit hypotheses and
the concrete corollaries discharge all of them. No imported Erdős conjecture
or external solution proof is used. The only project import is
FormalConjecturesForMathlib.Data.Nat.MaxPrimeFac. A positive reverse-pair
control is checked by kernel computation.

## Verification gate

Lean 4.33.1 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.
The dedicated workflow checks out the PR's exact head; compiles the actual
maxPrimeFac API and the proof twice with warnings fatal; rejects proof escape
tokens; requires all seven exact named reports and allows only propext,
Classical.choice and Quot.sound. Read the exact-head run before calling this
certified. No local compiler receipt is available in this session.

Draft only. No registry, external submission, or main-branch merge.
