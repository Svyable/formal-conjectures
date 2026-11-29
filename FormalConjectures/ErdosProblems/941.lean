/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Erdős Problem 941

*References:*
- [erdosproblems.com/941](https://www.erdosproblems.com/941)
- [He88] Heath-Brown, D. R., *Ternary quadratic forms and sums of three square-full numbers*.
  Séminaire de Théorie des Nombres, Paris 1986-87, Progr. Math. 75, Birkhäuser (1988), 137-163.
-/

@[expose] public section

open Filter

namespace Erdos941

/--
Are all large integers the sum of at most three powerful numbers (i.e. if $p \mid n$ then
$p^2 \mid n$)?

This was given in 1986 in the Oberwolfach problem book as a problem of Erdős and Ivić. The answer
is yes, by Heath-Brown [He88].

A powerful number is `Nat.Full 2`. This includes $1$, as usual. It also includes $0$, which does
not change the statement, since the sums have at most three terms.

See also `Erdos940.erdos_940.variants.three_powerful` and `Erdos1107.erdos_1107.variants.two`,
which state the same result.
-/
@[category research solved, question, AMS 11]
theorem erdos_941 :
    ∀ᶠ n in atTop, ∃ S : Multiset ℕ, S.card ≤ 3 ∧ (∀ s ∈ S, (2).Full s) ∧ n = S.sum := by
  sorry

end Erdos941
