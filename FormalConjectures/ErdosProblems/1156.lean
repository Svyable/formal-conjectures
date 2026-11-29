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
# Erdős Problem 1156

*References:*
- [erdosproblems.com/1156](https://www.erdosproblems.com/1156)
- [ShSp87] Shamir, E. and Spencer, J., *Sharp concentration of the chromatic number on random
  graphs $G_{n,p}$*. Combinatorica 7 (1987), 121-129.
- [He21] Heckel, A., *Non-concentration of the chromatic number of a random graph*. J. Amer. Math.
  Soc. 34 (2021), 245-260. [arXiv:1906.11808](https://arxiv.org/abs/1906.11808)
-/

@[expose] public section

open Filter SimpleGraph
open scoped Topology

namespace Erdos1156

/--
Let $G$ be a random graph on $n$ vertices, in which every edge is included independently with
probability $1/2$. Is there some constant $C$ such that the chromatic number $\chi(G)$ is, almost
surely, concentrated on at most $C$ values?

We read "concentrated on at most $C$ values" as concentrated on $C$ consecutive values, as in the
literature, and "almost surely" as "with probability tending to $1$". The answer is no. Heckel
[He21] proved that $\chi(G)$ is not concentrated on fewer than $n^{1/4-\varepsilon}$ consecutive
values, for infinitely many $n$.
-/
@[category research solved, question, AMS 5 60]
theorem erdos_1156.parts.i :
    ¬ ∃ C : ℕ, ∃ a : ℕ → ℕ, Tendsto
      (fun n : ℕ ↦ binomialRandom (Fin n) ⟨1 / 2, by norm_num⟩
        {G | G.chromaticNumber.toNat ∈ Finset.Ico (a n) (a n + C)})
      atTop (𝓝 1) := by
  sorry

/--
Is it true that, if $\omega(n)\to\infty$ sufficiently slowly, then for every function $f(n)$
$$\mathbb{P}(\lvert\chi(G)-f(n)\rvert<\omega(n))<1/2$$
if $n$ is sufficiently large?

"Sufficiently slowly" means that there is some $\omega_0(n)\to\infty$ such that the claim holds
for every $\omega(n)\to\infty$ with $\omega\le\omega_0$. The threshold for "$n$ sufficiently
large" may depend on $f$ and $\omega$.

Shamir and Spencer [ShSp87] showed that if $\omega(n)/\sqrt{n}\to\infty$, then there is some
$f(n)$ such that $\chi(G)$ lies within $\omega(n)$ of $f(n)$ with probability tending to $1$.
-/
@[category research open, question, AMS 5 60]
theorem erdos_1156.parts.ii :
    ∃ ω₀ : ℕ → ℝ, Tendsto ω₀ atTop atTop ∧
      ∀ ω : ℕ → ℝ, Tendsto ω atTop atTop → (∀ n, ω n ≤ ω₀ n) →
        ∀ f : ℕ → ℝ, ∀ᶠ n in atTop,
          binomialRandom (Fin n) ⟨1 / 2, by norm_num⟩
            {G | |(G.chromaticNumber.toNat : ℝ) - f n| < ω n} < 1 / 2 := by
  sorry

end Erdos1156
