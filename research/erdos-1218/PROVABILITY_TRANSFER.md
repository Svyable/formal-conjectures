# An unconditional proof of the triple relation would also settle Erdős #1168

Write $\theta=\aleph_{\omega+1}$ as an initial ordinal and put $\kappa=\aleph_\theta$. Use $P$ for the negative pair relation at $\theta$ in #1168 and $T$ for the corrected negative triple relation at $\kappa^+$ in #1218, with first target $\kappa$. In both relations the positive colors are countable. Write $D$ for GCH at every cardinal at least $\theta$.

**Theorem.** If ZFC proves $D\Rightarrow T$, then ZFC proves $P$. In particular an unconditional ZFC proof of the proposed negative partition relation in #1218 would give an unconditional ZFC proof of #1168.

Here “negative” describes the arrow. Such a proof would answer the posted yes-or-no question affirmatively. The theorem compares proofs across models. Within one universe the branch's [necessary pair relation](NECESSARY_PAIR_RELATION.md) gives the implication from $T$ to $P$ when $\kappa$ is strong limit. The issue is how to use that implication starting in an arbitrary universe.

## Preparing a universe with the same pair problem

1. In $V$ let $\delta=\theta^+$ and $\chi=|\mathcal P(\theta)|$. Force with partial functions from $\delta$ to $\chi$ of size less than $\delta$, ordered by extension. Unions of decreasing chains of length less than $\delta$ are conditions. Hence the extension $W$ has no new ordinal sequences of length at most $\theta$. Its cardinals through $\delta$ and its subsets of $\theta$ agree with those of $V$. The generic union maps $\delta$ onto $\chi$ by the dense domain and range requirements. Consequently $W$ can list the original power set as $(a_i:i<\delta)$.
2. In $W$ code this list into $A\subseteq\delta$ by coding all pairs $(i,\xi)$ with $\xi\in a_i$. Use the absolute ordinal pairing obtained by ordering ordinal pairs first by their maximum and then lexicographically within each maximum. Each pair below the infinite initial ordinal $\delta$ has rank below $\delta$. Put $M=L[A]^W$. Each row $a_i$ can be decoded in $M$ from $A,i,\theta$, so
   $$\mathcal P(\theta)^V=\mathcal P(\theta)^W=\mathcal P(\theta)^M.$$
   All three models compute the cardinals through $\theta$ identically, since functions between ordinals at most $\theta$ can be coded by subsets of $\theta$. They also agree on $\delta$: well-orders of subsets of $\theta$ code every ordinal below $\theta^+$, and order types of these well-orders are absolute. In particular the symbol $\aleph_{\omega+1}$ names the same ordinal in all three.
3. The same coding recovers every coloring of pairs from $\theta$ into $\omega$ and every candidate homogeneous set. Size $\theta$ for a subset of $\theta$ can equally be tested by its order type being $\theta$. Thus both truth values of $P$ are absolute between these three models, including the universal quantifier over colorings in $\neg P$.
4. Relative condensation gives $M\models 2^\lambda=\lambda^+$ for each cardinal $\lambda\ge\delta$, since $A\subseteq\delta$. In detail, work inside $M$. Given $x\subseteq\lambda$, take a hull of size $\lambda$ in a sufficiently high limit level of $L[A]$ with the predicate, containing $x$ and every ordinal below $\lambda$. Its collapse fixes $x$ and the entire predicate $A$ and has height less than $\lambda^+$. This places every such $x$ in $L_{\lambda^+}[A]$, of size $\lambda^+$. At $\theta$ the decoded list itself witnesses $2^\theta=\delta$. Hence $M\models D$.
5. Compute $\kappa_M=\aleph_\theta^M$ inside $M$. It is a limit cardinal above $\delta$. Every cardinal $\lambda$ between $\theta$ and $\kappa_M$ has $2^\lambda=\lambda^+<\kappa_M$ there. Smaller power sets are bounded by $2^\theta$. Continuity and strict increase of the aleph sequence give $\operatorname{cf}^M(\kappa_M)=\operatorname{cf}^M(\theta)=\theta$. Thus the existing strong-limit reduction applies at the exact index required by #1218 in $M$. The ordinal $\kappa_M$ need not equal the original $\kappa$.

If $V\models\neg P$, then $M\models D+\neg P+\neg T$ by step 5 and the strong-limit reduction. Conversely a model of these three assertions already satisfies $\neg P$. This gives the relative consistency equivalence
$$
\mathrm{Con}(\mathrm{ZFC}+\neg P)
\quad\Longleftrightarrow\quad
\mathrm{Con}(\mathrm{ZFC}+D+\neg P+\neg T).
$$
Equivalently, given a ZFC proof of $D\Rightarrow T$, apply it inside $M$, extract a pair witness there, and decode that witness in the ground universe using step 3. The forcing and inner-model arguments have their usual syntactic relative-consistency reading and require no assumption that a transitive set model of ZFC exists.

## Why the implication concerns provability

There is a complementary extension of the prepared model. Internally to $M$, force with partial binary functions on $\kappa_M^+\times\delta$ of size less than $\delta$. Here $\delta^{<\delta}=\delta$ since $\delta=2^\theta$ and every exponent below $\delta$ has size at most $\theta$. This Cohen forcing is $<\delta$-closed and $\delta^+$-cc by the generalized delta-system lemma. It preserves cardinals and the power set of $\theta$. Its coordinate generics give $2^\delta\ge\kappa_M^+$.

The [two-order coloring](README.md#zfc-partial-result) in the extension, applied to binary sequences of length $\delta$, now witnesses even $\kappa_M^+\nrightarrow(\kappa_M,4)^3$: any zero set has size at most $\delta<\kappa_M$. If the starting universe satisfied $\neg P$, the prepared model and this extension agree on the coloring and homogeneous-set candidates for #1168, agree on the ordinal $\kappa_M$, and give opposite answers to the unconditional triple relation. The existence of a starting model of $\neg P$ is open. This conditional pair of models does not establish independence.

Global GCH in the original question includes $2^{\aleph_\omega}=\aleph_{\omega+1}$, which already implies $P$ by Erdős–Hajnal–Rado. The preparation deliberately leaves this lower power set intact. The argument supplies neither a triple coloring under global GCH nor an unconditional pair witness.

## Sources and verification

The combinatorial dependency is Theorem A of [the branch's necessary pair relation](NECESSARY_PAIR_RELATION.md). It extracts an end-homogeneous sequence and then canonizes pairs on successive blocks of cofinal sizes. The forcing and constructibility inputs are classical. This is a written proof, without independent review or Lean verification. Historical novelty of this application is unassessed.

- [Corrected #1218 and its historical formulation](https://erdosproblems.ai/wiki/problems/set_theory/E1218)
- [Garti, Hayut and Shelah, introduction, Theorem 0.1 and Question 0.2](https://arxiv.org/html/2502.16625v2)
- [Cornell set theory notes, §34, closure and collapse](https://pi.math.cornell.edu/~justin/Limited2Cornell/lecture_notes_historic.pdf)
- [Relative constructibility, Theorems 4.21–4.22](https://home.mathematik.uni-freiburg.de/maxwell/coursenotes-largecardinals-website.pdf)
- [Cohen forcing closure and chain condition, §4](https://utheses.univie.ac.at/thesis/38173)
