# Three-modulus beat gaps for squarefree-sum seeds

**Written theorem and exact modular replay.** For every sufficiently large \(k\), there is an admissible \(k\)-element seed with no legal extension in \((M,M+c k^{3/2}/\log k]\), where \(M\) is the seed's actual maximum and \(c>0\) is absolute. Just three saturated prime-square moduli suffice. This says nothing about the size of \(M\), and does not give a lower bound for the gap along the greedy sequence or contradict an upper bound involving \(M\). Erdős #1103 remains open.

## The local calculation

Choose three primes \(p_1<p_2<p_3\) in \([\sqrt k/2,\sqrt k]\) spanning \(O(\log k)\); the prime number theorem gives this by grouping consecutive primes in triples and averaging their spans. Put \(q_i=p_i^2\), \(h_i=(q_i-1)/2\), and \(\Delta=q_3-q_1\). For large \(k\), \(20\Delta\le q_1\). Prescribe the entire seed projection \(R_i=\{1,\ldots,h_i\}\) and the final row
\[
M\bmod q_i=r_i,\qquad (r_1,r_2,r_3)=(h_1,1,\lfloor q_3/4\rfloor).
\]
Each \(R_i\) is saturated: it contains one of each opposite pair, so the legal local classes are exactly \(R_i\). Let \(H=\lfloor q_1^2/(20\Delta)\rfloor\). For \(1\le j\le H\) write \(j=m q_1+d\) with \(0\le d<q_1\). Then \(m\Delta\le q_1/20\).

The first prime allows only \(d=0\) or \(d\ge(q_1+3)/2\). If \(d=0\), then \(m\ge1\), and the second offset residue is \(q_2-m(q_2-q_1)>q_2/2\), disallowed at the second prime. Otherwise the second sees \(d_2=d-m(q_2-q_1)\) without wrap. If it passes, \(d_2\le(q_2-3)/2\), and hence \(q_1/2\le d\le23q_1/40\). The third sees \(d_3=d-m\Delta\) in \([9q_1/20,23q_1/40]\). This lies strictly between \(h_3-r_3\) and \(q_3+1-r_3\): the former is at most \(q_3/4+1\le21q_1/80+1\), the latter at least \(3q_3/4\). These are precisely the bounds of the forbidden middle interval in the third offset residue, so it fails. Thus every \(j\) fails a local test. As \(q_1\gg k\) and \(\Delta=O(\sqrt k\log k)\), \(H\gg k^{3/2}/\log k\).

## Realizing the seed

Assign \(k\) CRT rows, using every residue of each \(R_i\) at least once and ending with the marked row. This is possible independently at each prime since \(h_i+1\le k\). Prescribe \(1\bmod4\) for every row. Realize the rows increasingly: after finitely many entries have been chosen, each prescribed class is still compatible with every earlier row at the marked primes. At every unmarked odd prime exclude zero and the negatives of the previous entries. There is always a legal class (the previous entries have no zero or opposite pair and therefore occupy at most \((p^2-1)/2\) residues). These local conditions leave a positive Euler-product density within the prescribed CRT progression: the forbidden fractions are \(O(k/p^2)\), and for large primes the loss in a length-\(X\) interval within a fixed progression of step \(W\) is \(O((kX/W)\sum_{p>Y} p^{-2}+k\sqrt X)\) for fixed previous entries and no primes dividing \(W\) in the tail. Here the \(O(k\sqrt X)\) term counts possible rounding errors, and \(X\to\infty\) is taken before \(Y\to\infty\). Thus every row has arbitrarily large legal realizations. This completes a genuine squarefree-sum seed, not merely a choice of incompatible local examples.

Replay: run `node research/erdos-1103/three-modulus-beat-gap.mjs`. It checks 819,815 exact offsets across three prime triples. The replay checks the modular covering, not the asymptotic PNT or CRT-density argument. No historical priority claim.
