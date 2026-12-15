# Binary norm reduction and finite-menu obstruction for A255916

Public research on [OEIS A255916](https://oeis.org/A255916), following [upstream issue 9678](https://github.com/google-deepmind/formal-conjectures/issues/9678). AI-assisted by ChatGPT GPT-6.2. No new universality, novelty, or priority claim.

## Exact criterion

Write P_m(t)=((m-2)t²-(m-4)t)/2. Keep z signed and x,y nonnegative. Put s=n-P_k(y)≥0. For the three relevant binary bases, completing squares gives:

| (m,j) | Necessary and sufficient square identity, with original index constraints |
|---|---|
| (5,3) | (6z-1)²+3(2x+1)²=24s+4 |
| (7,3) | (10z-3)²+5(2x+1)²=40s+14 |
| (7,4) | (10z-3)²+40x²=40s+9 |

In fact the binary membership test is equivalent to even valuations at every inert prime in the following fields (the third index is **still nonnegative**):

| (m,j) | Integer to factor | Quadratic field |
|---|---|---|
| (5,3) | 6s+1 | Q(sqrt(-3)) |
| (7,3) | 40s+14 | Q(sqrt(-5)) |
| (7,4) | 40s+9 | Q(sqrt(-10)) |

Proof of (5,3): For odd N=6s+1, the classical x²+3y² criterion is that every prime 2 mod 3 has even exponent. It follows from the prime representation theorem for primes 1 mod 3, multiplicativity of the form, and anisotropy at inert odd primes. Neither 2 nor 3 divides N. If N=a²+3b², a,b have opposite parity; u=a+3b and v=a-b are odd and u²+3v²=4N. Since u is nonzero mod 3, choose its sign to make u≡-1 mod 6; choose v positive. Conversely, if u,v are odd with u²+3v²=4N, choose the sign of v so u≡v mod 4. Then a=(u+3v)/4 and b=(u-v)/4 are integers and a²+3b²=N. These transformations recover z and nonnegative x.

Proof of (7,3) and (7,4): The rings of integers for d=5,10 have discriminants -20,-40, respectively, each with two reduced form classes. The principal forms are u²+dv² and the other forms are 2u²+2uv+3v² (d=5) and 2u²+5v² (d=10). If every inert valuation is even, factor the positive integer N into prime powers and construct an integral ideal of norm N: use either prime above a split prime, the prime above a ramified prime, and (p)^(e/2) at inert p with exponent e. The ideal/form correspondence gives representation by one of the two reduced forms (not necessarily primitive). Here N≡4 mod 5. The nonprincipal forms are 2(u+3v)² mod 5 and 2u² mod 5, which cannot equal 4. Hence N is represented by the principal form. Necessity follows from prime anisotropy and division by p². For d=5, N≡6 mod 8 forces both coordinates odd, and u²≡4 mod 5 lets us choose u≡-3 mod 10; choose v positive. For d=10, N≡1 mod 8 forces u odd and v even; write v=2x with x≥0 and choose u≡-3 mod 10. Thus the signed and ordinary domain restrictions are preserved.

Classical references: [Cox, Primes of the Form x²+ny²](https://www.math.toronto.ca/~ila/Cox-Primes_of_the_form_x2%2Bny2.pdf); [Dummit, geometry of numbers and quadratic forms](https://dummit.cos.northeastern.edu/teaching_sp25_4527/numthy_9_geometry_of_numbers_v4.00.pdf); [Sun, On universal sums of polygonal numbers](https://arxiv.org/abs/0905.0635). The ideal/form correspondence and splitting criterion are classical inputs, not new results here.

## The finite-menu obstruction (written proof)

Fix any ordinary order k≥3, one of the three binary bases, and an arbitrary bound B≥0. For the square identities above use (A,C,D)=(24,4,3),(40,14,5),(40,9,40), respectively.

Choose distinct odd primes q_r, r=0,...,B, with q_r not dividing A and -D a quadratic nonresidue mod q_r. Infinitely many exist by quadratic reciprocity and Dirichlet's theorem on primes in arithmetic progressions: take primes ≡5 mod 6 for D=3; ≡11 mod 20 for D=5; ≡17 mod 40 for D=40 (Legendre symbol (-40/17)=-1). For each r impose

    n ≡ P_k(r)+(q_r-C) A^(-1) (mod q_r²).

By CRT the conditions define a residue class modulo M=product q_r². Take any sufficiently large nonnegative member, in particular n≥P_k(B). Each residual A(n-P_k(r))+C has q_r-adic valuation exactly one. If this residual were u²+Dv², then reduction modulo q_r would force both coordinates divisible by q_r, hence q_r² would divide it, contradiction.

Therefore infinitely many n admit no representation with third index ≤B, for every k and all three binary bases. The argument is stronger than checking a fixed finite prefix and does not assume universality. It does NOT rule out witnesses with index >B or disprove the nine open cases. If any case is universal, its minimum third index is necessarily unbounded. Using the prime number theorem in arithmetic progressions, the primes may be chosen of size O(B log B); then log M=O(B log B), and by taking the representative in [P_k(B),P_k(B)+M) one gets infinitely many n whose minimum third index, if defined, is Ω(log n/log log n). Indeed for B large these n tend to infinity (n≥P_k(B)), and the upper bound on log n implies the claimed inverse bound.

## Reproduction

- `g++ -O3 -std=c++17 scan.cpp -o scan && ./scan 100000000`
- `python3 norm_certificate.py`
- Candidate Lean algebraic core: `lake env lean research/oeis-a255916/NormObstruction.lean` from repository root.

The C++ scan builds exact two-summand membership arrays. Each nonnegative ray increases; the two signed rays also increase independently. Nonnegative summands make early cutoff exhaustive. For each n the code checks third indices in increasing order, so the first hit is its minimum. A bound of 100 million keeps all arithmetic in the displayed integer types. Observed result:

| m,j,k | First missing through 100,000,000 | Maximum minimum index | First n attaining it |
|---|---|---:|---:|
| 5,3,57 | none | 32 | 62835344 |
| 7,3,34 | none | 33 | 53298843 |
| 7,3,35 | none | 29 | 68862165 |
| 7,3,36 | none | 33 | 28070094 |
| 7,3,37 | none | 33 | 44693656 |
| 7,3,38 | none | 30 | 48767939 |
| 7,3,40 | none | 32 | 74560902 |
| 7,3,43 | none | 30 | 76120564 |
| 7,4,38 | none | 33 | 9296807 |

Independent Python factorization tests matched direct binary enumeration at every s=0,...,100000: 52930, 57065, 49502 representable values respectively. The CRT script gives a certificate for B=33 for each triple, including a 138-digit n for (5,3,57):

    209045204758691201410830538419999552226771156879092586307755117824708094657460423030519219246379965693224367582333335292444851942532888099

It is not claimed to be the least such n, nor to fail unrestricted representation.

## Verification status

Written proof and exact computations performed; independent human review and Lean kernel replay not performed. The Lean file contains candidate proofs of three square identities and the conditional finite-shift obstruction, not the CRT existence theorem, prime representation criterion, or bridge to the upstream Nat definitions. No upstream statements/categories changed. Do not claim formal verification from these files alone.
