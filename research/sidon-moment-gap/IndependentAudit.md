# Independent audit: maximal Sidon sets and signed-triple moments

Status: written proof audit. This note is not a Lean build receipt, a complete
formalization of the Sidon endpoint, or a priority certificate.

## Finite target

For a maximal strong Sidon set A in [1,N], with k=|A| and N>=10, the argument
gives

    (N - 2k^2) min(1/N, 2/k^3) < 1999/2000.

Together with the classical exact count 2N <= k^3+k, it gives the cleaner finite
polynomial endpoint

    4000 N < 1999 k^3 + 9999 k^2.

This would imply the asymptotic lower constant 4000/1999 for k^3/N. It is a
separately named lower-constant variant, not a new resolution of the original
upper-bound question in Erdős #156.

## Moment proof

Normalize x(a)=(a-(N+1)/2)/N, so x(a) lies in [-1/2,1/2].
For independent uniform copies X,Y,Z, put W=X+Y-Z and m=E X=E W.
If v=E[(X-m)^2] and q=E[(X-m)^4], finite independence gives

    Var W = 3v,
    E[(W-m)^4] = 3q+18v^2 >= 21v^2 = (7/3)(Var W)^2.

The inequality q>=v^2 follows by averaging ((X-m)^2-v)^2>=0.

Let U_N be uniform on the normalized integer grid. Its odd moments through
degree three vanish, and its second and fourth moments are

    E U_N^2 = (N^2-1)/(12N^2),
    E U_N^4 = (N^2-1)(3N^2-7)/(240N^4).

For N>=10, the second moment lies in [33/400,1/12], and the fourth is at most
1/80.

Use the probability normalization of total variation: half the L1 difference,
or one minus common mass. This is half Mathlib's unnormalized measure tvDist.
Suppose TV(W,U_N)<=t=1/2000. The union of supports lies in [-3/2,3/2], giving
|m|<=3t. After centering at m, both supports lie within [-R,R] for R=151/100.

A nonnegative test of range at most C has expectation discrepancy at most
C*TV. Therefore

    Var W >= 33/400-R^2 t,

and

    E[(W-m)^4] <= 1/80+(1/2)(3t)^2+(3t)^4+R^4 t.

The lower endpoint (7/3)(33/400-R^2 t)^2 equals

    18534436099207 / 1200000000000000,

whereas the upper endpoint equals

    241608848161 / 16000000000000.

The former is strictly larger. Thus the universal signed-triple distance
barrier is TV(W,U_N)>1/2000. This part has no Sidon assumption.

## Maximality bridge

An unused point x fails to extend a strong Sidon set exactly when

    x=a+b-c   or   2x=a+b

for old elements. Exclude occupied points, integer midpoints of two distinct
old points, and diagonal triple values 2a-b with a!=b. This exceptional set has
at most

    k + k(k-1)/2 + k(k-1) = (3k^2-k)/2 <= 2k^2

points. Every remaining interval point has a representation a+b-c with a!=b,
and swapping a,b provides two distinct ordered triple representations.
Its mass under W is at least 2/k^3. The common mass with U_N is at least

    (N-2k^2) min(1/N,2/k^3).

The distance barrier supplies the finite target.

## Polynomial corollary

The exact elementary blocker count is 2N<=k^3+k. Thus

    min(1/N,2/k^3) >= 2/(k^3+k).

If N-2k^2>=0, the overlap inequality implies

    4000N < 1999k^3+8000k^2+1999k
          <= 1999k^3+9999k^2.

If N<2k^2, the last inequality is immediate. Nonemptiness holds for maximal
Sidon sets in a nonempty interval.

## Dependency ledger

The universal fourth-moment calculation, finite common-mass bound, arithmetic
grid moments, and maximality witness counts are distinct obligations. The
finite distribution must be explicitly pushed forward along the integer
triple map before these pieces are composed. A certified moment inequality
does not automatically certify the maximal-Sidon endpoint.

## Prior-art check

The following public sources were inspected on 2026-12-12:

* The author-maintained lower-bound note, updated September 24, already records
  N <= (k^3+k)/2:
  https://erdosproblems.ai/wiki/research/erdos_156/foundations/lower_bound
* Howe, Huffman, Kohlmeyer, Kruer, Small maximal integer Sidon sets by finite
  phase colorings, Hexagon 2611.00767v1, November 21, proves the cubic-root
  upper order. The accessible Hexagon edition states CC BY 4.0:
  https://hexagonmath.org/2611.00767v1
* Searches for the exact 4000/1999 constant, maximal-Sidon moment obstructions,
  and stronger lower constants did not locate a collision. Search coverage is
  incomplete; mathematical priority is not certified.

No source proof code was copied for the moment obstruction.
