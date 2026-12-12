# Cyclic defect edit stability (research claim and written proof)

Scope: isolated supporting lemma for the Singer repair attack on Erdős #30. Not a solution or Lean certificate. Claim: this branch investigates edit stability only; the HZ profile transfer remains separate. PR #38 and its branch were not accessible through the connector, so the functional below is explicitly defined rather than assumed identical to that PR's functional.

## Specification

Let v be odd, D a perfect cyclic difference set, and B an integer Sidon set in [0,v-1]. Put d=|D\\B|, i=|B\\D|. For 1<=j<=H< v/2, let c_A(j) count unordered pairs in A of circular distance j. Thus c_D(j)=1. Define Z_H=sum (1-c_B(j))_+, P_H=sum (c_B(j)-1)_+, and weighted analogues with arbitrary weights 0<=w_j<=H. 

## Finite lemma

Set L(H)=floor((1+sqrt(1+8(H-1)))/2). Every interval of H consecutive integers contains at most L(H) marks of an integer Sidon set: its choose(k,2) distinct positive differences lie in [1,H-1]. This applies to D as well, since perfect cyclic difference uniqueness implies integer Sidon uniqueness.

For a fixed point x, the other points at circular distance <=H belong to two cyclic arcs of H residues each. Splitting at the linear cut produces at most three ordinary intervals in total, hence at most 3L(H) neighbors in either A=D or A=B. (The two arcs are disjoint and at most one wraps.) 

Every missing class j had its unique D pair destroyed by a deletion. Charge it to a deleted endpoint. Every excess pair class j has at most one pair entirely in D, hence its excess is at most the number of pairs incident to an insertion. Charging these gives

Z_H <= 3d L(H), P_H <= 3i L(H).
For the weighted versions Z_w <= 3Hd L(H), P_w <= 3Hi L(H).

In particular, for H comparable to m=|D|, Z_w/(mH)=O(d/sqrt(m)) and P_w/(mH)=O(i/sqrt(m)). If both edit counts are o(sqrt(m)), the weighted absolute defect vanishes. If only deletions are subcritical, the missing-class defect still vanishes even with critical insertions. Thus a positive *missing-class* lower bound is a higher-value inverse target than an absolute-defect lower bound for the deletion-only regime.

## Exact global ledger

For all circular distance classes 1..(v-1)/2, Z-P=(v-1)/2-choose(|B|,2), by summing 1-c_B(j). This uses unordered pairs classified by min(integer positive difference,v-difference), not directed modular differences. For integer Sidon B, c_B(j)<=2. At matched size |B|=|D|, Z=P globally, but this does not imply local equality at H. In particular global equality cannot replace a local missing-class lower bound.

## Remaining gaps / reduction direction

If H comparable to m and an HZ near-extremality theorem forces Z_w/(mH)>=c>0 along every relevant sequence, then d>=c m/(3L(H))=Omega(sqrt(m)), independently of insertion count. If it forces only absolute defect, the conclusion is merely d+i=Omega(sqrt(m)). These are conditional implications, not a proof of the HZ premise or of #30.

Next: inspect the actual HZ kernel and prove a one-sided missing-class lower bound or find a counterexample. Check the exact scale and normalization in PR #38 before composing. Lean certification and finite replay have not been run; novelty not checked. No upstream Lean files changed.
