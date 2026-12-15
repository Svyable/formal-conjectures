# Exact collision ledger and signed-copy obstruction

Date: 2026-12-12. Svyable research branch. Apache-2.0. AI-assisted proof development.

**Status:** unconditional written proofs and Lean proof-source candidates. The finite Python replays below passed. The pinned kernel build and the 27-declaration axiom audit have not yet returned successfully. Do not label this scope PURE or merge it on finite tests alone. The full Erdős #840 statement is unchanged.

## Exact specifications

For finite A ⊆ ℤ, define

    D(A) = choose(|A|+1,2) − |A+A|,
    R_A(d) = |{x∈A : x+d∈A}|.

The sumset includes diagonal sums a+a. A representation is a pair (a,b) with a≤b. Define

    W_d(A) = {(x,y+d) : x<y; x,y,x+d,y+d∈A}.

### 1. Complete positive-difference ledger

For every finite A ⊆ ℤ,

    D(A) = |⋃_{d∈A−A, d>0} W_d(A)|.

Declarations: **all_shift_card** (addition form), **all_shift_defect** (defect form), namespace NovelVariants.CollisionLedger.

For any finite set E of positive shifts,

    |⋃_{d∈E} W_d(A)| + |A+A| ≤ choose(|A|+1,2).

Declaration: **multi_shift_card**. Overlap is charged once, through the union. For positive d,e, **two_shift_card** gives

    choose(R_A(d),2) + choose(R_A(e),2) + |A+A|
      ≤ choose(|A|+1,2) + |W_d(A)∩W_e(A)|.

The correction handles d=e too.

### 2. Popular-shift bound

For every d>0,

    choose(R_A(d),2) + |A+A| ≤ choose(|A|+1,2).

Declarations: **popular_shift_card**, **popular_shift_defect**.

### 3. Three signed copies, with arbitrary overlap

Let B⊆ℤ be finite, let σ₀,σ₁,σ₂∈{−1,1}, and let c₀,c₁,c₂ be pairwise distinct. Put

    A = (c₀+σ₀B) ∪ (c₁+σ₁B) ∪ (c₂+σ₂B),  m=|B|,  n=|A|.

Then

    choose(m,2) + |A+A| ≤ choose(n+1,2),
    n ≤ 3m.

The seed need not be Sidon; the actual copies may overlap. Declarations: **threeSignedLayers_budget**, **threeSignedLayers_card_le**, namespace NovelVariants.SignedLayers. The ambient-set form is **three_signed_layers_budget**.

Two same-orientation copies at distinct centers suffice. **two_injective_translates_budget** permits any fixed injective seed map in both copies. It does not permit unrelated dilation maps.

For unequal seeds B,C, two same-orientation copies at distinct centers inside A give

    choose(|B∩C|,2) + |A+A| ≤ choose(|A|+1,2).

Declaration: **two_layer_intersection_budget**.

## Backward proof chain

Choose the representation with largest smaller summand as canonical in each sum fiber. It is unique because the smaller summand and total sum determine the larger summand.

1. For d>0 and starts x<y, (x,y+d) has the same sum as the sorted pair (y,x+d). The new smaller summand is strictly larger than x. Thus every witness is noncanonical.
2. For fixed d, the witness map is injective. Hence |W_d|=choose(R_A(d),2).
3. Conversely, if (a,b) has a better representation (u,v), where a<u≤v and a+b=u+v, take d=u−a and starts (a,v). Then a+d=u and v+d=b. This detects (a,b) in W_d for an actual positive difference.
4. Thus the witness union is exactly the noncanonical set. One canonical representation survives per distinct sum, yielding the exact identity.
5. Among three signs two agree. Their distinct centers give a positive translation after ordering the centers. A translated copy of B injects into that shift's start set, supplying the quadratic bill.

FiniteImage.lean isolates the reusable finite-map argument. Removing marked elements with strictly better same-image representatives preserves the image. It does not require injectivity of the improvement map. Complete marks and a rank separating elements of each fiber turn the inequality into equality.

## Written asymptotic consequence

For m≥1, the three-copy union has m≤n≤3m, so

    D(A)/choose(n+1,2) ≥ (m−1)/(3(3m+1)).

Along such families with m→∞ the relative deficit has lower limit at least 1/9, excluding quasi-Sidon families of this form. This is an asymptotic consequence, not a finite uniform 1/9 bound. These ratio/limit statements are written deductions, not additional audited Lean declarations. For k>3 copies, the current one-pair proof alone gives 1/k² asymptotically.

## Falsifiers and boundaries

| Control | Exact result | Purpose |
|---|---|---|
| A=∅ or {0} | D=0 | Boundary cases. |
| A={0,1,10,11}, d=10 | D=1=choose(R_A(d),2) | Sharpness. |
| A={0,1,2,3} | D=3; W₁∩W₂={(0,3)} | Naive bills 3+1=4 overcount; corrected union has size 3. |
| A={0,1}, d=0 | Proposed bill 1 exceeds D=0 | Positive shift required. |
| B={0,1,4,10}, centers (0,0,100), signs (+,+,−) | D=3<6 | Distinct centers required. |
| B={0,1}, maps b, 3+4b, 15+16b | Union {0,1,3,7,15,31} has D=0 | Unrelated slopes do not inherit the theorem. |
| B={0,1,4,10}, copies B and 40−B | D=3<6 | Two opposite orientations alone do not suffice. |

Audit.lean has exact theorem-type checks and kernel decide examples, still pending compilation. No native_decide is used.

Definition-level Python replay passed on source commit **83db1628303b179e2c0a541e588e49af42e913c5**:

- check_ledger.py: 512 complete-union identities, 14,336 two-shift corrections, and hypothesis controls.
- check_signed.py: 2,048 overlapping three-copy and 2,048 unequal-seed configurations, plus sharpness and negative controls.
- check.py: 45,056 popular-shift checks (6,239 equalities), 62 equal-seed patterns, 32,768 unequal-seed patterns, 1,539 one-repeated-sum sets with 4,653 window checks, and 29 cyclic anchor cases.

The last script also tests separate written candidates in WRITTEN_CANDIDATES.md; those tests confer neither Lean certification nor novelty.

## Build and audit

Pinned Lean: **leanprover/lean4:v4.33.1**, executable commit **819816b2e0a3bf405af45ae5c7af2491d8f5bee6**.

Pinned Mathlib: **0df444a360eaa60ab8c11dca51a86af692955474**. The repository manifest is unchanged.

~~~sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake exe cache get \
  Mathlib.Data.Finset.Max Mathlib.Data.Finset.Prod \
  Mathlib.Algebra.Group.Pointwise.Finset.Basic
bash research/novel-variants-20261212/verify.sh
~~~

The verifier compiles all three modules with warnings fatal, checks exact statement types, requires 27 axiom reports using only propext, Classical.choice, and Quot.sound, rejects source admissions/custom axiom declarations, and runs finite replays. The scoped workflow checks the PR head SHA.

**Observed execution wall:** the runtime repeatedly disconnected. Even a one-line Lean program subsequently stalled while loading core files. A matching pinned Mathlib cache was found and direct compilation started, but no successful result is recorded. GitHub returned no matching push or PR workflow run. A fallback CPU job was rejected with HTTP 402; no compute job started.

A workflow file, source review, or passing finite examples is not a green build.

## Duplicate and license boundary

Independent derivation and a new repository addition do not establish mathematical priority.

- [Sully2490/erdos-840 report, immutable revision](https://github.com/Sully2490/erdos-840/blob/4051f01202ecbd5db3cdfda571a6ec681f910ac6/REPORT.md) already discusses repeated-translate quadratic collisions (§3) and signed multicenter templates (§7). Its separate upper-bound certification has not been replayed here.
- [FC PR 8281](https://github.com/google-deepmind/formal-conjectures/pull/8281) is a classical Erdős–Freud donor.
- The historical #864 repeated-difference identity appears in the existing [#864 working report](https://www.erdosproblemaday.com/report/864): duplicate/donor, not a new claim.
- This repository is Apache-2.0. No external proof code was copied. Attribution does not transfer another project's proof status.

No exhaustive Palomar duplicate clearance was achieved. No row is registry-click-ready.

## Exact remaining walls

**Implementation:** obtain exit 0 for this source at an immutable commit, all 27 standard-axiom reports, and an exact-head CI run. Resolve compiler errors before upgrading status.

**Mathematics:** the complete ledger is an identity; it does not itself lower-bound the witness union. Progress toward #840 requires a nonvanishing deficit for relevant arbitrary dense interval sets, without assuming repeated signed copies. The next attack is an overlap/concentration estimate for actual W_d sets that survives the possibility of many shifts sharing one representation.

Reflected constructions are a necessary control: witnesses from many shifts can concentrate in few sum fibers. Summing separate shift bills is already killed by the four-point example.

The disjoint-layer block-sum theorem in WRITTEN_CANDIDATES.md remains a separate unformalized statement. The full #840 IsLUB/optimal-constant theorem is neither proved nor modified.

### THEOREM | FALSIFIER | EXACT WALL

- Complete positive-shift union equals deficit | {0,1,2,3} kills uncorrected summation | kernel gate pending; global lower bound on the union unproved.
- Three signed copies incur choose(m,2) deficit | repeated centers and unrelated slopes | arbitrary quasi-Sidon sets need not have this form.
- Unequal same-orientation seeds incur choose(|B∩C|,2) deficit | small or empty seed intersection | common-seed mass requires independent control.
