# Erdős two-repository submission workflow

Updated: 2026-12-05. This is the canonical handoff checklist, not a live registry status page.

## One problem, one proof repository

| Role | Canonical location | Contents |
|---|---|---|
| Statement | Svyable/formal-conjectures:erdos-NNN | Faithful Lean statement, sources, small tests, necessary bridge; PR upstream |
| Proof | Svyable/erdos-NNN | Palomar Challenge, Solution, comparator.json, formalization.yaml, proof modules, manuscripts, CI, notes |
| Independent registry | Palomar entry | Exact SHA-1 commit, declaration coverage, verification/version |

Bo's FC review, Bloom's source-level feedback and Palomar registry acceptance remain separate. A completed (iii) entry does not satisfy an (i) proof-link request. Source status may be solved without a formal_proof attribute. Keep linter on.

## Bootstrap from the official starter

Use [PalomarRegistry/PalomarTemplate](https://github.com/PalomarRegistry/PalomarTemplate) as the source of truth. Target reusable GitHub template name: Svyable/erdos-template. Not created as of this snapshot; repository-administration access needed. Set up via GitHub Use this template, public repo, template-repository setting; record the upstream starter commit and sync improvements deliberately. Start each new problem from the user template (or directly from the official starter until it exists). Do not copy another problem's proof, classification, authorship or status. Replace all TEMPLATE sentinels in each real project; the starter's toy result is not a research submission.

Before first commit in a local repo, use `git init --object-format=sha1 -b main` for a new empty checkout; for a template clone inspect `git rev-parse --show-object-format` and stop unless sha1. Use `git config --show-origin --get init.defaultObjectFormat` to diagnose a conflicting default; never silently change global user config. Recheck after cloning and before remote push and submission.

## Preflight gates

Use the reusable read-only [scripts/preflight.sh](scripts/preflight.sh): copy it outside the proof working tree and run `bash /path/to/preflight.sh NNN` before migration, then `bash /path/to/preflight.sh NNN --remote` after push. The script checks the exact remote main when requested and honors the legacy 1218 URL. It does not replace mathematical or metadata verification.

Run in the actual proof checkout, not the FC fork:

```sh
set -eu
test "$(git rev-parse --show-object-format)" = sha1
test -z "$(git status --porcelain)"
sha="$(git rev-parse HEAD)"
printf '%s\n' "$sha" | grep -Eq '^[0-9a-f]{40}$'
for f in Challenge.lean Solution.lean comparator.json formalization.yaml lean-toolchain lake-manifest.json LICENSE; do
  test -s "$f"
done
git remote -v
printf 'Candidate SHA-1: %s\n' "$sha"
```

This shell preflight checks identity/transport and required files only, not math or metadata. Complete current official template checks: pinned toolchain, manifest, `lake build`, metadata validation (including repository.role and absence of sentinels), axiom audit, Comparator with independent kernels, and appropriate docs build. For conditional results explicitly label assumptions. Check exact mathematical statement and quantifier scope against metadata, README, Challenge and FC. Verify pushed SHA via GitHub and CI on that exact revision; never transfer green status to a different hash without checking content equivalence and fresh CI. Submit only after exact SHA-1 is available and accepted by intake; save status-page URL privately and public entry ID/version once published.

## Dec 5 recovery ledger: 514

- Existing Svyable/erdos-514 is public, main 2042559128de1859400316b8cf6cb985f006c1bed303e71b3cc1bcef1507997c (64-char); merged PR #1 preserved. Green CI run 47538807126 (historical repository ID 1484287994; [current location before rename](https://github.com/Svyable/erdos-514/actions/runs/47538807126), [archive location after rename](https://github.com/Svyable/erdos-514-sha256/actions/runs/47538807126)) on 64be2a5db44e135010262569ac9e842f2547c23628f350fea4d6de3b453ed8e6. Do not submit this 64-character hash or truncate.
- User reports independently reproducing SHA-1 73a282de5091764cf2d751fced4ec4217fe54e0b from the public proof repository. This establishes reported reproducibility, not remote availability; the new metadata commit changes HEAD. Recheck local format and exact current SHA after metadata changes; do not hard-code the proposed hash if HEAD changes.
- Target recovery: rename original repository to Svyable/erdos-514-sha256 (preserve PRs/history; do not delete); create new empty public Svyable/erdos-514; push the validated local SHA-1 main to the new URL with no force. No duplicate erdos-514-palomar; that older Hayman-only project is superseded, not a second intake target. The connector did not resolve it. Retain any external citations/registry records rather than claiming deletion.
- Before renaming, ensure local SHA-1 snapshot is complete and back up source, proof and manuscript; record migration provenance and check old/new content diff. Remote admin rename/create and local push were not performed in this session; GitHub connector lacks admin mutations and desktop offline. Check old name and archive name first to avoid collisions.
- From the verified SHA-1 working tree, only AFTER rename and new public repository creation: `git remote set-url origin https://github.com/Svyable/erdos-514.git`; `git push -u origin main`; `git ls-remote origin refs/heads/main`. Check exact remote commit, files, CI and metadata. If origin is absent add it instead; never push the SHA-256 clone to the new name.
- Before taking the new SHA-1 snapshot, apply the [reviewed replacement YAML](migration/514/formalization.yaml) to the local proof checkout after diffing against its actual metadata. Both project.description and status.scope now express ∃ f, ∀ ε > 0, ∀ escaping γ, not merely a uniform-exponent refutation. Reviewer line credits Bo only for FC statement/conditional deduction, not direct construction. Validate against the live schema and template, inspect diff, commit, and obtain new SHA-1. The current official template permits omission of repository for ordinary substantive development. No changes made to the historical SHA-256 proof repository.
- Submit at [intake](https://submit.palomar-registry.org/) with canonical repository and verified 40-char SHA. User completes sign-in and keeps status-page URL. No registry acceptance claimed.

## Comparator lesson from 514

User reports original elaborated mismatch despite identical source statements: Challenge resolved NormedField.toNormedCommRing for ℂ; Solution via wider Foundations imports resolved CommCStarAlgebra.toNormedCommRing. The verified old remote Challenge includes Mathlib.Analysis.CStarAlgebra.Classes and Mathlib.Basic.Complex.Basic to align import contexts. CI independent replay passed on the old SHA-256 head. For future failures inspect elaborated types with explicit/instance printing, align imports or use stable shared public types, and rerun Comparator; never weaken the statement or allowed axioms to make a mismatch disappear.

## Active problem inventory (snapshot)

| Problem | Proof workspace | FC PR / next gate |
|---|---|---|
| 514 | Svyable/erdos-514 (SHA-256 migration pending) | #8514: part (i) requires separate proof + bridge coverage, linter override removed in fork commit daa3a2d; (iii) proof awaiting SHA-1 intake |
| 460 | Svyable/erdos-460, main 1446c54e54427038b1b8339f2b9df8b582806aae | SHA-1 identifier verified; check proof scope and Comparator; do not claim truncated pointwise divergence |
| 1218 | Svyable/erdos-1218-palomar, main 251e04670db1149ddab4e1ea00a636d0a2c72d20 | #8492 merged; user reports Palomar submission on Nov 28 using this URL. Preserve it as a legacy canonical exception throughout review; do not rename, duplicate, or overstate solved variant |

Recheck all current refs, ownership, and registry status before changes. Preserve registered or pending submission URLs; naming convention yields to stable registry identity. No new proof repo or submission without authorization. Keep private submission links out of public context.
