# Palomar snapshot: Erdős 514

This dedicated SHA-1 branch is a copy of the public [Svyable/erdos-514 source snapshot](https://github.com/Svyable/erdos-514/commit/933ebaeddb436b0de91165406ddf3f0a7464c3312d80d55c8142f0208788ed93), whose 64-character SHA-256 commit is incompatible with Palomar's documented 40-character intake. All submitted theorem sources, toolchain, manifest, license and Comparator configuration are unchanged. The standalone legacy Riemann-mapping module, its audit, and its dedicated workflow were omitted because the two Lean files use the old non-module layout. Nothing in the selected Comparator dependency closure imports them. The submission metadata clarifies that the cardinality theorem is a project extension, not a declaration currently in PR #8514. This branch is not intended for merge into Formal Conjectures.

- Project directory: repository root.
- Comparator: `comparator-upstream.json`.
- Metadata: `palomar/upstream/formalization.yaml`.
- [Original exact-source Comparator replay](https://github.com/Svyable/erdos-514/actions/runs/47951397694). That run is evidence about the copied proof sources, not Palomar acceptance or a CI run on this branch.
- The separately developed length result, part (ii), is not in the selected configuration.
