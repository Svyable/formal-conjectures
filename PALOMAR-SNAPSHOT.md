# Erdős 514: five-theorem Palomar snapshot

This branch is a SHA-1 copy of the public [Svyable/erdos-514 proof snapshot](https://github.com/Svyable/erdos-514/commit/933ebaeddb436b0de91165406ddf3f0a7464c3312d80d55c8142f0208788ed93), whose 64-character SHA-256 identifier is incompatible with Palomar's documented 40-character intake. This branch is not meant to merge into Formal Conjectures.

Use the default paths for all three fields: repository root, `comparator.json`, and `formalization.yaml`. The one Comparator configuration is byte-for-byte the previously verified five-theorem `comparator-upstream.json` and still selects `UpstreamChallenge` and `UpstreamSolution`. It covers four declarations in Formal Conjectures PR #8514 and the separate exact dominating-number result, not the part (ii) length theorem.

The selected Lean sources, toolchain, manifest, and license are unchanged. This snapshot omits two unused non-module Riemann-mapping research files and removes alternative intake configurations to make the selected package unambiguous. Metadata describes this package and credits the underlying work. See the [exact-source Comparator replay](https://github.com/Svyable/erdos-514/actions/runs/47951397694) and the [original research repository](https://github.com/Svyable/erdos-514). This is not Palomar acceptance.
