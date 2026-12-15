# Free-variant farm

A solved declaration containing `sorry` is only a discovery lead. Run the
exact-name exclusion filter before allocating proof work:

```sh
python3 scripts/free_variant_preflight.py Erdos787.erdos_787.variants.integers
python3 -m unittest discover -s scripts -p test_free_variant_preflight.py
```

The ledger records collision evidence, not certification of other authors' proofs.
A missing entry means **needs screening**, never unclaimed. Keep evidence links
and scope notes; revalidate contested entries. Do not remove an exclusion merely
because a PR is closed or upstream still has a placeholder.

Before claim or proof work, record exact-name and problem-number/title searches
across upstream GitHub PRs (all states), external proof repositories and PRs,
Palomar, the Left to Solve board, and relevant problem forums. Verify the
published mathematical source and exact statement. Record check dates, URLs,
coverage, and any unavailable or truncated results. Unknown coverage blocks
eligibility; no match is not proof of nonexistence. Recheck immediately before
landing or external submission. Follow AGENTS.md and PROOFS.md; no gate is waived.

Expand discovery across existing solved variants in less-mined collections.
Rank survivors by proof leverage and estimated effort only after screening.
Track certified full proofs, certified reductions, supporting lemmas, newly
screened candidates and exclusions separately. Do not count this ledger or
search results as mathematical certification.

## Repeatable discovery

```sh
python3 scripts/free_variant_discover.py
python3 scripts/free_variant_discover.py --search 22 > batch.json
python3 -m unittest discover -s scripts -p 'test_free_variant*.py'
```

The discovery command is a conservative lexical inventory of six collections.
It excludes ledger entries and skips ambiguous namespaces. It may miss
declarations or misidentify placeholders; verify in Lean before proof work.
The optional bounded search uses the authenticated GitHub CLI, three workers,
and fully qualified names. Exact-title hits are collision leads, not proof
certificates. Child names are not exact matches. No match, errors and
truncation all leave eligibility unresolved. Broader searches, board,
registry and source verification remain required. The script does not write
the ledger automatically; review and record evidence first.
