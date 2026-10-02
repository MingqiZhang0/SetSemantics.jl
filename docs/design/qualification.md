# Design campaign qualification and preservation

Date: 2026-10-02 America/Denver. Julia 1.13.0.
Base: 5d729959754e8c8588e6a89ee4d48822862c05ea.
This note records design assertions and unchanged-production preservation only.

- Direct `julia --startup-file=no --project=. test/runtests.jl`: exit 0.
  Final groups included Phase H 93/93, Phase I 242/242 and composed workflows
  35/35, deterministic property/fuzz 451/451, constitutional 40/40,
  dispatch/inference 16/16. No new official aggregate count is claimed.
- Design runner: prototypes/fresh model/owners/characterization/ambiguities pass.
  Detailed logs accompany this note. No BIND-13 repair is claimed.
- Existing owner totals: 273/273 provenance, 123/123 BIND-11, 41/41 BIND-12.
- Full mutation and fresh-depot full qualification were not run: no production
  repair exists. Fresh process uses actual raw syntax wire, not proof transport.
- Official test entry excludes test/design; Project version remains 0.2.0.

Final Git preservation is retained in preservation.log. This file intentionally
omits its own commit hash; final HEAD and diff statistics are reported in chat.
No remote operation, new tag/release, merge/rebase/amend or forward-port occurred.
