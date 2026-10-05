# Julia 1.13.0 → 1.13.1 Runtime Migration Report

- Source release: v0.2.2
- Release commit: 786d7fa3ee3cd2f575a641392bbf385640f9fe4f
- Historical release runtime: Julia 1.13.0
- Target post-v0.2.2 development runtime: Julia 1.13.1
- Semantic production changes: NONE
- Migration date: 2026-10-05
- Branch: codex/julia-1.13.1-runtime-migration

> v0.2.2 remains historically sealed and published under Julia 1.13.0.
> This report does not rewrite that fact. The correct statement is:
> the post-v0.2.2 development baseline migrated to Julia 1.13.1 after
> independent A/B evidence said it may.

This was a controlled A/B experiment: same tree (786d7fa3), same semantic
payload, same test corpus, same mutation corpus, same machine, same OS, same
dependency graph. The only variable was the Julia patch runtime.

## 1. Runtime metadata

| | Control | Target |
| --- | --- | --- |
| VERSION | 1.13.0 | 1.13.1 |
| Executable | C:\Users\pc\.julia\juliaup\julia-1.13.0+0.x64.w64.mingw32\bin\julia.exe | C:\Users\pc\.julia\juliaup\julia-1.13.1+0.x64.w64.mingw32\bin\julia.exe |
| Build commit | d1c37793dd2ab0de6bca636e1d7f2ceb43150a9c | 96ca370cf0e339faf45a7ba863793f6c7c6980fb |
| Sys.ARCH | x86_64 | x86_64 |
| Sys.KERNEL | NT | NT |
| Sys.CPU_NAME | alderlake | alderlake |

Architectures identical: yes.

## 2. Environment

- OS: Windows 11 (Microsoft Windows NT 10.0.26300.0)
- CPU: 12th Gen Intel Core i7-12700H, 20 logical processors
- Memory: 16,911,339,520 bytes (~16 GB)
- Juliaup: default channel `release` (floating). Before migration: release = 1.13.0. After migration: release = 1.13.1 (channel policy unchanged; the floating channel resolved to the new patch via `juliaup update`, per Case D2). Exact channels `1.13.0` and `1.13.1` both installed; 1.13.0 retained as regression control until the v0.3 forward-port completes.
- Directory override: none.
- JULIAUP_CHANNEL / JULIA_PROJECT / JULIA_LOAD_PATH / JULIA_DEPOT_PATH / JULIA_NUM_THREADS: all unset.
- A/B lanes used explicit selectors (`julia +1.13.0` / `julia +1.13.1`) and isolated temporary depots; the shared user depot was not used as A/B evidence.
- Julia threads: 1 (default; JULIA_NUM_THREADS unset) on both lanes. Benchmarks additionally pinned `--threads=1 --startup-file=no`.

## 3. Dependency graph

- Root Manifest: absent before, during (transient instantiate artefacts removed immediately), and after.
- Non-stdlib dependency set on both runtimes: EMPTY (the only `[deps]` entry is SHA, a bundled stdlib).
- `Pkg.dependencies()` under isolated depots, both runtimes:
  `SHA | ea8e919c-243c-51af-8825-aaa63cd721ce | 1.0.0 | direct=true | stdlib=true`
- Non-stdlib graphs equal: yes → DEPENDENCY_GRAPH_CONTROLLED.
- Pinned-dependency lane: not needed (no non-stdlib drift is possible).
- Stdlib differences are part of the runtime variable and are classified as such.

## 4. Correctness

| Lane | Julia 1.13.0 | Julia 1.13.1 |
| --- | --- | --- |
| Package load smoke | PASS | PASS |
| Focused Phase F | 2103/2103 | 2103/2103 |
| FP-3B0-01 owner | 127 assertions / 15 testsets, PASS | 127 assertions / 15 testsets, PASS |
| BIND-11 | PASS | PASS |
| BIND-12 | PASS | PASS |
| BIND-13 | PASS | PASS |
| BIND-14 | PASS | PASS |
| IV-021-01 | PASS | PASS |
| Scoped provenance | PASS | PASS |
| Formation firewall (Phase F domain firewall + Phase E portability firewall) | PASS | PASS |
| Authority probes (BIND-13 structural authority) | PASS | PASS |
| Finite reasoning (Phase H) | PASS | PASS |
| Property/fuzz | 451/451 | 451/451 |
| Constitutional | 40/40 | 40/40 |
| Dispatch/inference | 16/16 | 16/16 |
| Ambiguity | 0 | 0 |
| Full suite | 8265/8265, 134 summaries, 403 s | 8265/8265, 134 summaries, 373 s |
| Mutation campaign | 24/24 KILLED | 24/24 KILLED |
| Mutation attribution | baseline | byte-identical attribution list |
| Fresh audit (fresh copy + fresh depot + offline registry + Pkg.test) | PASS | PASS |

Per-testset assertion counts are identical between runtimes (a superficial
93-assertion gap was a log-parsing artifact of the `1m04.1s` time format and
was resolved; both lanes total 8265).

New warnings under 1.13.1: NONE (all instantiate/precompile/load/test logs
scanned; no deprecation, inference, precompile, or correctness-relevant
warnings).

## 5. Deterministic semantic artifacts

Harness: `scripts/diagnostics/julia_1_13_1_runtime_ab.jl` (migration-only;
uses the internal `_wformal`/`_rformal` canonical codec path already pinned by
existing oracles; never `Base.hash`). 16 fixtures. Fixture-body bytes of the
report are byte-identical between runtimes; only the VERSION header differs
(by design).

| fixture | type equal | bytes equal | digest equal | portable status equal |
| --- | --- | --- | --- | --- |
| bind11_zero_capture | yes | yes | yes | yes (true) |
| bind12_qualification | yes | NA (scoped recipe, never encoded) | NA (scoped) | yes (false) |
| bind13_structural_application | yes | yes | yes | yes (true) |
| bind14_source_retention | yes | NA (scoped recipe, never encoded) | NA (scoped) | yes (false) |
| emptyset_membership | yes | yes | yes | yes (true) |
| fp3b001_bv_comprehension | yes | yes | yes | yes (true) |
| fp3b001_bv_family | yes | yes | yes | yes (true) |
| fp3b001_nested_forall | yes | yes | yes | yes (true) |
| full_target_preimage | yes | yes | yes | yes (true) |
| ground_comprehension | yes | yes | yes | yes (true) |
| ground_exists | yes | yes | yes | yes (true) |
| ground_forall | yes | yes | yes | yes (true) |
| ground_map_application | yes | yes | yes | yes (true) |
| ground_pair | yes | yes | yes | yes (true) |
| ground_set_family | yes | yes | yes | yes (true) |
| iv02101_deferred_family_index | yes | yes | yes | yes (true) |

Ground fixture digests additionally match the historical v0.2.1-pinned digest
values recorded in test/hardening/bind14_family_index_integration.jl.

## 6. Codec / fresh-process replay

All 14 portable fixtures, both directions, each operation in a fresh process
with isolated depots: 28/28 `decode_ok` with `digest_match=true` and
`bytes_match=true`.

| direction | result |
| --- | --- |
| encode 1.13.0 → decode 1.13.1 | 14/14 PASS |
| encode 1.13.1 → decode 1.13.0 | 14/14 PASS |

Private scoped recipes (bind12_qualification, bind14_source_retention) are
correctly refused by the encoder on both runtimes (`skip_not_portable`).

## 7. Inference / dispatch deep check

Hot paths inspected via `Base.infer_return_type` (migration-only probe):
canonicalize, semantic_digest (term and family), map_apply_term (ground),
`_binder_local_membership_fact`, `_lower_scoped_map_application`,
family_value (ground). A/B output byte-identical: no new `Any` instability,
no lost concreteness, no new dynamic dispatch, ambiguity 0 on both runtimes.
(`_lower_recipe` is `@nospecializeinfer` by design and was excluded as an
inference oracle.)

## 8. Performance — PERF-CONTEXTUAL-REDUCTION-DEPTH

Benchmark: `scripts/diagnostics/julia_1_13_1_perf_depth.jl` (migration-only;
FP-3B0-01 envelope with an N-link live chain of source-retaining scoped map
applications closed by EmptySet membership, then `canonicalize`; Base `@timed`;
rebuilt per rep; warmup excluded; `--threads=1 --startup-file=no`; isolated
depots; runtime order alternated per rep to avoid thermal drift bias).

| depth | 1.13.0 median wall (s) | 1.13.1 median wall (s) | ratio | alloc ratio | classification |
| --- | --- | --- | --- | --- | --- |
| 4 | 0.00164 (n=5) | 0.00212 (n=5) | 1.29 | 1.00 | UNCHANGED_WITHIN_NOISE (ms-level) |
| 8 | 0.03985 (n=5) | 0.03967 (n=5) | 1.00 | 1.00 | UNCHANGED_WITHIN_NOISE |
| 12 | 1.0232 (n=5) | 1.0899 (n=5) | 1.06 | 1.00 | UNCHANGED_WITHIN_NOISE |
| 16 | 22.065 (n=3) | 21.967 (n=3) | 1.00 | 1.00 | UNCHANGED_WITHIN_NOISE |
| 20 | 457.35 (n=1) | 447.25 (n=1) | 0.98 | 1.00 | UNCHANGED_WITHIN_NOISE (single-rep, informational) |
| 24 | not run | not run | — | — | INCONCLUSIVE (extrapolated ≈ hours at ~2.1×/level) |
| 32 | not run | not run | — | — | INCONCLUSIVE_AT_DEPTH_32 (extrapolated ≈ days; consistent with the historical >2.5 min interruption) |

Allocations are identical between runtimes within 80 bytes per workload
(runtime metadata width). GC time at depths 12/16 is marginally higher on
1.13.1 with equal wall time; not a regression.

No confirmatory rerun was required: no depth showed a slowdown approaching the
blocking criteria (≥20% median at two adjacent core depths, or ≥30% sustained
at depth 16).

PERF-CONTEXTUAL-REDUCTION-DEPTH status: UNCHANGED — the debt persists
(depth 20 already costs ~450 s and ~528 GB cumulative allocation on both
runtimes). No runtime improvement observed; underlying algorithmic debt
remains open and is not discharged by this migration. It was not a migration
blocker because there is no regression.

## 9. Cold / startup secondary metrics

| metric | 1.13.0 | 1.13.1 |
| --- | --- | --- |
| Pkg.instantiate wall (fresh depot, registry download dominated) | 9.76 s | 10.69 s |
| SetSemantics precompile wall (cold) | 2.2 s | 3.3 s |
| Warm package load | 0.019 s | 0.038 s |
| Full suite wall | 403 s | 373 s |

Secondary metrics only; no hang, segfault, or compile-time blowup observed.

## 10. PowerShell / Windows operational check

| runner | invocation | child Julia | exit codes | result |
| --- | --- | --- | --- | --- |
| scripts/hardening/run_mutation_campaign.ps1 | `-Julia <exact 1.13.1 exe>` | 1.13.1 (children via `& $Julia`) | propagated (expected mutant child failures contained; campaign exit 0) | PASS (24/24) |
| scripts/hardening/run_fresh_audit.ps1 | `-Julia <exact 1.13.1 exe>` | 1.13.1 (`Pkg.test` child via `Base.julia_cmd()`) | propagated | PASS |
| scripts/hardening/run_focused_matrix.ps1 | exercised via phase_runner.jl lanes on both runtimes | matches invoking runtime | propagated | PASS |

`Base.julia_cmd().exec[1]` verified to resolve to the exact same executable as
the parent on both runtimes — no parent=1.13.1 / child=1.13.0 fallback is
possible through Pkg or the runners. Quoting, temp directories, cleanup, and
stdout/stderr capture behaved identically on both runtimes.

## 11. Runtime-pin inventory

| path | old | classification | action | new | reason |
| --- | --- | --- | --- | --- | --- |
| Project.toml `[compat] julia` | `1.13` | PACKAGE_COMPAT_RANGE | KEEP | `1.13` | compat range, not a dev-runtime pin; v0.2.2 proved 1.13.0 works and nothing abandons it |
| README.md "Julia 1.13 or newer is required" | 1.13 | PACKAGE_COMPAT_RANGE (docs) | KEEP | 1.13 | same; no current-development-runtime field exists, and none was invented |
| scripts/hardening/*.ps1 | plain `julia` param default | no pin | KEEP | plain `julia` | package must not gain a Juliaup dependency |
| scripts/design/run_structural_derivation_design.ps1 | hardcoded 1.13.0 exe path | HISTORICAL_EVIDENCE (v0.2.1 campaign tooling) | KEEP | unchanged | historical campaign artefact |
| scripts/triage/run_bind13_triage.ps1 | hardcoded 1.13.0 exe path | HISTORICAL_EVIDENCE (v0.2.1 campaign tooling) | KEEP | unchanged | historical campaign artefact |
| docs/** (incl. V0.2.2_Release_Seal_Report.md) and docs/repair logs | Julia 1.13.0 records | RELEASE_EVIDENCE / HISTORICAL_EVIDENCE | KEEP | unchanged | history is immutable; v0.2.2 was sealed on 1.13.0 |
| CI | — | — | none exists | — | — |

No stale current-baseline reference remains: the repository carried no exact
current-runtime pin outside historical artefacts, so no pin required editing.
The Juliaup default was not re-pointed at an exact channel: the user's policy
is the floating `release` channel, which now resolves to 1.13.1.

## 12. Anchors and immutability

- v0.2.2 tag object 8733d11c91d80b7795338b63cabba5b245ea3943, peeled
  786d7fa3ee3cd2f575a641392bbf385640f9fe4f — unchanged locally and on origin.
- v0.2.1 49d1316886f8f3534fe906718a302031128a81a8 — unchanged.
- v0.2.0 38f6e69a55d0c83e6d3fc7d6d80392f9550f01a6 — unchanged.
- Protected v0.3 codex/v0.3-split-foundation-prototypes
  71ab6d7c4918a574aa85b891260438b79959140a — unchanged.
- Blocked forward-port codex/v0.3-forward-port-v0.2.1-semantics
  ea479aa4b4385e5b1616f3c0ecb568dc4019c10a — unchanged.
- Research note SetSemantics_v0.2_Research_Design.md SHA-256
  61B63D4A9F918CDF6804915A135F00CC9EA6680E79F875DBA85C463AC42B1D41 — unchanged.
- Production src tree: INITIAL_SRC_TREE = f54bad1c1197aa46bf40c967f3df18217487206c;
  FINAL_SRC_TREE identical (zero diff under src/**).
- Project version: 0.2.2 (no bump; no 0.2.3). Root Manifest: absent.
- No tag, no push, no release, no v0.3 change.

## 13. Outcome

```text
JULIA_1_13_1_VALIDATION_GATE_PASS
JULIA_1_13_1_RUNTIME_MIGRATION_PASS
POST_V022_DEVELOPMENT_RUNTIME_BASELINE_1_13_1_READY
READY_TO_RESUME_V03_FROM_EA479AA
```

Next campaign (not started here): SetSemantics v0.2.2 Semantic Delta → v0.3
Forward-Port Continuation under Julia 1.13.1, resuming from
ea479aa4b4385e5b1616f3c0ecb568dc4019c10a, with runtime-baseline delta and
semantic delta kept as distinguishable commits.
