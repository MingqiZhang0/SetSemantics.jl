# SetSemantics Test Dependency Graph

This document defines the post-v0.2.0 cross-phase test-governance graph. The
machine-readable source is
[`test/governance/dependency_graph.toml`](../test/governance/dependency_graph.toml).
Its validator checks stable IDs, endpoints, edge types, required lens evidence,
testset markers, workflows, findings, mutation owners, and theorem-status
labels. Run the focused check with
`powershell -NoProfile -ExecutionPolicy Bypass -File scripts/hardening/run_dependency_graph.ps1`.

The graph models direct semantic dependencies and trust boundaries. It does not
create a pairwise phase matrix: an edge exists only where a public contract,
authority flow, identity boundary, replay path, state transition, or explicit
firewall connects its producer and consumer.

## Canonical phase table

| Node | Phase | Responsibility |
|---|---|---|
| `NODE-A` | A — Formal IR and binders | Formal kinds, terms and formulas, semantic identity, binders, and capture-safe substitution. |
| `NODE-B` | B — Scoped formation | Exact formation qualification, formation contexts, setoid boundaries, and scoped constructors. |
| `NODE-C` | C — Closed proof kernel | Closed natural-deduction certificate language and exact-target kernel checking. |
| `NODE-D` | D — Theory, admission, and portable proof artifacts | Theory/declaration identity, mathematical admission, checked artifacts, provenance, portable bundles, and defensive replay. |
| `NODE-E` | E — Runtime/formal bridge | Theory-bound runtime interpretations, term realization, observations, formal judgments, and comparison diagnostics. |
| `NODE-F` | F — Formal set calculus | Semantic set terms, bounded set operations, powersets, and the semantic-set/formation boundary. |
| `NODE-G` | G — Formal map and relation calculus | Typed signatures, composition, image/preimage, graphs, respectfulness, and quotient-descent propositions. |
| `NODE-H` | H — Certified finite reasoning | Finite presentations, proof/refutation generation, checked certificates, decisions, and diagnostic traces. |
| `NODE-I` | I — Structured proof workflows | Proof elaboration, session state, structured goals, checked theorem construction, and research-style composition. |

## Construction dependency graph

An arrow means the consumer directly uses the producer's semantic contract.
The construction subgraph is required to remain acyclic.

```text
A -> B
A, B -> C
A, C -> D
A, D -> E
A, B -> F
A, B, F -> G
B, D, F, G -> H
A, B, C, D, F, G, H -> I
```

Stable edge IDs for these direct dependencies are:

| Producer → consumer | Edge IDs |
|---|---|
| A → B | `DEP-A-B-01` |
| A/B → C | `DEP-A-C-01`, `DEP-B-C-01` |
| A/C → D | `DEP-A-D-01`, `DEP-C-D-01` |
| A/D → E | `DEP-A-E-01`, `DEP-D-E-01` |
| A/B → F | `DEP-A-F-01`, `DEP-B-F-01` |
| A/B/F → G | `DEP-A-G-01`, `DEP-B-G-01`, `DEP-F-G-01` |
| B/D/F/G → H | `DEP-B-H-01`, `DEP-D-H-01`, `DEP-F-H-01`, `DEP-G-H-01` |
| A/B/C/D/F/G/H → I | `DEP-A-I-01`, `DEP-B-I-01`, `DEP-C-I-01`, `DEP-D-I-01`, `DEP-F-I-01`, `DEP-G-I-01`, `DEP-H-I-01` |

Phase-to-phase arrows show direct use, while edge contracts state the actual
qualification boundary. They should not be read as claims that a consumer
depends on every internal helper of its producer.

## Authority flow graph

Authority edges trace artifacts that may carry mathematical proof authority.
They are distinct from construction edges and need not form one graph with the
same direction or topology.

```text
formal formula -> kernel target
kernel-accepted certificate -> CheckedProofArtifact
CheckedProofArtifact -> theorem admission
Phase H checked proof/refutation -> Phase D theorem authority
Phase H checked artifact -> Phase I exact premise
Phase I elaboration -> Phase C certificate -> kernel acceptance
Phase I checked result -> Phase D theorem/artifact
portable Phase D bundle -> fresh replay -> canonical re-encoding
```

The manifest IDs are `AUTH-A-C-01`, `AUTH-C-D-01`, `AUTH-D-D-01`,
`AUTH-H-D-01`, `AUTH-D-I-01`, `AUTH-H-I-01`, `AUTH-I-C-01`, and
`AUTH-I-D-01`. Replay paths are recorded separately as `REPLAY-D-D-01`,
`REPLAY-H-D-01`, and `REPLAY-I-D-01`.

## Forbidden flow / firewall graph

`FW` edges are must-not-cross contracts. They are release qualification
artifacts, not merely notes about implementation detail.

| Edge | Forbidden flow |
|---|---|
| `FW-F-B-01` | Semantic Phase F sets, including direct or product-wrapped sets, becoming core formation domains. |
| `FW-G-B-01` | A `SetKind` map-result term acquiring core formation authority. |
| `FW-F-B-02` | A derived membership proposition silently promoting structural formation. Explicit formation transport remains deferred. |
| `FW-E-D-01` | Runtime observations or comparison diagnostics becoming checked proof evidence or theorem admission. |
| `FW-E-C-01` | Runtime judgments becoming kernel premises or certificates. |
| `FW-H-D-01` | Finite decision results, traces, or witness/counterexample paths becoming checked proof evidence. |
| `FW-H-D-02` | A complete search with unknown cases and no counterexample becoming an automatic proof. |
| `FW-G-D-01` | A constructed theorem statement, especially G-THM-04/05/06, implying proof status. |
| `FW-D-I-01` | A foreign-theory artifact becoming local Phase I evidence because its target or label looks the same. |
| `FW-I-I-01` | A display name or summary from another session transferring evidence identity. |
| `FW-I-I-02` | A foreign `StructuredGoal` steering local session navigation. |
| `FW-D-D-01` | Decoded portable syntax becoming checked authority before validation and replay. |

## Identity, state, and edge types

The full edge-type vocabulary is `construction`, `authority`, `firewall`,
`identity`, `replay`, and `state`. Same-phase edges are allowed only with a
recorded rationale: `AUTH-D-D-01` tracks artifact-to-theorem admission,
`REPLAY-D-D-01` tracks bundle replay, and the Phase I identity/state edges
describe ownership between distinct sessions or successive states.

Identity edges are `ID-A-B-01` (binder identity), `ID-A-D-01` (foundation and
declaration identity), `ID-D-E-01` (theory-bound runtime interpretation),
`ID-D-I-01` (theory-bound evidence import), and `ID-I-I-01` (session-owned
goals and evidence). `STATE-I-I-01` qualifies
failure atomicity: rejected proof operations preserve goal identity, open
goals, context, and proof tree where promised by the API.

## Test lenses

Each edge classifies every standardized lens as required, deferred, or not
applicable. Required evidence is linked to an executable Julia `@testset`
marker in the manifest.

| Lens | Meaning |
|---|---|
| `positive` | A valid representative artifact crosses the boundary with exact downstream semantics. |
| `negative` | A close invalid variant or wrong target is rejected. |
| `identity` | Relevant theory, foundation, binder, declaration, goal, or session identity is checked. |
| `authority` | Diagnostic, syntactic, provisional, or session-local data cannot gain proof/formation authority. |
| `transactional` | Rejection leaves the documented receiving state unchanged. |
| `replay` | Portable authority is checked after fresh replay and canonical re-encoding where appropriate. |
| `nested` | Binder-sensitive or recursive composition preserves scope and exact identity. |
| `mutation` | A precise source mutation is killed by its named owner through an assertion failure. |

The focused governance runner validates the evidence registry and two small
formation-firewall contracts. Existing owner testsets execute under the
focused A–I matrix and full suite; this keeps the standalone check fast and
avoids repeatedly running the research corpus. The qualification report
distinguishes evidence mapping from full workflow execution.

## Current qualification summary

| Graph | Qualified / total |
|---|---:|
| Construction | 23 / 23 |
| Authority | 8 / 8 |
| Firewall | 12 / 12 |
| Identity | 5 / 5 |
| Replay | 3 / 3 |
| State | 1 / 1 |

Required lens mappings are `positive 40/40`, `negative 52/52`, `identity
25/25`, `authority 34/34`, `transactional 11/11`, `replay 15/15`, `nested
11/11`, and `mutation 10/10`. These are edge/lens denominators from the
manifest, not a global coverage percentage. Full test and fresh-depot results
are in [Test Dependency Graph Qualification](Test_Dependency_Graph_Qualification.md).

## Workflow witnesses

The manifest records four path-level workflows. `WF-I-RESEARCH-CORPUS` uses
the Phase I research corpus for set/map/relation construction, theory-bound
premises, structured proofs, and fresh replay. `WF-H-FINITE-IMPORT` exercises
the checked finite artifact crossing into a same-theory structured proof.
`WF-E-DIAGNOSTIC-FIREWALL` records runtime observation without proof promotion.
`WF-G-STATEMENT-TARGETS` is deferred proof work: it qualifies target
construction while preserving the statement-only status of G-THM-04/05/06.
Workflow paths supplement edge qualification; they do not replace it.

## Adding later phases and paper workflows

Future graph revisions should add only directly meaningful dependencies,
authority transfers, identity contracts, replay boundaries, state transitions,
or forbidden flows. Keep stable IDs, classify all eight lenses for each edge,
map required lenses to real testset markers, and update the workflow and
qualification tables. Do not add arbitrary phase pairs or use assertion
counts as coverage.

v0.3 paper cases should consume this graph rather than create a separate trust
model. Each case should declare:

- paper case identifier and formal features used;
- required phase nodes and dependency edges traversed;
- authority path and assumptions/axioms imported;
- kernel-checked targets and deferred or unformalized steps;
- expected portable replay boundary.

The manifest reserves this schema but contains no paper cases. No papers or
new mathematics are part of this v0.2.0 post-release governance pass.
