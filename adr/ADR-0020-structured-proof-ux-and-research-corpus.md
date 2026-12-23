# ADR-0020: Structured proof UX and research corpus

## Status

Accepted for Phase I; externally sealed before the v0.2 hardening baseline
`bc46a49`.

## Context

Phases A–H provide formal terms and formulas, a closed natural-deduction
kernel, checked theorem artifacts, portable bundles, and certified finite
reasoning. Users still need to write raw proof-certificate nodes and numeric
hypothesis indexes to assemble these capabilities directly. Those
representations are appropriate for the kernel boundary and poor as a
human-facing proof workflow.

Phase I must make proof construction readable without adding logical power.
It must preserve exact proposition identity, exact theory binding, explicit
formation and respectfulness evidence, branch-local scopes, eigenvariable
freshness, and the existing kernel as the final authority.

## Decision

### Session-local elaboration

`StructuredProofSession` is an explicit mutable UX value bound to one exact
`TheorySnapshot` and target. It tracks ordered external evidence, named local
hypotheses and derived facts, eigenvariable display labels, open goal frames,
focus, and diagnostics. It is not a `FormalFormula`, declaration, proof
certificate, or portable object. There is no global session state.

`StructuredGoal` exposes its exact target, visible names, eigenvariables,
formation facts, branch path, and deterministic session-local ID. A session
owner marker rejects goal handles from another session. IDs and names do not
enter formal syntax, semantic digests, theorem identity, or snapshot identity.
Name shadowing is rejected across the entire session.

There is no public cross-session fact handle. Local fact names and the
`(name, formula)` summaries shown on a goal describe only that session's
context; copying either value does not transfer its proof evidence. A
`StructuredGoal` is a navigation handle and remains owner-checked.

### Elaboration and trust

Structured steps elaborate only to the existing kernel nodes:

| UX operation | Existing certificate node |
| --- | --- |
| Exact local or external evidence | `HypothesisNode` |
| Implication introduction/application | `ImplicationIntroNode`, `ImplicationElimNode` |
| Bounded universal introduction/specialization | `ForAllIntroNode`, `ForAllElimNode` |
| Conjunction construction/projection | `AndIntroNode`, `AndElimLeftNode`, `AndElimRightNode` |
| Disjunction introduction/cases | `OrIntroLeftNode`, `OrIntroRightNode`, `OrElimNode` |
| Existential witness/cases | `ExistsIntroNode`, `ExistsElimNode` |
| Bottom elimination | `FalseElimNode` |

The elaborator computes hypothesis indexes from the current ordered context;
users never write indexes. New assumptions are appended after existing context
entries. Existential elimination appends witness membership before the
instantiated body, matching the kernel. A local `have!` retains a proof subtree
and compiles each use by inlining it under the captured assumptions. It adds no
Cut or Have rule.

Finalization rejects open goals, builds a `ProofCertificate`, calls
`checked_proof`, and verifies the exact target before returning
`StructuredProofResult`. Existing certificate constructors, the kernel,
formal IR, portable tags, and bridge semantics remain unchanged.

### Evidence and dependencies

External evidence is named and ordered. The front end accepts theory-resolved
`Axiom`, `Theorem`, `CheckedProofArtifact`, and existing exact proof-premise
values such as `AdmissionAssumptionPremise`. A theorem or premise must resolve
in the exact session theory. A checked artifact must have that exact theory
and foundation, is rechecked, and is inlined with its root dependency indexes
remapped while preserving local rule assumptions. The combined certificate
still passes through the ordinary kernel and retains its declared premise
provenance.

Conjectures, runtime observations, search traces/results, Booleans, judgments,
raw formulas, strings, and arbitrary values cannot close goals. A proposition
proof never becomes formation evidence. Assumption search inspects only exact
visible local evidence and explicit root premises.

Bounded universal specialization and existential introduction prevalidate
formation with the existing kernel term validator and formation predicates.
Root membership premises and actual local membership hypotheses count as
kernel-context facts. Derived structured facts remain inline proof expressions
and do not change that context. Map applications retain the kernel's structural
qualification in their declared target. A rejected operation leaves the open
goal and proof tree unchanged.

### Navigation and diagnostics

Goal IDs are monotonically assigned within a session. Open goals render in
left-to-right depth-first order; focusing changes no semantics. Structured
errors carry a symbolic code and, where applicable, a goal ID. Renderers use
surface labels for display only. Neither diagnostics nor pretty strings are
parsed or used for formula matching.

### Research corpus

The public-API corpus contains logic proofs, bounded membership identity, the
Phase F intersection-inclusion law, a partial-map action law, a declared
relation theorem and double-converse law, map respectfulness, identity-map
respectfulness, a quotient-descent criterion assembled from checked component
evidence and explicit setoid assumptions, a theorem dependency chain, and
positive and negative Phase H artifacts. Assumptions remain explicit in each
proof's dependency and provenance data. The corpus does not claim
external-paper reproduction.
Representative bundles are replayed in a fresh Julia process and checked for
canonical byte stability.

## Consequences

Users can inspect goals and contexts, name assumptions, handle deterministic
subgoals, and declare theorems without constructing raw certificate nodes.
Elaboration remains untrusted: a bug may create an invalid certificate, but
the existing kernel must reject it before an artifact is returned.

General rewrite, `simp`, broad tactic search, classical automation, fuzzy
theorem search, proof holes, partial-map composition generalization, formation
transport, and new portable proof formats remain deferred. No Phase I change
to the kernel, certificate algebra, formal mathematical IR, portable format,
or runtime bridge is intended.

## Validation

The Phase I suite checks each structured rule, exact evidence and theory
binding, invalid evidence, formation prevalidation and non-promotion, goal
ordering and ownership, branch scopes, eigenvariable freshness, `have!`
context lifting and reuse across both branches, 12 nested context-introducing
levels, kernel rejection, theorem identity, corpus dependencies, portable
bundle replay, and fresh-process replay of the Phase F set theorem. The final
implementation passed the Phase A–H regression matrix, package workflow,
ambiguity and inference checks, and trust-boundary diff review before external
sealing. Phase I was externally sealed before the v0.2 hardening baseline
`bc46a49`.
