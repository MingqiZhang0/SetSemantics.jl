# ADR-0023 — Structural derivation and formation authority

Provenance: decision content imported from the sealed v0.2.1 line, where this
was numbered ADR-0021; renumbered here because v0.3 ADR-0021/ADR-0022 already
exist. Semantic content implemented on v0.3 by the v0.2.1 → v0.3 forward-port.

Status: **Accepted** for v0.2.1 after implementation, qualification, and independent semantic verification of candidate 80d1e3ae676dfde69ebb02fd8b4667056118c263; imported to v0.3 under the same sealed evidence.
Base: `5d729959754e8c8588e6a89ee4d48822862c05ea`.

## Context and problem

BIND-13 is a confirmed P1 formation-integrity defect. A map application whose
argument lacks actual-domain authority is rejected by canonicalization, but
bounded empty-set membership can erase it to portable Bottom. Pairs, nested
maps and constant-body family evaluation have the same root cause. No kernel
unsoundness has been observed. The historical triage remains unchanged.

## Observed contradiction

`apply_term(f,p; context=FormationContext(p∈D))` and substitution of `p` into
an earlier application produce the same immutable application syntax, fields,
equality, hash and digest. A context-free function cannot honestly distinguish
their construction histories. The distinction belongs to a judgment `Γ ⊢ t`
unless a separate object explicitly retains its assumptions.

## FormationContext semantics

FormationContext is a caller-supplied, proof-free collection of local formation
hypotheses. A context may be stored and explicitly supplied again. Its memory
lifetime does not install facts into a term, theory, global state or future
operation. Binder facts additionally depend on actual nominal enclosure and
canonical binder coordinates. A context is neither a proof nor a liveness token.

## Structural syntax semantics

MapApplicationTerm and PairTerm contain syntax and exact requirement formulas.
Their sealed constructors check shape, kinds and endpoint agreement, not premise
discharge. Smart constructors check validity in the current operation. Arbitrary
syntax substitution may change prerequisites. A canonical *representation* is
not an unconditional formation judgment. Canonicalization additionally validates
against its current environment; digest/codec do not certify that judgment.

## Candidates and preferred architecture

Prefer **A: contextual structural derivation**, interpreted as the private
elaboration judgment of E. Keep the public term types and wire representation.
Validate strict children and exact signatures first; derive target/product
membership only after each prerequisite is available in the current environment.
Use an ephemeral operation-local result if needed; no persistent authority cache.

Runner-up: **F**, A plus the existing scoped recipe machinery for unresolved
lexical or transformed requirements. It must retain source syntax and unmet
requirements, never a successful-construction bit. B (conditional envelopes)
and C (separate rule records) can be mathematically honest but require explicit
assumption lifetimes and more API plumbing without evidence of a persistent
certification contract. E as a new public judgment language is long-term work.
D (metadata in canonical IR) is rejected: no evidence makes history part of
syntax identity, and it breaks equality, digest, layout or wire contracts.

## Rejected alternatives

Reject address registries, global or thread-local current contexts, WeakKeyDict,
IdDict authority sets, `was_valid_once`, whole contexts inside canonical terms,
nominal/session tokens on the wire, and requirement-to-authority promotion.
A stored assumption envelope can only denote a conditional judgment; unwrapping
it never turns hypotheses into unconditional facts.

## Invariants

The review formalizes SD-01–SD-17. In particular: syntax and requirement are not
certification; conclusions remain conditional; transformations do not silently
transport authority; validate before erasure; recursion uses strict descendants;
codec, digest, copy and fresh processes mint no facts; lexical facts require
actual enclosure; proofs do not automatically extend formation environments;
semantic SetKind terms do not become core formation domains; failure is atomic;
identical syntax with identical legitimate environments gives identical results.

## Transformation lifecycle

Arbitrary term/parameter/bound substitution and quantifier instantiation produce
syntax that requires revalidation at a semantic boundary. Coordinate shifts and
nominal-to-bound lowering preserve judgments only when the entire environment
is transported by actual enclosing traversal. Alpha-renaming changes presentation
only. Copy/container operations preserve syntax and dependencies, with no new
certification. Scoped recipes remain session-local until captures are discharged
and current requirements validate; zero captures alone do not imply validity.

## Codec and replay implications

Keep codec tags 6/7, semantic digest tags and bytes unchanged. `_rformal` rebuilds
untrusted syntax with no FormationContext; ADR-0015 explicitly requires fresh
admission and kernel checks during replay. Portable syntax can be encoded and
hashed even if it is not currently formation-valid. Judgment portability requires
independently verifiable premises and is not provided by raw term bytes.

## Compatibility and migration

`formation_context` is exported, so this is an observable behavior tightening.
Retain its callable name and FormationContext return type, with an optional explicit
context route to checked structural derivation; no-context structural applications
and pairs return no conditional conclusions. The surface-variable route retains
its lexical dependency, never independent liveness. Internals must stop importing
no-context structural conclusions and use the current environment instead.

ADR-0008's valid-application/product inhabitation remains true under its
prerequisites. The older `test/formal_scoped.jl` explicitly requires canonicalization
to fail after an explicit context is removed. Its no-context fact/equality controls
are test-only behavior, not an independent permanent-certification promise.
BIND-12's newer structural positives must change in the future repair, against
an oracle of current ground premises. No existing expectations change here.
Preserve exported concrete types, fields, syntax equality/hash/digest and valid
wire bytes. Disclose the no-context change in eventual patch release notes.

## Patch implementation plan

See the review's complete consumer inventory and ordered blueprint. Change only
formation/elaboration boundaries and their callers: scoped.jl, binder_recipes.jl,
set_calculus.jl, relation_map_calculus.jl, finite_reasoning.jl, and, if current
context plumbing needs it, binders.jl/substitution.jl. No kernel, codec or digest
change is required. Checked finite evidence remains a separate proof obligation;
it cannot rescue missing structural formation prerequisites.

## Long-term implications

Context-indexed well-formedness scales to partial maps, operator domains and
charts without making historical construction success mathematical identity.
An explicit judgment envelope may be added later for ergonomics, after a separate
public API decision. This review introduces no Analysis or MathC API.

## Open questions

Names, diagnostic wording and optional operation-local memoization remain
implementation choices; the authority lifetime and failure policy are decided.
External user dependencies cannot be exhaustively audited from this repository;
behavior tightening must be disclosed. Governance acceptance of this Proposed ADR
is distinct from technical readiness.

## Outcome

`STRUCTURAL_DERIVATION_DESIGN_READY_FOR_IMPLEMENTATION` means a dedicated future
BIND-13 repair may follow this proposal. It does not mean repair or release readiness.
