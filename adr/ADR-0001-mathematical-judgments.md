# ADR-0001 — Mathematical judgments and Unknown semantics

## Context

Membership, relation evaluation, and endpoint compatibility are not always
decidable by the current implementation. Returning `Bool` would turn lack of
knowledge into a false proposition.

## Decision

Represent results with `Judgment(status, provenance)`. The status is one of
`Established`, `Refuted`, `Assumed`, `Unknown`, or `NotApplicable`. Exact Boolean
rules lift to Established or Refuted with provenance. There is no conversion to
`Bool`, and SetSemantics does not overload `Base.in`.

## Consequences

Callers must inspect status explicitly. Assumptions remain distinguishable and
are preserved in quotient evidence and dependent judgments. Predicate-defined
sets need not provide collection operations.

## Rejected alternatives

Boolean membership, treating `Unknown` as false, and an implicit Bool conversion.
