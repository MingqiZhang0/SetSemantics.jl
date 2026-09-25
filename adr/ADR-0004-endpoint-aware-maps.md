# ADR-0004 — Direct context identity for maps and partial domains

## Context

A Julia callable does not record the mathematical source, target, or actual
domain. Runtime element types do not identify mathematical carriers. Map
composition needs direct endpoint identity: ordinary compatibility,
isomorphism, conversion, coercion, or matching labels do not permit
substitution without an explicit transport.

## Decision

Map descriptors retain endpoint objects independently of their action. The
`same_context(a, b)` protocol is a mathematical judgment that two descriptors
are the same direct context for endpoint use, without transport, conversion,
coercion, or isomorphism. Its generic fallback is `Unknown`; third-party
providers opt in explicitly. Package-owned predicate sets, quotient sets, and
generated composition domains use private nominal context tokens. Descriptors
and tokens do not expose mathematical equality. Public map protocols do not
require a SetSemantics abstract superclass.

Partial maps retain an actual domain and a proposition-bound `SubsetInclusion`
for its inclusion in the declared source, as refined by ADR-0005. After
membership in the actual domain is accepted, ambient-source membership is an
optional consistency check. An unavailable source membership method or an
Unknown result does not block application; Denied or NotApplicable source
evidence conflicts with the accepted inclusion. Method applicability
distinguishes a missing provider from an implemented provider that throws an
internal `MethodError`, which propagates.

Total maps still require source membership. Target membership is optional
validation: an unavailable method and Unknown succeed, Denied raises
`TargetViolationError`, and NotApplicable raises
`MapMembershipNotApplicableError`.

For a composite map, `composition_context_evidence(f)` reports only the
evidence for direct same-context identification of its intermediate endpoint.
It does not summarize assumptions that affect the composite's action or domain;
for example, actual-domain membership may inherit a partial map's subset
assumption independently.

## Consequences

Composition succeeds only on affirmed `same_context` evidence; denied context
identity and unknown context identity raise distinct errors. Equal labels,
descriptors, Julia types, or structural representations do not permit
composition. A generated composition domain retains one stable context across
repeated `domain` access. Restriction now uses the subset protocol described in
ADR-0005 and preserves the ambient source while narrowing actual applicability.

## Rejected alternatives

Using Julia equality, descriptor-label equality, inferred structural similarity,
or implicit conversion as endpoint identity; treating a closure as a complete
map; or changing a partial map's domain without subset evidence.

For the package-owned total `Map`, `domain(f) = source(f)` is part of the map
representation contract. Its `domain_inclusion(f)` is therefore Established by
construction and does not depend on a separate `same_context(source(f),
source(f))` query.
