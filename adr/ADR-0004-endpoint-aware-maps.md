# ADR-0004 — Mathematical maps carry endpoints and partial domains

## Context

A Julia callable does not record the mathematical source, target, or actual
domain. Runtime element types do not identify mathematical carriers.

## Decision

Map descriptors retain endpoint objects independently of their action. Partial
maps also retain an actual domain and require explicit affirmed Established or
AssumptionDependent subset evidence. Composition calls
`object_compatibility`; unknown compatibility and known incompatibility raise
different errors. Public map methods are protocols and do not require a
SetSemantics abstract superclass. Arbitrary `PredicateSet` descriptors are
metadata, not identity certificates; separate predicate-set contexts remain
Unknown unless a provider explicitly compares them. Generic compatibility
recognizes the same mutable context object; immutable value-based endpoint
providers supply an explicit comparison contract.

## Consequences

Total applications check source membership. Partial applications are governed
by actual-domain membership and accepted domain-in-source evidence, so Unknown
ambient-source membership does not block a known domain member. Denied source
membership in that situation raises `InconsistentEvidenceError`. Known target
violations are rejected, while unknown target membership does not become
false. General restriction is deferred until subset semantics have a proper
minimal protocol.

## Rejected alternatives

Using Julia types or descriptor-label equality for endpoint identity, treating
a closure as a complete map, or changing a domain field without subset
evidence.
