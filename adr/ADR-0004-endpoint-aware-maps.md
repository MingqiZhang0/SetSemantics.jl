# ADR-0004 — Mathematical maps carry endpoints and partial domains

## Context

A Julia callable does not record the mathematical source, target, or actual
domain. Runtime element types do not identify mathematical carriers.

## Decision

Map descriptors retain endpoint objects independently of their action. Partial
maps also retain an actual domain and require explicit Established or Assumed
subset evidence. Composition calls `object_compatibility`; unknown compatibility
and known incompatibility raise different errors.

## Consequences

Applications check source and actual-domain membership. Known target violations
are rejected, while unknown target membership does not become false. General
restriction is deferred until subset semantics have a proper minimal protocol.

## Rejected alternatives

Using Julia types for endpoint identity, treating a closure as a complete map,
or changing a domain field without subset evidence.
