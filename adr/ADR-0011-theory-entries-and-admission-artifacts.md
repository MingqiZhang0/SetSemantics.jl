# ADR-0011 — Theory entries and admission artifacts

## Status

Accepted for Phase D4-A.

## Decision

An intrinsic declaration and its admission evidence are separate values.
`TheoryEntry` pairs them, and `TheorySnapshot` stores entries. For the existing
uninterpreted `ObjectDeclaration`, the package builds a deterministic
`AdmissionChecked` artifact with no obligations. The artifact binds the exact
declaration reference and admission parent digest. Entry identity hashes the
declaration digest and admission digest. An extension hashes its exact parent
digest and entry digest. The root digest remains foundation based.

The extension encoding is `SetSemantics/TheorySnapshot/v2`; the entry and
admission encodings are version 1. Previously computed non-root theory digests
therefore change deliberately. Intrinsic object IDs and declaration digests do
not change. Presentation names remain outside all three digests.

Trusted entry construction checks the package-owned object category and its
exact admission artifact. Future declaration categories must supply their own
checked admission artifacts before entering this dispatcher. A foreign
`AbstractDeclaration` does not obtain admission through subtype dispatch.

## Consequences

`declarations(theory)` still returns intrinsic declarations. The new
`theory_entries(theory)` accessor returns the exact historical entries and their
admission evidence. The architecture can now distinguish equal mathematical
declarations admitted under different evidence, while preserving exact theory
history. This slice does not yet supply mathematical obligations or proofs.
