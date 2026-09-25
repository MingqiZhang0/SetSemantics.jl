# ADR-0010 — Foundation identities and immutable theory snapshots

## Status

Accepted for the first Phase D implementation slice.

## Context

The formal IR and natural-deduction kernel are sealed, but portable syntax is
not itself a declaration admitted into a mathematical theory. Phase D needs a
stable identity layer and immutable theory environments before theorem and
mathematical-object admission can be added safely.

The v0.1 `Established` / `AssumptionDependent` evidence basis answers a
different question from proof verification. Formal syntax portability is a
third, independent property.

## Decision

`VerificationClass` is separate from both `EvidenceBasis` and `Portability`.
The initial foundation is the package-owned intuitionistic `SemanticSetCore`
profile. No classical inference rule or implicit classical profile is added.

`SemanticDigest` stores lowercase SHA-256 hex. Canonical encodings use
length-prefixed UTF-8 fields, explicit node tags, and domain separation. The
formal encoder accepts only known portable canonical IR nodes; runtime values,
surface binders, and foreign IR fail closed. `declaration_ids` walks all
signature, product, application, and formation-qualification children and
returns sorted IDs.

`SymbolDescriptor` separates `semantic_key` from `display_name`. Its key digest
does not include presentation text. `DeclarationRef` carries a stable
semantic ID and declaration digest rather than an object pointer.

`TheorySnapshot` is a persistent chain. Its root digest includes the foundation
digest; each extension digest includes its exact parent and declaration
digests, so declaration order is part of the environment identity. Existing
snapshots remain unchanged. There is no mutable global registry.

The current package-owned declaration builder admits only uninterpreted
`ObjectKind` symbols. Their IDs depend on foundation, exact parent snapshot,
category, and semantic key; display names are excluded. A raw `SetKind`,
`FormalMapSymbol`, or `FormalRelationSymbol` remains syntax and cannot enter the
theory through this builder. Set, map, and relation admission is deferred until
their mathematical obligations and evidence can be represented explicitly.

## Consequences

Identities and theory digests are deterministic across Julia processes.
Display-only renames on sibling branches preserve declaration and theory
digests. Different parent environments create different symbol IDs. A
declaration reference resolves only when both ID and digest match an entry in
the snapshot lineage.

This slice does not yet provide definitions, axioms, conjectures, checked
theorems, theorem schemas, obligation provenance, portable bundles, or replay.
The package must not be described as having completed Phase D until those
layers and their adversarial audits are implemented.

## Rejected alternatives

Using display names as semantic identity, Julia `repr`, object addresses,
random identifiers, mutable global theory registries, trusting raw portable
map/relation symbols as admitted objects, and adding hidden classical kernel
rules.
