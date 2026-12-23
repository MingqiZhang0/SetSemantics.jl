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
`ObjectKind` symbols. Their IDs depend on foundation, declaration category,
semantic key, intrinsic content, and canonical actual dependency references.
The parent snapshot and display name are excluded. Dependencies are sorted by
semantic ID and digest before encoding, while ordered intrinsic fields retain
their mathematical order. The current object declaration has no dependencies.
The generic identity helper prepares dependency-sensitive identity for later
categories; admission must separately resolve every dependency in the parent
ancestry. A raw `SetKind`,
`FormalMapSymbol`, or `FormalRelationSymbol` remains syntax and cannot enter the
theory through this builder. Set, map, and relation admission is deferred until
their mathematical obligations and evidence can be represented explicitly.

## Consequences

Identities and theory digests are deterministic across Julia processes.
Display-only renames preserve declaration and theory digests. Unrelated parent
history changes the ordered TheorySnapshot digest, not an intrinsic declaration
ID. Admission context is recorded by the parent/child snapshot link and remains
relevant to key freshness, dependency availability, and validation. Duplicate
semantic keys are rejected within one ancestry; independent branches can carry
different content under one key with different semantic IDs. A
declaration reference resolves only when both ID and digest match an entry in
the snapshot lineage.

`TheorySnapshot` represents only portable formal theory in v0.2. Every admitted
declaration must be package-owned and portable. Its `Portable` classification
follows from the sealed constructor and admission invariant; full validation
checks the invariant recursively. Normal extension checks the new node and
scans ancestry for key uniqueness without rehashing the whole parent chain.
That key scan remains linear and is deferred as a P2 optimization.

An admitted object declaration is `AdmissionChecked`: its package-owned builder
checked the structural admission conditions. This does not claim that any
mathematical property was kernel-proved. `Unverified` is reserved for an
unproved proposition. Planned mappings are `DefinitionChecked` for definitions,
`Assumed` for axioms, `Unverified` for conjectures, and `KernelChecked` for
theorems. Future set/map/relation admission may record both kernel-checked and
assumed individual obligations while the admitted declaration is
`AdmissionChecked`. These classes remain independent of v0.1 evidence basis.

This slice does not yet provide definitions, axioms, conjectures, checked
theorems, theorem schemas, obligation provenance, portable bundles, or replay.
The package must not be described as having completed Phase D until those
layers and their adversarial audits are implemented.

## Rejected alternatives

Using display names as semantic identity, Julia `repr`, object addresses,
random identifiers, mutable global theory registries, trusting raw portable
map/relation symbols as admitted objects, and adding hidden classical kernel
rules.
