# ADR-0007 — Canonical formal terms, formulas, and binders

## Context

The runtime semantic layer deliberately does not assign a unique mathematical
set to each value and does not treat Julia equality as mathematical equality.
A reusable proof layer therefore needs explicit syntax categories, portable
symbol identities, and bound-variable handling that does not rely on display
names or stored Julia closures.

## Decision

Formal terms carry a sealed syntactic kind (`ObjectKind`, `SetKind`,
`MapKind`, or `RelationKind`). These kinds are formation categories only.
Portable parameters and declared constants use caller-supplied semantic ids;
opaque Julia values use `RuntimeConstantTerm` and are always `SessionLocal`.

Formal formulas use immutable nodes for membership, subsethood, contextual
element equality, relation application, bounded quantifiers, and intuitionistic
propositional connectives. `same_context` remains outside this object language.
Contextual equality is represented as a proposition and does not provide a
kernel substitution rule. Internal IR structural equality and hashing compare
syntax; they do not compare mathematical elements or sets.

Formal map signatures record both their argument and result syntactic kinds;
applications preserve the result kind. Formal relation signatures record a
kind for each endpoint. The defaults remain object-valued, while set-valued
families and relations over sets use the same many-sorted IR. Canonicalization
recurses through dependent map and relation endpoint terms, preserving their
signature kinds while replacing bound surface variables with de Bruijn terms.

Portability is fail-closed: only package-known canonical nodes are portable by
default, and portability propagates through every semantic child. Unknown
external formal nodes are session-local and remain outside the closed kernel.

Surface binders execute their builder immediately and give each variable a
fresh nominal token. The surface name is metadata. Nested builders that still
refer to an outer token remain transient surface IR until the enclosing binder
closes; `canonicalize` then removes the tokens and emits zero-based de Bruijn
indices. Portable checking and later serialization operate on canonical IR,
never on a stored closure.

Free-variable analysis reports dangling de Bruijn references and formal
parameters. `is_closed` accepts only parameters explicitly listed by the
caller. Substitution checks kinds, shifts de Bruijn references beneath nested
binders, and does not use display names.

## Consequences

Formal construction is independent of any mandatory SetSemantics superclass or
runtime collection interface. A runtime-backed formal term cannot silently
enter a portable artifact. Alpha-renaming does not change canonical formula
identity. The current phase provides syntax and capture-safe substitution; it
does not yet establish setoid laws, proof validity, or theorem trust.

## Rejected alternatives

Julia types as mathematical kinds, a unique parent set per term, strings as
binder identity, saved function closures as binder bodies, and Julia equality
as mathematical equality.
