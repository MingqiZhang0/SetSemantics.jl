# ADR-0008 — Scoped membership, setoid equality, and respectful formation

## Context

Formal terms can be elements of several mathematical sets, so a term kind must
not be interpreted as a unique parent set. At the same time, bounded binders,
partial maps, and product formation need explicit membership qualifications.
Contextual element equality must remain distinct from both Julia equality and
kernel substitution.

## Decision

`ObjectKind`, `SetKind`, `MapKind`, and `RelationKind` are syntactic kinds.
Set terms remain mathematical objects and may occur as elements or bounded
variables. A binder introduces a local membership fact in a `FormationContext`;
that fact records scope and does not assign the variable a unique mathematical
type. Explicit contexts can carry more than one membership fact for a term.

Formal map symbols record `source`, actual `domain`, and `target` separately.
`apply_term` requires an explicit or binder-scoped fact that the argument lies
in the actual domain. The resulting application retains that exact proposition
as a qualification, checks the signature's argument kind, and has the declared
result kind. A valid map application structurally inhabits its target set. A
source-membership fact alone is insufficient for a partial map. Pair formation
similarly names one `ProductSetTerm`, requires membership in each declared
factor, and structurally inhabits that product.

Formal contextual equality atoms carry separate left and right membership
qualifications in their equality context. Formal relation applications are
limited to signature-known formal relations and carry membership
qualifications in their declared left and right endpoints; both endpoint
syntactic kinds are checked. These qualifications are formation metadata, not
logical conjuncts or proof assumptions. The proposition remains the equality
atom or relation atom itself. Public builders require scoped or structural
membership evidence, while canonicalization and kernel replay revalidate the
qualifications under binders. Free declared constants still need explicit
membership facts, and no term is assigned a unique parent set.

`equal_in(a,b,X)` is an open runtime protocol with a conservative `Unknown`
fallback. It never consults `==`, `isequal`, `===`, or `hash`. The formal
`ElementEqualityFormula` is an object-language proposition. Setoid reflexivity,
symmetry, and transitivity are exposed as formulas, as are map, subset, and
relation respectfulness propositions. Constructing these formulas does not
claim that the laws are true. Quotient-class runtime equality delegates to the
existing `same_class` relation after checking membership in the requested
quotient.

Contextual equality remains an ordinary formula. The formal layer adds no
universal substitution or congruence rule; representative independence must
be justified by explicit respectfulness evidence in a later checked proof.

## Consequences

Partial-map applications and product pairs cannot be formed through the public
builders without the required membership facts. Formal variables may have
multiple scoped memberships. The v0.1 runtime protocols remain open, and
runtime `Judgment` values remain separate from formal propositions and proofs.

## Rejected alternatives

One parent set per term, inferring membership from Julia types or equality,
using map source instead of actual domain, automatically descending operations
to quotients, and treating contextual equality as Leibniz equality.
