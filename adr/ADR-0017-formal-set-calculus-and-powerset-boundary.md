# ADR-0017: Bounded formal set calculus and PowerSet boundary

## Status

Proposed for external Phase F audit.

## Decision

Formal set expressions are `SetKind` syntax with explicit ambient sets and element
kinds. The calculus adds empty, singleton, finite, bounded comprehension,
PowerSet, binary set operations, and indexed union and intersection. Existing
`ProductSetTerm` remains the product constructor. No universal set or
unbounded comprehension is introduced.

`MembershipFormula` and `SubsetFormula` retain their atomic Phase A–E meanings.
The new `set_membership_formula` elaborates Phase F constructors into existing
logical formulas. Empty membership is bottom; singleton and finite membership
use contextual equality; union and intersection use disjunction and
conjunction; difference and relative complement use intuitionistic negation.
PowerSet membership combines explicit respectfulness with the core
`SubsetFormula(A, X)` proposition through `formal_subset_formula(A, X)`.
`set_inclusion_formula(A, B, X)` instead states extensional inclusion only
within the ambient `X`; it cannot replace global subsethood. Subsets are never
enumerated or materialized.

`FormalSetFamily` is a sealed wrapper over an index set, explicit index kind,
ambient set, element kind, and canonical set-valued body. It does not add a
`FamilyKind`. Indexed union and intersection use bounded existential and
universal formulas. They do not iterate indices. Core `forall_in` and
`exists_in` retain atomic membership semantics. The separate `forall_in_set`
and `exists_in_set` helpers use core quantification for primitive domains and
elaborate ambient-scoped Phase F domains through their stored ambient and
`set_membership_formula`. PowerSet has no SetKind ambient for its subsets, so
it is unsupported as a semantic quantifier domain. An empty index domain
therefore gives a bottom guard inside the quantifier over its ambient; the
empty union and intersection identities follow from kernel proofs without
new axioms. Empty indexed intersection is relative to the supplied family
ambient.
For ambient-scoped index expressions, family respectfulness compares indices
using contextual equality in the index ambient, under semantic index guards.

Comprehension predicate respectfulness and family subset and index
respectfulness are exposed as formulas. Constructing syntax does not establish
those obligations. Formal set equality is represented by bounded extensional
equivalence. Julia `==`, `isequal`, hashes, and semantic digests compare syntax,
not mathematical sets. Finite entry count is not mathematical cardinality;
entries retain order and duplicates.

All constructors preserve the Phase C natural-deduction rule set. The kernel
only checks the new term structure and accounts for its resources. The theorem
corpus uses existing logical rules. No classical axiom is added; complement
involution and other classically dependent identities are not claimed.

Runtime `PredicateSet` and `IndexedFamily` remain separate evidence providers.
Runtime observations cannot become checked proofs. New syntax participates in
portable encoding, semantic digests, dependency traversal, signature closure,
and the Phase E exact-theory validation walk.

## Consequences

The calculus is bounded by construction and portable when its children are
portable. A set expression may still require explicit mathematical obligations
before it is used as a certified set in a stronger theory. This ADR does not
introduce such an admission system.
