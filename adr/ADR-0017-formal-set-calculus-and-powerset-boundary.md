# ADR-0017: Bounded formal set calculus and PowerSet boundary

## Status

Accepted for Phase F; externally sealed before the v0.2 hardening baseline
`bc46a49`.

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

Every bounded Phase F set expression denotes a semantic subset of an explicit
core formation/equality domain. A derived subset does not become a new
formation or setoid context: for example, `union_set(X, A, B)` is a subset of
`X`, and its elements are still formed and compared in `X`. Phase F rejects
semantic set expressions as new bounded-constructor ambients. Nested set
expressions remain valid operands when they share a core ambient.

Core formation domains are SetKind atomic contexts or recursively formed
products. `ProductSetTerm(A, B)` is a core formation domain exactly when both
`A` and `B` are core formation domains; a semantic Phase F subset cannot gain
formation authority by appearing in either factor or at any nested product
depth. `PowerSetTerm` and bounded semantic sets remain terms and predicates,
not formation domains.

Core `forall_in` and `exists_in` retain atomic membership semantics.
`forall_in_set` and `exists_in_set` use a core domain directly for primitive
sets. For a bounded Phase F subset `S ⊆ X`, they quantify over `X`, give the
builder only the formation fact `x ∈ X`, and add the logical guard
`set_membership_formula(x, S)`. Semantic membership is never promoted to a core
`FormationContext` qualification. PowerSet semantic quantification remains
unsupported.

`FormalSetFamily` stores a semantic index set and derives its formation index
domain from that set. It does not add a `FamilyKind`. The family body is
formed for every index in the formation domain, even when the semantic index
subset is empty; family laws and indexed operations use semantic membership
guards to restrict active indices. `family_value` substitutes any index
qualified in the formation domain and does not prove that it belongs to the
semantic index subset. Family contextual equality is relative to the
formation index domain. Indexed union and intersection use the same semantic
domain elaboration as bounded quantification and do not iterate indices. An
empty semantic index set therefore gives a bottom guard inside the quantifier
over its formation domain; the empty union and intersection identities follow
from kernel proofs without new axioms. Empty indexed intersection is relative
to the supplied family ambient.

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
