# SetSemantics.jl

SetSemantics.jl is independent Julia infrastructure for rigorous semantics of
mathematical sets, relations, maps, quotients, and evidence. Its intended scope
also includes indexed families; those are not implemented in this first
milestone.

This release implements judgments, predicate-defined sets, endpoint-aware
relations and maps, partial domains, quotient classes, and a private operation
descent experiment. It has no non-stdlib runtime dependencies.

## Semantic contracts

- A mathematical set is not a Julia collection. `PredicateSet` has explicit
  membership but no iteration, `length`, `collect`, or `Base.in` method.
- Set descriptors are contexts, not runtime element types. Matching explicit
  predicate-set descriptors establish context compatibility; distinct
  descriptors remain Unknown without an extensional comparison rule.
- `membership(x, X)` returns a `Judgment`; `Unknown` is distinct from `Refuted`
  and never becomes `false` implicitly.
- A relation stores endpoint contexts and an evaluation rule. Equivalence
  properties require explicit established or assumed evidence.
- A mathematical map stores source, target, and (for a partial map) actual
  domain. Its Julia callable is only the action rule. `apply` checks source and
  domain membership; unknown applicability raises a distinct exception.
- A quotient class stores a representative for computation, but the class is
  not the representative. `same_class` asks the mathematical question.
- Julia `==`, `isequal`, `hash`, `Dict`, and `Set` use conservative software
  identity semantics for quotient classes. `is_established(same_class(a, b))`
  can be true while the classes remain distinct dictionary keys.
- Quotient creation does not copy carrier operations. This milestone tests
  explicit descent evidence privately and does not expose a generic descent API.

Generic constructors `SetSemantics.Relation`, `SetSemantics.Map`, and
`SetSemantics.PartialMap` are available qualified to avoid adding collision-prone
names to `using SetSemantics`. Semantic functions and the specific quotient and
set descriptors are exported.

Public restriction is deferred until a minimal subset-evidence protocol exists;
partial maps still require explicit evidence that their actual domain is within
their source. Julia compatibility is declared as 1.13 or newer because 1.13 is
the runtime used to validate this milestone.
