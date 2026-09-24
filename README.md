# SetSemantics.jl

SetSemantics.jl provides small Julia protocols for mathematical sets,
relations, maps, quotients, and evidence. It does not treat mathematical sets as
Julia collections and does not attempt to prove arbitrary theorems.

This foundation milestone includes predicate-defined sets, endpoint-aware
relations and maps, partial domains, quotient classes, and a private operation
descent experiment. It has no non-stdlib runtime dependencies. Indexed
families and higher mathematics remain outside this milestone.

## Semantic contracts

- `Judgment` keeps proposition polarity (`Affirmed`, `Denied`, `Unknown`, or
  `NotApplicable`) separate from evidence basis (`Established` or
  `AssumptionDependent`) for affirmed and denied results. For example, a false
  relation query under assumed equivalence laws remains denied and carries an
  assumption-dependent basis. Unknown and NotApplicable remain distinct.
- `Established` means accepted according to the supplying construction,
  provider, or evidence contract. It does not mean formally machine-verified
  theoremhood. `assume(Affirmed)` and `assume(Denied)` explicitly mark assumed
  propositions. Exact Boolean providers lift `true` and `false` to established
  affirmed and denied results. A judgment never converts implicitly to `Bool`.
- `PredicateSet.descriptor` is descriptive metadata. Equal descriptors do not
  establish mathematical set identity or endpoint compatibility. Each
  predicate set has a nominal context identity; separately constructed sets
  remain Unknown absent an explicit comparison provider, even if their
  descriptors and predicates look the same.
- Generic endpoint compatibility recognizes the same mutable context object.
  Immutable value-based endpoint providers should implement an explicit
  comparison method when their value contract warrants compatibility.
- `membership(x, X)` is a provider protocol. If no method exists, Julia raises
  `MethodError`; this software capability failure is not a mathematical
  `NotApplicable` result. A provider may return NotApplicable when that is the
  actual mathematical outcome.
- Third-party set, relation, and map types may participate by implementing the
  applicable `SetSemantics` methods. They do not inherit package-owned concrete
  or private abstract types. Relation endpoints are exposed through
  `left_endpoint` and `right_endpoint`.
- A partial map `f : D ⊆ X → Y` uses membership in its actual domain `D` to
  determine applicability. Accepted `D ⊆ X` evidence means Unknown ambient
  source membership does not block a point already accepted in `D`. A denied
  source result in that situation raises `InconsistentEvidenceError`.
- Map composition distinguishes denied endpoint compatibility from unknown
  compatibility. Equal labels or descriptors do not permit composition.
- A quotient class stores a representative for computation, but the class is
  not the representative. `same_class` asks the mathematical question.
- Julia `==`, `isequal`, `hash`, `Dict`, and `Set` use conservative software
  identity semantics for quotient classes. Mathematical same-class status is
  separate from container equality.
- Quotient creation does not copy carrier operations. The private descent
  experiment checks sample implications only: a false premise makes a sample
  NotApplicable, an unknown premise stays Unknown, and a negative conclusion
  refutes descent only when all premises hold. Passing samples do not prove a
  universal law; a public descent API remains deferred.

Reference constructors `SetSemantics.Relation`, `SetSemantics.Map`, and
`SetSemantics.PartialMap` are available qualified to avoid collision-prone names
in `using SetSemantics`. Semantic functions, judgments, and set and quotient
descriptors are exported. Julia 1.13 or newer is required.
