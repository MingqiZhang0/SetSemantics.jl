# SetSemantics.jl

SetSemantics.jl provides small Julia protocols for mathematical sets,
relations, maps, quotients, and evidence. It does not treat mathematical sets
as Julia collections or attempt to prove arbitrary theorems. The foundation
milestone includes predicate-defined sets, endpoint-aware relations and maps,
partial domains, quotient classes, and a private operation-descent experiment.
It has no non-stdlib runtime dependencies. Indexed families and higher
mathematics remain outside this milestone.

## Semantic contracts

- `Judgment` separates outcome (`Affirmed`, `Denied`, `Unknown`, or
  `NotApplicable`) from evidence basis (`Established` or
  `AssumptionDependent`). `Established` means accepted under the provider or
  evidence contract, not machine-checked theoremhood; judgments do not convert
  to `Bool`. Evidence is proposition-scoped: assumptions are propagated only
  to conclusions that logically depend on them.
- Equivalence-law assumptions do not change raw `relates(eq, x, y)` results.
  Quotient judgments such as `same_class` and quotient-element membership
  inherit quotient-validity evidence where that validity matters.
- `same_context(a, b)` means the descriptors are identified as the same direct
  mathematical context for endpoint use, without transport, conversion,
  coercion, or isomorphism. Its generic fallback is `Unknown`. Equal
  `PredicateSet` descriptors do not establish context identity; each set has
  private nominal identity.
- `membership` is a provider protocol. Missing capability raises `MethodError`
  and is distinct from mathematical `Unknown` or `NotApplicable`. Providers
  may explicitly return `NotApplicable` when membership does not apply.
- Third-party set, relation, and map types participate by implementing the
  relevant `SetSemantics` methods; no SetSemantics superclass is required.
- A partial map `f : D ⊆ X → Y` applies when membership in its actual domain
  `D` is accepted. Ambient membership in `X` is an optional consistency check:
  an unavailable method or an `Unknown` result does not block application,
  while `Denied` or `NotApplicable` evidence conflicts with the accepted
  inclusion.
- Map composition requires affirmed `same_context` evidence between the output
  and input endpoints. Target membership is optional validation: an unavailable
  method, `Affirmed`, and `Unknown` succeed; `Denied` raises
  `TargetViolationError`; and `NotApplicable` raises
  `MapMembershipNotApplicableError`.
- A quotient class stores a representative but is not that representative.
  Construction requires a valid `QuotientSet` and accepted representative
  membership. `same_class` is mathematical comparison; Julia `==`, `isequal`,
  `hash`, `Dict`, and `Set` retain conservative software identity semantics.
- `composition_context_evidence(f)` reports the direct same-context evidence
  for the intermediate endpoint of a composite; it does not summarize all
  assumptions affecting the composite map or its domain.
- Quotient creation does not copy carrier operations. Private descent samples
  check supplied implications only; they do not prove a universal law.

Reference constructors `SetSemantics.Relation`, `SetSemantics.Map`, and
`SetSemantics.PartialMap` are qualified to avoid collision-prone names in
`using SetSemantics`. Julia 1.13 or newer is required.
