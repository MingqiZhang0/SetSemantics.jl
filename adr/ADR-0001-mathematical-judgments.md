# ADR-0001 — Proposition polarity and evidence basis

## Context

Membership, relation evaluation, and endpoint compatibility may be undecidable
for a current provider. A single flat state cannot faithfully represent a
negative conclusion that depends on an assumption: changing it to `Assumed`
erases whether the proposition was affirmed or denied.

## Decision

`Judgment` stores an outcome (`Affirmed`, `Denied`, `Unknown`, or
`NotApplicable`) and, for affirmed and denied outcomes, an independent evidence
basis (`Established` or `AssumptionDependent`). Propagating an assumption keeps
the original polarity: true under an assumption remains affirmed, and false
under an assumption remains denied. Unknown and NotApplicable do not become
truth-bearing outcomes through assumption propagation.

Providers may construct Established results according to their construction,
provider, or evidence contract. This is not formal machine-checked theoremhood.
Exact Boolean decision procedures lift `true` and `false` to established
affirmed and denied judgments. `assume(Affirmed)` and `assume(Denied)` provide
explicit assumption paths. Equivalence laws remain explicit evidence; the
`EquivalenceRelation` type name does not establish them. There is no conversion
from `Judgment` to `Bool`.

Evidence is proposition-scoped. Structural assumptions are propagated only to
conclusions that logically depend on them. For example, assuming that `R` is
reflexive, symmetric, and transitive does not alter an independently evaluated
raw proposition `R(x,y)`. A quotient proposition such as `[x] = [y]` in `X/R`
does depend on quotient validity, so it combines the raw relation result with
the validity evidence while preserving the result's polarity.

Missing `membership` methods are software capability failures (`MethodError`),
not mathematical `NotApplicable` results. A provider may still explicitly
return NotApplicable when a proposition does not apply.

## Consequences

Callers inspect both polarity and evidence basis. Derived results preserve
negative conclusions while marking only their actual dependencies on accepted
assumptions. Predicate-defined sets need not provide collection operations.

## Rejected alternatives

Boolean membership, a flat `Assumed` status that erases polarity, treating
`Unknown` as false, and implicit Bool conversion.
