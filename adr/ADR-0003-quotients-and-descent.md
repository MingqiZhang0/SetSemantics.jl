# ADR-0003 — Quotient representatives and explicit operation descent

## Context

A quotient element is a class, not its chosen representative. A carrier
operation induces an operation on a quotient only when its result is independent
of representative choices.

## Decision

`EquivalenceClass` stores a representative but compares mathematical classes
through `same_class`. Quotient construction consumes the endpoint and relation
protocols, so the carrier and relation provider need not be SetSemantics
reference types. Quotient creation copies no carrier operations. A private
descent gate requires explicit affirmed Established or AssumptionDependent
evidence; successful samples do not prove the universal property.

## Consequences

Users cannot obtain arbitrary quotient operations merely by constructing a
quotient. The sample checks the implication from equivalent inputs to
equivalent outputs: a false premise is NotApplicable for that sample, an
unknown premise stays Unknown, and a denied conclusion refutes descent only
when its premises hold. Assumption dependency preserves conclusion polarity.
The regression tests cover addition modulo two, a genuine counterexample, a
vacuous sample, an unknown premise, and assumption-dependent evidence. A public
generic descent API remains deferred.

## Rejected alternatives

Automatic operation inheritance and identifying a class with one stored
representative.
