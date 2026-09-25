# ADR-0003 — Quotient representatives and explicit operation descent

## Context

A quotient element is a class, not its chosen representative. A carrier
operation induces an operation on a quotient only when its result is independent
of representative choices.

## Decision

`EquivalenceClass` stores a representative but compares mathematical classes
through `same_class`. Its inner constructor requires `Q <: QuotientSet` and
accepts a representative only when carrier membership is affirmed Established
or AssumptionDependent, so the parameterized constructor cannot bypass either
invariant. Quotient construction consumes the endpoint and relation protocols,
so the carrier and relation provider need not be SetSemantics reference types.
Quotient creation copies no carrier operations. A private descent gate requires
explicit affirmed Established or AssumptionDependent evidence; successful
samples do not prove the universal property.

Raw relation propositions and quotient-semantic propositions have different
dependencies. `relates(eq, x, y)` delegates to the underlying relation and does
not inherit assumptions about reflexivity, symmetry, or transitivity. In
contrast, `same_class`, membership of a class in its quotient, and a meaningful
descent result depend on the quotient being valid. `equivalence_validity` and
`quotient_validity` centralize that evidence. A descent sample combines the
raw premise and conclusion results with quotient validity only after its
premises are accepted; false premises remain NotApplicable and unknown
premises remain Unknown.

## Consequences

Users cannot obtain arbitrary quotient operations merely by constructing a
quotient. The sample checks the implication from equivalent inputs to
equivalent outputs: a false premise is NotApplicable for that sample, an
unknown premise stays Unknown, and a denied conclusion refutes descent only
when its premises hold. Assumption dependency from quotient validity or the
accepted premises preserves conclusion polarity.
The regression tests cover addition modulo two, a genuine counterexample, a
vacuous sample, an unknown premise, and assumption-dependent evidence. A public
generic descent API remains deferred.

## Rejected alternatives

Automatic operation inheritance and identifying a class with one stored
representative.
