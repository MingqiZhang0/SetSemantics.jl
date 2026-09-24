# ADR-0003 — Quotient representatives and explicit operation descent

## Context

A quotient element is a class, not its chosen representative. A carrier
operation induces an operation on a quotient only when its result is independent
of representative choices.

## Decision

`EquivalenceClass` stores a representative but compares mathematical classes
through `same_class`. Quotient creation copies no carrier operations. A private
descent gate requires explicit Established or Assumed evidence; a sample
counterexample can refute descent, while successful samples do not prove the
universal property.

## Consequences

Users cannot obtain arbitrary quotient operations merely by constructing a
quotient. The regression tests cover addition modulo two, a counterexample, and
unknown descent evidence. A public generic descent API remains deferred.

## Rejected alternatives

Automatic operation inheritance and identifying a class with one stored
representative.
