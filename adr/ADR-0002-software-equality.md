# ADR-0002 — Julia equality and hashing are not mathematical equality

## Context

Equivalent quotient classes can store different representatives. Making that
equivalence Julia's `==` would also change dictionary and set key behavior.

## Decision

Expose quotient equivalence through `same_class`. Quotient classes use
conservative software equality based on the same nominal quotient context and
`isequal` representatives, with a matching hash implementation. Quotient
contexts carry a nominal identity token so separately constructed but
structurally similar quotients are not conflated by immutable-value identity.
The token is private implementation state. It supports context-scoped software
equality and matching hashing; it is not extensional equality and is not
exposed as a mathematical proposition.

## Consequences

Mathematically equivalent classes may remain separate `Dict` keys or `Set`
elements. This is intentional and is tested. The policy does not claim to solve
general mathematical or extensional equality.

## Rejected alternatives

Using representative-independent quotient equivalence as `==` or `isequal`
without a complete, lawful hash and container identity policy.
