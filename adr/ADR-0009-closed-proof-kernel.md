# ADR-0009: Closed Natural-Deduction Proof Kernel

## Status

Accepted for v0.2.

## Context

Formal propositions need a small checker that can replay proof evidence without
confusing runtime `Judgment` values, Julia equality, or user supplied providers
with mathematical derivations. A public extension point for proof rules would
make the trust boundary depend on arbitrary dispatch.

## Decision

`ProofCertificate` stores a topologically ordered tuple of immutable built-in
rule nodes. References are one-based and must point to earlier nodes, which
makes each certificate a bounded acyclic proof graph. `check_certificate`
replays those nodes against an explicit ordered `ProofContext` and optionally
checks the resulting proposition against a requested goal.

The kernel recognizes only hypotheses, intuitionistic conjunction,
disjunction, implication, false elimination, and bounded universal and
existential rules. Universal introduction requires a fresh parameter and
discharges the binder-local membership fact. Universal elimination and
existential introduction require an explicit membership hypothesis.
Existential elimination uses a fresh eigenparameter and rejects conclusions
in which it escapes. Contextual element equality remains an ordinary atom;
there is no equality substitution rule.

The checker walks a closed list of built-in IR and rule types. It does not
dispatch on user proof-rule implementations, evaluate Julia functions, call
runtime set/map/relation providers, or inspect, compare, hash, or display the
payload of a `RuntimeConstantTerm`. Resource limits bound proof depth, formula
depth, certificate size, and replay work. Rejection results use a static
message, so malformed user values are not interpolated into diagnostics.

Replay defensively checks many-sorted map/relation signatures and the scoped
membership qualifications carried by contextual equality and relation atoms,
including their recursive contents in the work budget. Foreign formal IR is
rejected by the node whitelist. Fail-closed portability classification does
not add any kernel dispatch or trusted extension point.

## Consequences

The accepted calculus is intuitionistic and intentionally small. New proof
rules require changes to this kernel and corresponding audit coverage; they
cannot be installed as runtime plugins. This phase establishes local replay
and fail-closed portability eligibility, not portable proof serialization or
theorem release policy. Those remain later trust-layer decisions.
