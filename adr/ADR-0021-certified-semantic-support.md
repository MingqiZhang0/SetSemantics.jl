# ADR-0021: Theorem-backed semantic support with independent carriers

## Status

Proposed. Campaign 3A only. Human acceptance and the design gate remain pending.

Campaign 3B0: [split prototype review](../docs/V0.3_Campaign3B0_Split_Prototype_Review.md)
tests origin/coverage as separate keys. The B audit records V03-BIND-01 P2 in a
bounded public helper composition; source defect review precedes implementation.
Status remains Proposed; no consumer API is implemented.

Campaign 3A.1 clarification: this ADR governs consumption/verification with an
independently authorized carrier. [Proposed ADR-0022](ADR-0022-carrier-origin-authority.md)
addresses origin; neither proposal grants existence or production authority.

## Context and problem

GAP-PC001-002 requires arbitrary-family element support without an extra source
ambient assumption. Guarded index membership already works. Current formal
families need core element ambients; support verification alone cannot construct
one. See the [design review](../docs/V0.3_Campaign3_Presentation_Design_Review.md).

## Constraints and decision drivers

Preserve no implicit semantic promotion, no arbitrary proof-to-formation transport,
exact theory/foundation identity, portable replay validation and a small trusted
kernel. Source fidelity and explicit carrier origin are veto criteria. Preserve
all existing core-domain/product, SetKind definition and PowerSet firewalls.

## Candidate designs

A reusable coverage view, B per-operation witness and E family theorem are
promising with existing carriers. C dependent representation postpones carrier
construction unless new formation machinery is introduced. D universe hierarchy
is premature. F semantic-to-core promotion is unsafe. Scoped existential carrier
opening is an unresolved construction alternative; bounded pointwise schema is
an existing diagnostic, not the full source theorem.

## Threat model

Apply [T1–T23](../docs/V0.3_Campaign3_Presentation_Threat_Model.md) and
[INV-PRES-01–12](../docs/V0.3_Campaign3_Presentation_Requirements.md).
In particular U-relative inclusion is not coverage, a set-valued codomain does
not bound its values' elements, and a decoded witness does not supply authority.

## Preferred direction

Interpret ordinary exact checked membership-coverage theorems as non-core
ephemeral evidence views. Use an independently core U with semantic guard.
Family coverage is a derived specialization, not a new trusted artifact kind.
Keep B formation and kernel unchanged; stage extraction after checking and
before later support-aware elaboration. Evidence generation must be acyclic.

This is a preferred direction, not an accepted design for obtaining carriers.
**MORE DESIGN EVIDENCE REQUIRED** before a PC-001-completing production prototype.

## Rejected alternatives

No classifier override for semantic S; no generic SetKind definition alias; no
silent fresh U plus assumed support; no hidden universe/smallness axiom; no
dependent kernel redesign justified solely by PC-001.

## Open questions

Resolve source-foundation existence, scoped versus conservative carrier admission,
membership interpretation, equality laws, exact replay provenance and need for
durable view state. A checked subset atom alone has no existing membership
elimination contract. Full coverage can instead be stated with raw bounded
logical quantifiers without structural promotion.

## Implementation boundary

No src, public API, Project.toml, production dependency, release metadata or
canonical graph change in Campaign 3A. The standalone experimental audit tests
evidence shapes only. Contingent APIs and files are listed in the review; no
Campaign 3B implementation is authorized by this proposal.

## Qualification requirements

Keep all existing paper statuses and A–I qualifications green. Before any future
implementation: exact source target, independent positive/negative oracles,
identity/session/failure-atomicity tests, guard and coverage mutations, fresh
canonical replay, carrier provenance and explicit dependency contracts.
