# ADR-0022: Carrier origin and foundation set-existence authority

## Status

Proposed. Campaign 3A.1 design only. Human acceptance and implementation gates pending.

Campaign 3B0: [protocol findings](../docs/V0.3_Campaign3B0_Protocol_Findings.md)
demonstrate persistent staged identity/DAG/replay with an external trusted issuer
fixture. [Foundation findings](../docs/V0.3_Campaign3B0_Foundation_Findings.md)
keep cover capability assumed and mathematics external. Range-independent syntax
and production equality/issuer contracts still need review; V03-BIND-01 requires
separate source defect triage. Status remains Proposed.

## Context and problem

PC-001 needs element support for an arbitrary functional set-valued family.
Current declarations admit primitive sets with setoid obligations; semantic
union/comprehension does not construct a new admitted carrier. SemanticSetCore
is a minimal substrate, not an installed axiomatic set theory. FoundationProfile
already exists as a sealed identity mechanism, not selectable schema capabilities.

## Campaign 3A boundary

ADR-0021 answers how semantic S may use independently authorized U with checked
coverage and guards. This ADR addresses where U's structural authority comes
from. Neither ADR is Accepted or an implementation. Coverage proof does not
manufacture U; originating U does not prove the union theorem.

## Mathematical requirement and foundation strength

Minimum contract: a legitimate U with `forall i in I, forall x in f(i), x in U`,
qualified by any exact index guard. Exact union membership is stronger than
needed. For a genuine functional family, Replacement image followed by Union
is a constructive sufficient realization with explicit equality/totality
premises. A dependent-sum/image route is another foundation-specific realization.
Collection/Strong Collection gather witnesses, not all relational values. No
default Choice, excluded middle or universe is licensed.

## Ownership alternatives and preferred architecture

Prefer **HYBRID_RESPONSIBILITY**: SS owns generic admission, identity, scope,
proof/evidence validation and replay; a selected foundation owns assumptions;
a provisional external SetTheory layer owns schema/construction mathematics;
upper libraries own domain structure and later proofs. Investigate a narrowly
foundation-gated declaration (H) first. Do not hard-code Replacement in the
kernel. Pure profiles require mechanisms; an external package alone cannot
issue unchecked core authority. Explicit ambient assumptions remain useful
conditional paths; bounded-only SS remains a legitimate baseline.

The [design review](../docs/V0.3_Campaign3A1_Carrier_Origin_Design_Review.md)
compares A–H, responsibility matrices, source evidence, five required microcases,
constructive derivation and confidence separately.

## Existential witness and scoped versus global authority

Existing bounded existentials permit SetKind binders; atomic variables pass the
syntax classifier. This is not unrestricted carrier quantification, a derived
declaration, or global witness extraction. Existing ExistsElim enforces
freshness and no eigenvariable in conclusion. Scoped formation (G) additionally
needs exact authorized existence targets, branch ownership, canonical lowering,
dependency escape checks and replay. It cannot export witness-dependent union
ambients disguised by printed syntax. A single conservative fresh constant
extension need not be Choice; turning general relational existence into a
selection function needs explicit additional justification.

## Carrier identity and theory extension

Bind construction content, stable declaration key, capability/version, formula
parameters, f/I/guards/kinds/equality, exact dependency refs and foundation.
Admission additionally binds parent T0. Validate prerequisites in T0, then
publish a fresh carrier into T1; only later constructions may use it. Primitive
assumed declaration, constructed origin and derived theorem dependencies remain
distinct. A content digest or display name is not mathematical existence.

## Replay and threat model

Replay foundation/assumptions and T0 first; validate permitted schema instance,
premises and conservative construction contract; re-admit U into T1; recheck
coverage and equality; reconstruct guarded consumers and replay proof.
Unknown issuers/versions or missing assumptions reject. Existing TheoryBundle
does not implement the new transition. Prefer ordinary theorem evidence and a
minimal necessary origin admission record over a new broad artifact hierarchy.
See [CO-I01–16 and CO-01–24](../docs/V0.3_Campaign3A1_Carrier_Origin_Requirements.md).

## Rejected alternatives

No magical foundation flag, semantic-to-core reclassification, declare_set plus
hidden coverage labeled derived, arbitrary existential publication, global
selection function, unchecked issuer registration, or self-supporting U theorem.
No copy of Gaia's small-type foundation without explicit strength review.

## Open questions and implementation gate

Schema representation in bounded IR, range-independent family inputs (without
an unexplained Sets target), conservative declaration authorization,
global membership/contextual equality interpretation, scope-safe consumer
lowering and exact origin encoding remain unresolved. No correctness repair
is authorized here. Recommendation: **CAMPAIGN 3B SHOULD BE SPLIT INTO
FOUNDATION/PROTOCOL PROTOTYPES**, for human review only. All 17 requirements
gates apply before production; neither prototype begins in this campaign.
