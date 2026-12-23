# ADR-0026: Range-Independent Set-Valued Family Representation

- Status: **Proposed**. Campaign 3B1 phase-1 design only. Human acceptance and
  a dedicated production-prototype campaign remain pending. No production
  implementation is authorized by this ADR.
- Date: 2026-10-05.
- Decision scope: SetSemantics v0.3 architecture; no production implementation
  in this campaign.
- Base: `da029aeb9c25cbd97415e06ab4cc9af9cd249ea0`
  (`codex/v0.3-split-foundation-prototypes`).
- Design evidence:
  `docs/V0.3_Campaign3B1_R_Architecture_Review.md`,
  `docs/V0.3_Campaign3B1_R_Requirements.md`,
  `docs/V0.3_Campaign3B1_R_Threat_Model.md`,
  `test/design/campaign3b1_range_independent_family_prototype.jl`
  (non-production design evidence).

## Context

GAP-PC001-002 requires representing a functional `SetKind`-valued family
`f : I ⟶ Set` **before** any set containing its values exists. Campaign 3A.1
identified the second bootstrap boundary: `FormalMapSymbol` requires a declared
target, so using `range(f)` as the target of `f` before `range(f)` is
constructed is circular; `FormalSetFamily` carries an explicit element ambient
and must not be overloaded to mean "ambient unknown". Campaign 3B0 compared
candidate representations and preferred the binder/body descriptor (R-A), but
found the evidence incomplete: totality/qualification semantics, the equality
interpretation binding, arbitrary nested binder scopes, capture-safe
substitution at all depths, and a closed portable codec remained open
(`R = MORE_DESIGN_EVIDENCE_REQUIRED`).

Earlier decisions this ADR preserves: representation state is not capture
state (BIND-11); a stored requirement is not current evidence (BIND-12);
structural syntax is not a current derivation (BIND-13); reducibility is not
permission to erase source (BIND-14, ADR-0024); deferred children compose
without certification (IV-021-01); binder-local evidence derives from the
validated shifted domain (FP-3B0-01, ADR-0025). B-axis binder semantics are
closed and are not reopened. ADR-0021 (support consumption) and ADR-0022
(carrier origin) remain **Proposed** and are unchanged by this ADR.

## Decision

Adopt, as the basis for a future production prototype, a **distinct
range-independent family descriptor** (R-A, refined): a canonical, portable,
non-`FormalTerm` syntax object binding exactly: schema tag and version; parent
theory/snapshot identity; foundation identity; index carrier identity and
kind; one canonical implicit index binder (de Bruijn BV0); a canonical
`SetKind`-valued body checked under `Δ;Γ, i:I ⊢ body : SetKind`; a
qualification manifest of requirements (never evidence); an explicit
foundation equality-interpretation identity; and a complete dependency
manifest. It contains **no** output carrier, target, range, ambient, or
universal set-of-sets, and **no** authority bits.

Identity and equality are separated:

- **Descriptor identity** is structural: a digest over the canonical encoding,
  alpha-invariant (de Bruijn; display names excluded). It is not mathematical
  equality.
- **Pointwise family equality** `∀ i∈I, value(F,i) ≡ε value(G,i)` exists only
  as an explicit theorem/proof relation under the equality interpretation `ε`
  bound by the descriptor.
- **No first-class extensional family equality** is introduced; extensional
  claims are external theorems consumed as evidence.
- **Respectfulness** `i ~I j ⇒ value(F,i) ≡ε value(F,j)` is a split
  obligation: admission binds the interpretation and requires schema-function
  respectfulness requirements to appear in the qualification manifest; the
  law itself is supplied as explicit evidence by the consuming
  foundation/SetTheory provider. Admission never certifies the law.

Value semantics: `value(F, p) = lower(body[p/BV0])` with qualifications
transported to requirements about `p` and rederived in the current context;
the result is either a canonical `SetKind` semantic term or a deferred
SessionLocal recipe retaining source and unmet requirements. No output carrier
is required or consulted.

Closedness: closed / portable / session-local are distinct classes;
session-local values are rejected at encoding, digest publication, and replay;
copy, deepcopy, saved contexts, and wire round-trips never change the class.

Codec and replay: a closed tagged length-prefixed canonical wire schema;
decoders reject unknown fields and unknown schema versions; wire bytes carry
no authority; decode reconstructs syntax only and external authority is
revalidated independently; `encode → decode → validate → re-encode` is
byte-exact; fresh-process replay reproduces the descriptor identity and mints
no authority.

Composition boundaries: the descriptor enters the generic carrier-origin
protocol (P) only as opaque canonical construction parameters validated by a
closed mathematical issuer; the external SetTheory boundary is the abstract
capability `FunctionalFamilySupport` (authorized `U` + origin evidence +
checked coverage `∀i∈I, ∀x∈f(i), x∈U`), with declared identity, version, and
strength; ADR-0021-style consumption uses an ephemeral non-core typed support
view over an independently authorized `U` with exact coverage, and coverage
creates no carrier.

## Rejected alternatives

- **R-B (targetless map-like object):** would force changes to map
  qualification/admission and codomain setoid semantics of `FormalMapSymbol`;
  reuses a type whose endpoint invariant is load-bearing. A distinct
  abstraction is cleaner.
- **R-C (foundation request only):** viable as a provider-facing wrapper but
  loses reusable foundation-neutral family identity; subsumed — a request can
  wrap an R-A descriptor.
- **R-D (`f : I → Sets`):** source strengthening; a universal set-of-sets is
  rejected.
- **R-E (functional relation with totality/uniqueness proof):** viable
  schema-level alternative, but a bounded relation over a pre-existing
  set-of-sets relocates the circularity, and it front-loads proof obligations
  that R-A keeps as explicit consumption-time evidence. Not selected; may be
  revisited if relational families become a source requirement.
- Weakening `FormalMapSymbol`'s target invariant or overloading
  `FormalSetFamily`'s ambient: rejected (RIR-AUTH-02/05).
- Encoding authority, formation evidence, or trust flags on the wire:
  rejected (RIR-CODEC-02).
- Julia identity or descriptor-identity coincidence as mathematical equality:
  rejected (RIR-EQ-01/04).

## Consequences

- The R axis disposition may advance to `DESIGN_READY_FOR_PROTOTYPE`: the
  representation shape, identity/equality models, respectfulness and
  qualification contracts, nested substitution obligations, value semantics,
  closedness classes, codec schema, replay model, authority firewall, and the
  P / ADR-0021 / SetTheory / PC-001 boundaries are specified to a testable
  level (RIR-* requirements) with non-production prototype evidence.
- A dedicated production-prototype campaign (3B1-RP) is required before any
  `src/**` change; its first obligation is to re-express this design over the
  production canonical IR (reusing the closed B-axis binder machinery) rather
  than the miniature AST used for design evidence.
- This ADR does not change the status of ADR-0021 or ADR-0022, does not
  upgrade PC-001 (remains Tier 0 PARTIAL / Tier 1 BLOCKED), and does not
  authorize P, F, or consumer implementation.
- If human review rejects the structural-identity / external-equality split,
  the fallback is R-E with explicit totality/uniqueness evidence, at the cost
  recorded above.
