# ADR-0024: Contextual Reduction and Source Retention

- Provenance: decision content imported from the sealed v0.2.1 line, where this was numbered ADR-0023; renumbered here because v0.3 ADR-0021/ADR-0022 already exist. Semantic content implemented on v0.3 by the v0.2.1 → v0.3 forward-port.
- Status: **Accepted** for v0.2.1 after implementation, qualification, and independent semantic verification of candidate 80d1e3ae676dfde69ebb02fd8b4667056118c263; imported to v0.3 under the same sealed evidence.
- Date: 2026-10-03
- Decision scope: SetSemantics v0.2.1 design; no production implementation
- Base: `8eb7d5866346aab8aaa180e6b6311e3c000a3ed0`

## Context

V03-BIND-14 is a P1 source-erasure defect. A semantic shortcut can remove a map,
carrier, ambient, operand, or signature before the current environment has
established that the source expression is meaningful. The reproduced cases are
full-target preimage, identity-map application, and membership in an EmptySet
whose ambient carries an expired nominal dependency.

Earlier binder work established three distinctions that this decision preserves:

- representation state is not capture state;
- a stored formation requirement is not current authority;
- structural syntax is not a current structural derivation.

The corresponding BIND-14 distinction is: **semantic reducibility is not
permission to erase source syntax**.

## Problem

The public helpers `map_apply_term`, `map_preimage_set`, and
`set_membership_formula` receive current formation facts but do not receive the
actual lexical frame stack. At that boundary, a nominal dependency may still be
live in an enclosing builder or may already have escaped. A saved
`FormationContext` cannot distinguish the two. Explicit de Bruijn coordinates
also require an actual binder-kind stack.

The existing scoped term recipes all have SetKind results. The canonical
`MapApplicationTerm` accepts only `FormalMapSymbol`; it cannot represent an
unresolved application of `IdentityMapTerm` or `CompositeMapTerm` without
changing the canonical type layout.

## Mathematical model

Keep the contextual formation judgment:

\[
\Delta;\Gamma \vdash e\;\mathrm{wf}.
\]

Here `Δ` is the actual nominal/BV binder-frame stack owned by the current
canonical traversal. `Γ` is the current `FormationContext` of membership
assumptions and formation facts. Neither context includes the authority of the
other: `X ∈ D ∈ Γ` does not imply `X ∈ Δ`.

Define contextual reduction by:

\[
\frac{
  \Delta;\Gamma\vdash e\;\mathrm{wf}
  \qquad e\equiv e'
  \qquad \operatorname{DropDeps}(e,e')\subseteq
        \operatorname{Discharged}_{\Delta,\Gamma}(e)
}{
  \Delta;\Gamma\vdash e\rightsquigarrow e'
}.
\]

`e ≡ e'` is a semantic equivalence over meaningful expressions. It does not
authorize applying an identity to malformed syntax. `EraseOK_{Δ,Γ}(e)` is the
corresponding readiness condition: exact lexical validity, current formation
validity, and current structural validity for the *complete source*.

Nominal liveness is discharged only by the exact token in an actual enclosing
frame. A BV is checked by its de Bruijn index and the kind of the owned frame at
that coordinate. Formation facts do not create lexical frames. Stored
requirements do not satisfy themselves. Structural outputs are re-derived from
validated children and current `Γ`.

## Decision

Reduction permission is always context-indexed. There is no bare
`e ↝ e'` simplifier rule.

Use a private three-way disposition in the implementation, without adding a
public enum:

- **READY**: full source validity has been established in actual `Δ` and current
  `Γ`; the semantic reduction may run.
- **DEFERRED**: the public construction boundary lacks actual binder evidence.
  Retain complete source syntax in a nonportable recipe.
- **INVALID**: a traversal with actual frames and current formation facts has
  enough information to show that an owner, coordinate, structural derivation,
  or formation premise is absent. Reject with the existing diagnostic/error
  style.

The public helpers defer unresolved nominal dependencies and open BV
coordinates. They may keep the existing immediate path for a ground source only
after formation and structural validation succeeds. An empty capture list is
not a readiness proof.

## Deferred representation model

Keep representation source-specific while sharing its lifecycle:

- Add `_ScopedMapApplication <: FormalTerm` with the complete map producer, the
  argument, the actual-domain membership requirement, and the map result kind.
  Its `formal_kind` is the producer's checked result kind, including ObjectKind
  and SetKind results. It is not an `IdentityMapTerm` surrogate and creates no
  new `FormalMapSymbol` identity.
- Add `_ScopedFullTargetPreimage <: _ScopedRecipeSet` for the full-target
  optimization when the complete producer cannot yet be discharged. It retains
  the complete producer and target subset; its recursively stored producer
  retains declared source, actual domain, target, and every composite member
  and intermediate endpoint. It remains a SetKind recipe.
- Reuse `_ScopedMembershipFormula` for bounded membership whose element, set, or
  ambient has unresolved source dependencies. It retains both the element and
  the complete set syntax plus the current membership requirement.
- Use a private operation-local `_ReductionEnvironment`, internally built from
  actual binder frames, their kinds, the current `FormationContext`, and
  structural facts freshly derived in the current lowering operation. It is
  not serializable, user-constructible through public API, or retained by a
  recipe. It packages existing traversal evidence; it does not create a second
  authority system.

Capture sets are derived from the complete pre-reduction tree at each decision;
they are not cached as certification. Requirements are syntax and are checked
against current `Γ` each time. Deferred recipes retain source semantics, never
proof that a source was once valid.

## Lexical and formation contexts

`Δ` records exact nominal identity and frame kind for surface binders, and an
anonymous owned frame plus kind for canonical BV binders. `Γ` continues to be
the current `FormationContext` and is shifted/canonicalized under binders by the
existing traversal.

Do not infer `Δ` from `_surface_context_binders(context)`. That helper examines
facts, not current enclosure, and may not reactivate an expired token.

## Reduction lifecycle

For each source-erasing recipe:

1. Discover dependencies from producer, operands, signature endpoints, ambient,
   and requirement syntax before reduction.
2. If the public helper has no actual `Δ` for a nominal capture or open BV,
   return the source-retaining recipe.
3. At binder-aware lowering, check exact nominal owners and BV coordinate/kind
   discipline for the whole source.
4. Validate source children recursively. Check each explicit formation
   requirement against current `Γ` or a structural fact derived from already
   validated children. Do not derive a conclusion from the requirement being
   checked.
5. Once the complete source has a current well-formedness derivation, apply the
   operation-specific equivalence and lower to existing canonical syntax.
6. On failure, return no reduced result and mutate no recipe or global state.

This is a recursive postorder validation: lexical ownership is resolved first;
structural-child validation and formation checks are interleaved node by node;
the root reduction runs only after all source nodes that it would erase are
valid. This avoids a false global ordering where structural derivation would
have to run without the formation premises of its children.

## Canonical boundary

Actual lexical frames first become available to the semantic traversal in
`forall_in`/`exists_in` lowering. `canonicalize` traverses surface binders with
their exact token identities and traverses canonical binders with BV kind
frames. `_lower_recipe` already receives both `binders` and `context`; it is the
first current boundary where actual frames and current formation facts coexist.
The implementation extends this path with kind-aware frame data and dispatches
the new recipes before any source-erasing branch.

Only lowered canonical terms and formulas may pass proof, digest, codec, or
replay boundaries. An unresolved recipe remains SessionLocal and must be
rejected there.

## Public API impact

No public export, mandatory argument, public binder token, or public reduction
context is added. The existing helper signatures and canonical concrete types
remain unchanged. An unresolved call may return a private SessionLocal subtype
of `FormalTerm` or `FormalFormula`, consistent with the existing scoped-recipe
boundary. Code that needs a portable result must pass through actual lowering.

## Alternatives

| Alternative | Decision |
|---|---|
| `_ScopedIdentityApplication` only | Rejected: correct but creates a one-off term recipe and leaves composite/map application controls to new wrappers. |
| General `_ScopedMapApplication` alone | Incomplete: solves map application but not full-target preimage, whose current tautology contains no producer syntax. |
| Generic `_DeferredSemanticTerm` with operation closures | Rejected: becomes a second IR; arbitrary closures are not inspectable, traversable, or deterministic. |
| Source-specific wrappers plus shared private protocol/environment | **Selected**: narrow representations, common validation lifecycle, canonical IR remains stable. |
| Expand canonical `MapApplicationTerm` to accept all map producers | Rejected: changes public concrete layout, equality/hash, codec/digest identity, replay, and kernel-facing cases. |
| Put binder frames in `FormationContext` | Rejected: conflates `Δ` with `Γ` and lets saved contexts resurrect liveness. |
| Add public `context + binders` keywords | Rejected: expands call-site burden and lets callers claim frame authority; internal traversal already owns the needed evidence. |

Global liveness registries, construction-history validity bits, disabling the
reductions, and blanket rejection of nominal sources are also rejected.

## Compatibility

Canonical `MapApplicationTerm`, `IdentityMapTerm`, and all existing canonical
IR layouts remain unchanged. Ground legal results retain their current canonical
bytes and semantic digests. No deferred codec tag or semantic digest identity
is introduced. Unresolved recipes have no portable encoding or semantic digest.
No proof-kernel rule changes; existing proof-formal validation rejects
SessionLocal syntax before kernel comparison.

## Performance

Capture discovery and full-source validation add recursive traversal on the
dependency-sensitive path. Ground reductions retain their fast path after
current readiness checks. Wrapper allocation is limited to unresolved nominal
or open-BV sources. Reuse structural derivations only within one lowering
operation; do not cache validity across calls.

## Testing strategy

Add an owning BIND-14 regression suite for ground, live, expired, foreign,
saved-context, BV, composite, partial-map, EmptySet, structural-child,
substitution, copy, nested, portability, and canonical-byte/digest cases. Add a
mutation that removes the shared pre-erasure validation gate and must fail an
ordinary owning assertion. Re-run the full existing BIND-11/BIND-12/BIND-13,
mutation, qualification, replay, depot, property/fuzz, and constitutional
owners. Then perform a fresh independent semantic verification; a prior
incomplete verification cannot be resumed.

The current design prototype is evidence for representation plausibility only.
It is not repair qualification.

## Open questions

- Does the production audit reveal additional source-erasing operators that
  need a dedicated narrow recipe beyond the three confirmed surfaces?
- Can the new private frame object share the current `binders` tuple without
  changing nominal-to-BV semantics at nested Phase-F binders?
- Which structured diagnostic should report a formation requirement missing at
  the owning lowering boundary while preserving existing `ArgumentError`
  compatibility?

These are implementation details with defined invariants; none changes the
selected architecture.

## Implementation gates

Implementation may start only from the named design branch's exact base and
only after adopting this ADR as a design constraint. The candidate stays
unrepaired until its tests, mutation, complete qualification, preservation
checks, and fresh independent verification finish. Until then this ADR remains
**Proposed**.
