# ADR-0025: Validated Binder Domains in Local Context Construction

- Status: **Accepted** for v0.3. Forward-ported from v0.2.2 ADR-0024
  (`adr/ADR-0024-validated-binder-domains-in-local-context-construction.md`
  on the v0.2.x line) after implementation, full qualification, fresh
  independent semantic verification
  (`942d60cda7be97eeeff1fee7802eac969acc5eb0`), verification-derived mutation
  hardening (`e63741e64105a65472c0bccabc101591377ac021`), and the sealed,
  remotely published v0.2.2 release
  (`786d7fa3ee3cd2f575a641392bbf385640f9fe4f`).
- Date: 2026-10-04 (v0.2.2 decision); forward-ported to v0.3 on 2026-10-05.
- Decision scope: SetSemantics v0.2.2 design; no production implementation
  in the design campaign
- Base: `49d1316886f8f3534fe906718a302031128a81a8` (v0.2.1 release commit)
- Design evidence:
  `docs/V0.2.2_FP3B001_Binder_Domain_Context_Cycle_Triage.md`,
  `docs/V0.2.2_FP3B001_Binder_Domain_Context_Cycle_Design.md`

## Context

FP-3B0-01: a contextually deferred SetKind source used as a nested surface
binder domain drives canonicalization into unbounded recursion on valid
public input. Triage (with runtime object-identity evidence) shows the domain
validation `Δ;Γ ⊢ D_s ↝ D_c` already succeeds before the binder is entered,
but the surface/scoped binder entries construct the binder-local formation
fact from the stale source `D_s` rather than from `D_c`. The resulting body
environment re-enters `D_s` through itself: lowering any genuine body
occurrence of the deferred source re-derives the current facts from a context
that contains `x ∈ D_s`, whose canonicalization lowers `D_s` again.

The canonical binder paths, the Phase-F paths, and the kernel already follow
the correct rule: the local fact is `BV0 ∈ shift(D_c, 1, 0)` — the validated
domain, shifted into the new binder depth.

Earlier distinctions this decision preserves: representation state is not
capture state (BIND-11); a stored requirement is not current evidence
(BIND-12); structural syntax is not a current derivation (BIND-13);
reducibility is not permission to erase source (BIND-14; v0.2.1 ADR-0023,
forward-ported as v0.3 ADR-0024).

## Decision

Binder-local formation evidence is constructed from the **validated** binder
domain, shifted into the new binder depth:

```
x ∈ shift(D_c, 1, 0)
```

Formally (BINDER-DOMAIN-CONTEXT-01…04): after `Δ;Γ ⊢ D_s ↝ D_c`, entering
the binder forms `Γ′ = shift(Γ) ∪ {x ∈ shift(D_c, 1, 0)}` — never
`Γ ∪ {x ∈ D_s}`. Entering a binder is context-progressing: constructing the
body environment may not require re-entering the same unresolved domain under
that very environment. The binder variable keeps its nominal identity;
nominal identity is never shifted. Source-language builder-time contexts and
lowering-time canonicalization contexts remain distinct phases
(BINDER-DOMAIN-CONTEXT-05); this decision governs the lowering-time phase.

No new public API, no new canonical IR node, no codec/digest/kernel change,
no `FormationContext` shape change. No termination guards (visited sets,
depth caps, `catch StackOverflowError`) are introduced: the cycle is removed
at construction, not masked at traversal.

## Consequences

- The four lowering-time binder entries (`_SurfaceForAllInFormula`,
  `_SurfaceExistsInFormula`, `_ScopedComprehension`, `_ScopedSetFamily`)
  share one private helper for local-fact construction.
- Valid deferred nested binder domains canonicalize; ground canonical bytes
  and digests are unchanged (local facts are context-internal).
- The formation firewall is unchanged: semantic SetKind results remain
  non-domains for comprehension/family/semantic-quantifier builders.
- Builder-time contexts continue to use source-language facts; they are not
  fed to lowering-time context re-derivation.
- Recorded residual observation (not a defect of this decision):
  `_source_retaining_preimage` builds its local fact unshifted from
  `signature.domain`; revisit if a producer ever carries a BV-dependent
  signature domain.
