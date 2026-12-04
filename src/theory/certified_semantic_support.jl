# Campaign 3B1-S: Certified Semantic Support & Verified Semantic Elaboration.
# Internal only (not exported; no public API, proof kernel, binder, or formal
# TheoryBundle wire schema change).
#
# Architectural invariants preserved:
# - INV-PRES-01: No implicit semantic promotion (S remains non-core).
# - INV-PRES-02: Explicit provenance (carrier origin vs coverage vs target IR).
# - INV-PRES-03: Exact binding to checking theory, foundation, terms, kinds, scope.
# - INV-PRES-04: Foreign evidence rejected; display names never confer identity.
# - INV-PRES-05: Guarded universal (=>) and existential (&&) always preserve guards.
# - INV-PRES-06: Products inherit core authority recursively only from core factors.
# - INV-PRES-07: Support views are non-core ephemeral views, never FormalTerm/Declaration.
# - INV-PRES-08: Replay rechecks theory ancestry, carrier, coverage, and target.
# - INV-PRES-09: Pure, failure-atomic validation and elaboration.
# - INV-PRES-11: Existing trusted proof kernel is unmodified and final authority.

const _SUPPORT_REPLAY_SCHEMA = "SetSemanticsSupportReplayRecipe"
const _SUPPORT_REPLAY_VERSION = 0x01
const _SUPPORT_VIEW_DIGEST_DOMAIN = "SetSemantics/CertifiedSemanticSupport/v1"
const _FAMILY_SUPPORT_VIEW_DIGEST_DOMAIN = "SetSemantics/CertifiedFamilySupport/v1"

# ---------------------------------------------------------------------------
# Shared Helpers: Ancestry, Carrier Authority, Coverage Target & Evidence
# ---------------------------------------------------------------------------

"""Return true iff `ancestor` is an exact ancestor (or equal) of `descendant`
in the immutable `TheorySnapshot` parent chain with matching foundation."""
function _is_theory_ancestor(ancestor::TheorySnapshot, descendant::TheorySnapshot)
    ancestor.profile.digest == descendant.profile.digest || return false
    cursor = descendant
    while true
        cursor.digest == ancestor.digest && return true
        cursor.parent === nothing && return false
        cursor = cursor.parent::TheorySnapshot
    end
end

"""Resolve a `DeclaredConstantTerm` to its admitted declaration in `theory`."""
function _resolve_declared_term(theory::TheorySnapshot, term::DeclaredConstantTerm)
    cursor = theory
    while cursor.added !== nothing
        entry = cursor.added::TheoryEntry
        decl = entry.declaration
        if semantic_id(decl) == term.semantic_id
            return entry
        end
        cursor = cursor.parent::TheorySnapshot
    end
    throw(UnknownDeclarationReferenceError(term.semantic_id))
end

"""Validate that `carrier` is an independently authorized structural carrier in `theory`
compatible with `element_kind`.

Supports admitted `SetDeclaration`, admitted `_ConstructedCarrierDeclaration`,
and recursive `ProductSetTerm` over authorized carriers. Rejects unadmitted
candidates, raw descriptors, non-core semantic sets, and foreign carriers.
"""
function _validate_support_carrier(theory::TheorySnapshot, carrier::FormalTerm,
        expected_kind::FormalKind)
    _require_term_kind(expected_kind)
    _is_core_formation_domain(carrier) || throw(ArgumentError(
        "support carrier must be a core formation domain"))
    _require_formation_domain(carrier)
    if carrier isa DeclaredConstantTerm
        entry = _resolve_declared_term(theory, carrier)
        decl = entry.declaration
        _is_set_declaration(decl) || throw(ArgumentError(
            "support carrier declaration is not an admitted set or constructed carrier"))
        element_kind(decl) === expected_kind || throw(ArgumentError(
            "support carrier element kind mismatch"))
        return entry
    elseif carrier isa ProductSetTerm
        _validate_support_carrier_factor(theory, carrier.left_set)
        _validate_support_carrier_factor(theory, carrier.right_set)
        return nothing
    end
    throw(ArgumentError(
        "support carrier must be an admitted set declaration, constructed carrier, or product thereof"))
end

function _validate_support_carrier_factor(theory::TheorySnapshot, factor::FormalTerm)
    _is_core_formation_domain(factor) || throw(ArgumentError(
        "product carrier factor must be a core formation domain"))
    if factor isa DeclaredConstantTerm
        entry = _resolve_declared_term(theory, factor)
        _is_set_declaration(entry.declaration) || throw(ArgumentError(
            "product carrier factor is not an admitted set or constructed carrier"))
        return entry
    elseif factor isa ProductSetTerm
        _validate_support_carrier_factor(theory, factor.left_set)
        _validate_support_carrier_factor(theory, factor.right_set)
        return nothing
    end
    throw(ArgumentError("unsupported product carrier factor"))
end

"""Construct the exact global coverage target: `forall x in S, x in U`."""
function _exact_coverage_target(semantic_set::FormalTerm,
        support_carrier::FormalTerm, element_kind::FormalKind)
    _require_kind(semantic_set, SetKind, "semantic set")
    _require_kind(support_carrier, SetKind, "support carrier")
    _require_term_kind(element_kind)
    shifted_carrier = shift_bound_variables(support_carrier, 1)
    body = MembershipFormula(BoundVariableTerm(0, element_kind), shifted_carrier)
    return _make_forall_in(semantic_set, element_kind, body)
end

"""Explicit provenance summary separated by mathematical role."""
struct _SupportEvidenceProvenance
    evidence_kind::Symbol # :theorem or :checked_proof
    evidence_ref::Union{Nothing,DeclarationRef}
    proof_digest::SemanticDigest
    checking_theory_digest::SemanticDigest
    foundation_digest::SemanticDigest
    axiom_dependencies::Tuple{Vararg{DeclarationRef}}
    theorem_dependencies::Tuple{Vararg{DeclarationRef}}
    assumption_dependencies::Tuple{Vararg{AdmissionAssumptionRef}}
    carrier_has_assumed_existence::Bool
end

function _carrier_existence_assumed(theory::TheorySnapshot, carrier::FormalTerm)
    if carrier isa DeclaredConstantTerm
        entry = _resolve_declared_term(theory, carrier)
        if entry.declaration isa _ConstructedCarrierDeclaration
            ev = entry.admission.evidence
            return ev isa _ConstructedCarrierAdmissionEvidence &&
                ev.existence_basis isa _AssumedExistenceBasis
        end
        return false
    elseif carrier isa ProductSetTerm
        return _carrier_existence_assumed(theory, carrier.left_set) ||
            _carrier_existence_assumed(theory, carrier.right_set)
    end
    return false
end

"""Validate exact coverage evidence against `expected_target` in `theory`.

Accepts an admitted `Theorem` (re-verified in `theory`) or a `CheckedProofArtifact`
checked in `theory`. Explicitly rejects `Axiom`, `Conjecture`, `Bool`, `Judgment`,
foreign theories, wrong targets, reversed coverage, U-relative inclusion, and
atomic `SubsetFormula`.
"""
function _validate_coverage_evidence(theory::TheorySnapshot,
        expected_target::FormalFormula, evidence, carrier::FormalTerm)
    expected_digest = semantic_digest(expected_target)
    carrier_assumed = _carrier_existence_assumed(theory, carrier)

    if evidence isa Theorem
        ref = declaration_ref(evidence)
        entry = _entry_for(theory, ref)
        entry.declaration == evidence || throw(ArgumentError(
            "coverage theorem does not match admitted declaration in theory"))
        entry.declaration.foundation_digest == theory.profile.digest ||
            throw(ArgumentError("coverage theorem foundation mismatch"))
        proof = entry.admission.evidence
        proof isa CheckedProofArtifact || throw(ArgumentError(
            "coverage theorem lacks a CheckedProofArtifact"))
        _ir_equal(statement(evidence), expected_target) &&
            semantic_digest(statement(evidence)) == expected_digest ||
            throw(ArgumentError("coverage theorem statement does not match exact coverage target"))
        # Re-check proof artifact digest & kernel validity in its checking theory
        checked = checked_proof(proof.checking_theory, statement(evidence),
            proof.premises, proof.certificate)
        checked.digest == proof.digest || throw(ArgumentError(
            "coverage theorem proof artifact digest mismatch"))
        _is_theory_ancestor(proof.checking_theory, theory) || throw(ArgumentError(
            "coverage theorem checking theory is not an ancestor of current theory"))
        report = explain(theory, evidence)
        return _SupportEvidenceProvenance(
            :theorem, ref, proof.digest, theory.digest, theory.profile.digest,
            Tuple{Vararg{DeclarationRef}}(report.axioms),
            Tuple{Vararg{DeclarationRef}}(report.theorems),
            Tuple{Vararg{AdmissionAssumptionRef}}(report.admission_assumptions),
            carrier_assumed)
    elseif evidence isa CheckedProofArtifact
        evidence.provisional_candidate === nothing || throw(ArgumentError(
            "provisional obligation proof cannot serve as coverage evidence"))
        evidence.foundation_digest == theory.profile.digest || throw(ArgumentError(
            "coverage proof foundation mismatch"))
        evidence.checking_theory_digest == theory.digest || throw(ArgumentError(
            "coverage proof checking theory does not match current theory"))
        _ir_equal(evidence.target, expected_target) &&
            semantic_digest(evidence.target) == expected_digest ||
            throw(ArgumentError("coverage proof target does not match exact coverage target"))
        checked = checked_proof(theory, evidence.target, evidence.premises,
            evidence.certificate)
        checked.digest == evidence.digest || throw(ArgumentError(
            "coverage proof artifact failed re-verification"))
        seen = Set{DeclarationRef}()
        definitions = Set{DeclarationRef}()
        theorems = Set{DeclarationRef}()
        axioms = Set{DeclarationRef}()
        assumptions = Set{AdmissionAssumptionRef}()
        obligation_proofs = Set{SemanticDigest}()
        _provenance_proof!(theory, evidence, seen, definitions, theorems,
            axioms, assumptions, obligation_proofs)
        return _SupportEvidenceProvenance(
            :checked_proof, nothing, evidence.digest, theory.digest,
            theory.profile.digest, _ordered_refs(axioms),
            _ordered_refs(theorems), _ordered_assumptions(assumptions),
            carrier_assumed)
    end
    throw(ArgumentError(
        "coverage evidence must be an admitted Theorem or CheckedProofArtifact; got $(typeof(evidence))"))
end

# ---------------------------------------------------------------------------
# S1: Non-Core Ephemeral Certified Single-Set Support View
# ---------------------------------------------------------------------------

struct _CertifiedSupportSeal end
const _CERTIFIED_SUPPORT_SEAL = _CertifiedSupportSeal()

"""Non-core ephemeral support view binding a semantic set `S` to an independently
authorized core carrier `U` via exact checked coverage `forall x in S, x in U`.

Not a `FormalTerm`, not an `AbstractDeclaration`, not a core carrier, and grants
no formation authority to `S`.
"""
struct _CertifiedSemanticSupport
    semantic_set::FormalTerm
    support_carrier::FormalTerm
    element_kind::FormalKind
    guard_kind::Symbol # :atomic or :phase_f
    checking_theory::TheorySnapshot
    checking_theory_digest::SemanticDigest
    foundation_digest::SemanticDigest
    coverage_target::ForAllInFormula
    coverage_evidence::Union{Theorem,CheckedProofArtifact}
    provenance::_SupportEvidenceProvenance
    view_digest::SemanticDigest

    function _CertifiedSemanticSupport(semantic_set::FormalTerm,
            support_carrier::FormalTerm, element_kind::FormalKind,
            guard_kind::Symbol, checking_theory::TheorySnapshot,
            coverage_target::ForAllInFormula,
            coverage_evidence::Union{Theorem,CheckedProofArtifact},
            provenance::_SupportEvidenceProvenance, seal::_CertifiedSupportSeal)
        seal === _CERTIFIED_SUPPORT_SEAL || throw(ArgumentError("invalid support seal"))
        guard_kind === :atomic ||
            throw(ArgumentError("guard_kind must be :atomic (guard_kind=:phase_f is deferred to F-axis until a checked membership bridge exists)"))
        vdigest = _hash_fields(_SUPPORT_VIEW_DIGEST_DOMAIN,
            checking_theory.profile.digest.hex,
            checking_theory.digest.hex,
            semantic_digest(semantic_set).hex,
            semantic_digest(support_carrier).hex,
            string(element_kind),
            string(guard_kind),
            semantic_digest(coverage_target).hex,
            provenance.proof_digest.hex)
        return new(semantic_set, support_carrier, element_kind, guard_kind,
            checking_theory, checking_theory.digest, checking_theory.profile.digest,
            coverage_target, coverage_evidence, provenance, vdigest)
    end
end

"""Construct an ephemeral `_CertifiedSemanticSupport` view in `theory`.

Validates:
1. `support_carrier` is independently authorized in `theory` with `element_kind`.
2. `semantic_set` has `SetKind` and is portable (no session-local escape).
3. `coverage_evidence` proves the exact target `forall x in S, x in U` in `theory`.
"""
function _certify_semantic_support(theory::TheorySnapshot,
        semantic_set::FormalTerm, support_carrier::FormalTerm,
        element_kind::FormalKind, coverage_evidence;
        guard_kind::Symbol=:atomic)
    _require_kind(semantic_set, SetKind, "semantic set")
    is_portable(semantic_set) || throw(ArgumentError(
        "semantic set must be portable for certified semantic support"))
    is_portable(support_carrier) || throw(ArgumentError(
        "support carrier must be portable"))
    _validate_support_carrier(theory, support_carrier, element_kind)
    if guard_kind === :phase_f
        throw(ArgumentError(
            "guard_kind=:phase_f is not supported for certified semantic support without a checked membership bridge; deferred to F-axis"))
    elseif guard_kind !== :atomic
        throw(ArgumentError("guard_kind must be :atomic"))
    end
    target = _exact_coverage_target(semantic_set, support_carrier, element_kind)
    prov = _validate_coverage_evidence(theory, target, coverage_evidence, support_carrier)
    return _CertifiedSemanticSupport(semantic_set, support_carrier, element_kind,
        guard_kind, theory, target, coverage_evidence, prov, _CERTIFIED_SUPPORT_SEAL)
end

"""Re-validate that a support view is consumed in its exact checking theory and
that its carrier and coverage evidence still hold."""
function _consume_semantic_support(theory::TheorySnapshot,
        support::_CertifiedSemanticSupport)
    support.foundation_digest == theory.profile.digest || throw(ArgumentError(
        "support view foundation does not match current theory"))
    support.checking_theory_digest == theory.digest || throw(ArgumentError(
        "stale or foreign support view: checking theory digest mismatch; rebind explicitly"))
    _validate_support_carrier(theory, support.support_carrier, support.element_kind)
    _validate_coverage_evidence(theory, support.coverage_target,
        support.coverage_evidence, support.support_carrier)
    return support
end

"""Explicitly rebind a support view into a descendant `new_theory` by verifying
ancestry and re-validating carrier and coverage evidence."""
function _rebind_semantic_support(new_theory::TheorySnapshot,
        support::_CertifiedSemanticSupport)
    _is_theory_ancestor(support.checking_theory, new_theory) || throw(ArgumentError(
        "cannot rebind support view: original theory is not an ancestor of target theory"))
    return _certify_semantic_support(new_theory, support.semantic_set,
        support.support_carrier, support.element_kind, support.coverage_evidence;
        guard_kind=support.guard_kind)
end

"""Produce guarded universal quantification `forall x in U, M(x, S) => P(x)`
reusing `_SemanticDomain` and `_semantic_domain_quantifier`."""
function _supported_forall(body_builder::Function, theory::TheorySnapshot,
        support::_CertifiedSemanticSupport;
        name::Symbol=:x, context::FormationContext=FormationContext())
    _consume_semantic_support(theory, support)
    domain = _SemanticDomain(support.semantic_set, support.support_carrier,
        support.element_kind, support.guard_kind)
    return _semantic_domain_quantifier(body_builder, domain, true; name, context)
end

"""Produce guarded existential quantification `exists x in U, M(x, S) && P(x)`
reusing `_SemanticDomain` and `_semantic_domain_quantifier`."""
function _supported_exists(body_builder::Function, theory::TheorySnapshot,
        support::_CertifiedSemanticSupport;
        name::Symbol=:x, context::FormationContext=FormationContext())
    _consume_semantic_support(theory, support)
    domain = _SemanticDomain(support.semantic_set, support.support_carrier,
        support.element_kind, support.guard_kind)
    return _semantic_domain_quantifier(body_builder, domain, false; name, context)
end

# ---------------------------------------------------------------------------
# S2: Verified Semantic Elaboration (S-LOGIC-01 .. S-LOGIC-04)
# ---------------------------------------------------------------------------

"""Build a kernel-checkable certificate for S-LOGIC-01:
`(forall x in S, P(x)) => (forall x in U, x in S => P(x))`.
Does NOT require coverage C(S, U).
"""
function _prove_s_logic_01(A::ForAllInFormula, B::ForAllInFormula;
        eigen_id::AbstractString="__s_logic_01_x")
    S = A.domain
    U = B.domain
    k = A.binder_kind
    k === B.binder_kind || throw(ArgumentError("S-LOGIC-01 binder kind mismatch"))
    x = ParameterTerm(String(eigen_id), k)
    x_in_S = MembershipFormula(x, S)
    # Context inside: [A, x in U, x in S]
    nodes = (
        HypothesisNode(1),          # 1: A = forall x in S, P(x)
        ForAllElimNode(1, x),       # 2: P(x) (uses x in S at hyp 3)
        ImplicationIntroNode(x_in_S, 2), # 3: x in S => P(x)
        ForAllIntroNode(B, x, 3),   # 4: B = forall x in U, x in S => P(x)
        ImplicationIntroNode(A, 4), # 5: A => B
    )
    return ProofCertificate(nodes, 5)
end

"""Build a kernel-checkable certificate for S-LOGIC-02:
`(C(S,U) && B(P)) => A(P)`, where `C(S,U) = forall x in S, x in U`,
`B(P) = forall x in U, x in S => P(x)`, `A(P) = forall x in S, P(x)`.
Requires exact coverage C(S, U). Uses cut-like `ImplicationIntroNode`/`ImplicationElimNode`.
"""
function _prove_s_logic_02(C::ForAllInFormula, A::ForAllInFormula,
        B::ForAllInFormula; eigen_id::AbstractString="__s_logic_02_x")
    U = B.domain
    k = A.binder_kind
    k === B.binder_kind && k === C.binder_kind ||
        throw(ArgumentError("S-LOGIC-02 binder kind mismatch"))
    x = ParameterTerm(String(eigen_id), k)
    x_in_U = MembershipFormula(x, U)
    conj = AndFormula(C, B)
    # Inside ForAllIntroNode(A, x): hyps = [C && B, x in S]
    # Inside ImplicationIntroNode(x in U): hyps = [C && B, x in S, x in U]
    nodes = (
        HypothesisNode(1),                 # 1: C && B
        AndElimLeftNode(1),                # 2: C
        AndElimRightNode(1),               # 3: B
        ForAllElimNode(2, x),              # 4: x in U (uses x in S at hyp 2)
        ForAllElimNode(3, x),              # 5: x in S => P(x) (uses x in U at hyp 3)
        HypothesisNode(2),                 # 6: x in S
        ImplicationElimNode(5, 6),         # 7: P(x)
        ImplicationIntroNode(x_in_U, 7),   # 8: x in U => P(x)
        ImplicationElimNode(8, 4),         # 9: P(x)
        ForAllIntroNode(A, x, 9),          # 10: A
        ImplicationIntroNode(conj, 10),    # 11: (C && B) => A
    )
    return ProofCertificate(nodes, 11)
end

"""Build a kernel-checkable certificate for S-LOGIC-03:
`(C(S,U) && E(P)) => F(P)`, where `C(S,U) = forall x in S, x in U`,
`E(P) = exists x in S, P(x)`, `F(P) = exists x in U, x in S && P(x)`.
Requires exact coverage C(S, U).
"""
function _prove_s_logic_03(C::ForAllInFormula, E::ExistsInFormula,
        F::ExistsInFormula; eigen_id::AbstractString="__s_logic_03_x")
    U = F.domain
    k = E.binder_kind
    k === F.binder_kind && k === C.binder_kind ||
        throw(ArgumentError("S-LOGIC-03 binder kind mismatch"))
    x = ParameterTerm(String(eigen_id), k)
    x_in_U = MembershipFormula(x, U)
    conj = AndFormula(C, E)
    # Inside ExistsElimNode(E, x): hyps = [C && E, x in S, P(x)]
    # Inside ImplicationIntroNode(x in U): hyps = [C && E, x in S, P(x), x in U]
    nodes = (
        HypothesisNode(1),                 # 1: C && E
        AndElimLeftNode(1),                # 2: C
        AndElimRightNode(1),               # 3: E
        ForAllElimNode(2, x),              # 4: x in U (uses x in S at hyp 2)
        HypothesisNode(2),                 # 5: x in S
        HypothesisNode(3),                 # 6: P(x)
        AndIntroNode(5, 6),                # 7: x in S && P(x)
        ExistsIntroNode(F, x, 7),          # 8: F (uses x in U at hyp 4)
        ImplicationIntroNode(x_in_U, 8),   # 9: x in U => F
        ImplicationElimNode(9, 4),         # 10: F
        ExistsElimNode(3, x, 10),          # 11: F
        ImplicationIntroNode(conj, 11),    # 12: (C && E) => F
    )
    return ProofCertificate(nodes, 12)
end

"""Build a kernel-checkable certificate for S-LOGIC-04:
`(exists x in U, x in S && P(x)) => (exists x in S, P(x))`.
Does NOT require coverage C(S, U).
"""
function _prove_s_logic_04(E::ExistsInFormula, F::ExistsInFormula;
        eigen_id::AbstractString="__s_logic_04_x")
    S = E.domain
    k = E.binder_kind
    k === F.binder_kind || throw(ArgumentError("S-LOGIC-04 binder kind mismatch"))
    x = ParameterTerm(String(eigen_id), k)
    x_in_S = MembershipFormula(x, S)
    # Inside ExistsElimNode(F, x): hyps = [F, x in U, x in S && P(x)]
    # Inside ImplicationIntroNode(x in S): hyps = [F, x in U, x in S && P(x), x in S]
    nodes = (
        HypothesisNode(1),                 # 1: F
        HypothesisNode(3),                 # 2: x in S && P(x)
        AndElimLeftNode(2),                # 3: x in S
        AndElimRightNode(2),               # 4: P(x)
        ExistsIntroNode(E, x, 4),          # 5: E (uses x in S at hyp 4)
        ImplicationIntroNode(x_in_S, 5),   # 6: x in S => E
        ImplicationElimNode(6, 3),         # 7: E
        ExistsElimNode(1, x, 7),           # 8: E
        ImplicationIntroNode(F, 8),        # 9: F => E
    )
    return ProofCertificate(nodes, 9)
end

"""Result of verified semantic elaboration, separating certification level and provenance."""
struct _SemanticElaborationResult
    guarded_formula::FormalFormula
    original_formula::Union{Nothing,FormalFormula}
    certification_level::Symbol # :CoverageChecked or :EquivalenceChecked
    forward_certificate::Union{Nothing,ProofCertificate}
    backward_certificate::Union{Nothing,ProofCertificate}
    support_provenance::_SupportEvidenceProvenance
    original_formable::Bool
end

"""Elaborate a supported universal or existential quantifier and, when the original
un-guarded formula is also formable in the core IR and `guard_kind === :atomic`,
certify both logical directions via the unmodified proof kernel."""
function _elaborate_supported_quantifier(body_builder::Function,
        theory::TheorySnapshot, support::_CertifiedSemanticSupport,
        universal::Bool; name::Symbol=:x,
        context::FormationContext=FormationContext())
    _consume_semantic_support(theory, support)
    guarded = universal ?
        _supported_forall(body_builder, theory, support; name, context) :
        _supported_exists(body_builder, theory, support; name, context)

    # Attempt to form the original un-guarded formula (may fail in Case B)
    original = nothing
    original_formable = false
    if support.guard_kind === :atomic
        try
            binder = universal ? forall_in : exists_in
            cand = binder(support.semantic_set; name, kind=support.element_kind,
                context) do x, local_ctx
                applicable(body_builder, x, local_ctx) ?
                    body_builder(x, local_ctx) : body_builder(x)
            end
            if cand isa FormalFormula && is_portable(cand)
                original = cand
                original_formable = true
            end
        catch
            original = nothing
            original_formable = false
        end
    end

    if original_formable && original !== nothing && is_portable(guarded)
        C = support.coverage_target
        if universal
            fwd_cert = _prove_s_logic_01(original::ForAllInFormula, guarded::ForAllInFormula)
            bwd_cert = _prove_s_logic_02(C, original::ForAllInFormula, guarded::ForAllInFormula)
            fwd_goal = ImpliesFormula(original, guarded)
            bwd_goal = ImpliesFormula(AndFormula(C, guarded), original)
        else
            fwd_cert = _prove_s_logic_03(C, original::ExistsInFormula, guarded::ExistsInFormula)
            bwd_cert = _prove_s_logic_04(original::ExistsInFormula, guarded::ExistsInFormula)
            fwd_goal = ImpliesFormula(AndFormula(C, original), guarded)
            bwd_goal = ImpliesFormula(guarded, original)
        end
        if proof_accepted(check_certificate(fwd_cert; goal=fwd_goal)) &&
                proof_accepted(check_certificate(bwd_cert; goal=bwd_goal))
            return _SemanticElaborationResult(guarded, original, :EquivalenceChecked,
                fwd_cert, bwd_cert, support.provenance, true)
        end
    end

    return _SemanticElaborationResult(guarded, original, :CoverageChecked,
        nothing, nothing, support.provenance, original_formable)
end

# ---------------------------------------------------------------------------
# S3: Certified Family Support & RIF Binder-Aware Integration
# ---------------------------------------------------------------------------

"""Binder-aware elaboration of a validated `_RangeIndependentFamilyDescriptor`
at a local index term `index_term` (e.g. a surface variable or bound variable)
inside `context`.

Unlike `_rif_family_value` (which requires a closed portable term `p` and is left
unmodified), this elaborates the descriptor body under an active binder while
still enforcing:
1. Descriptor is not session-local.
2. `index_term` has `descriptor.index_kind`.
3. Every `membership_requirement` transported to `index_term` is satisfied in `context`.
"""
function _rif_binder_elaborate(descriptor::_RangeIndependentFamilyDescriptor,
        index_term::FormalTerm, context::FormationContext)
    _rif_session_local(descriptor) && throw(ArgumentError(
        "session-local range-independent family descriptors cannot be elaborated"))
    formal_kind(index_term) === descriptor.index_kind || throw(ArgumentError(
        "RIF binder index term has wrong formal kind"))
    facts = index_term isa _SurfaceVariableTerm ? context.facts : _formation_facts(context)
    for req in descriptor.membership_requirements
        transported = substitute_bound(req, index_term; index=0)::MembershipFormula
        _has_formation_fact(facts, transported) || throw(ArgumentError(
            "RIF membership requirement not satisfied in current formation context"))
    end
    return substitute_bound(descriptor.body, index_term; index=0)
end

"""Canonicalize an optional index guard callable ONCE into a canonical `FormalFormula`
under BV0 of kind `index_kind`. Never invokes `index_guard` more than once."""
function _canonicalize_family_index_guard(index_domain::FormalTerm,
        index_kind::FormalKind, index_guard::Union{Nothing,Function})
    index_guard === nothing && return nothing
    wrapper = forall_in(index_domain; name=:i, kind=index_kind) do i, ctx_i
        qi = applicable(index_guard, i, ctx_i) ? index_guard(i, ctx_i) : index_guard(i)
        qi isa FormalFormula || throw(ArgumentError("index_guard must return a FormalFormula"))
        return qi
    end
    return wrapper.body
end

"""Construct the exact family coverage target from an already-canonicalized guard IR
(under BV0 of kind `descriptor.index_kind`):
`forall i in I, (Q(i) => forall x in A(i), x in U)` (or without `Q(i)` if `guard_formula === nothing`).
"""
function _exact_family_coverage_target_from_guard(
        descriptor::_RangeIndependentFamilyDescriptor,
        index_domain::FormalTerm, support_carrier::FormalTerm,
        element_kind::FormalKind,
        guard_formula::Union{Nothing,FormalFormula})
    _require_formation_domain(index_domain)
    _require_formation_domain(support_carrier)
    _require_term_kind(element_kind)
    return forall_in(index_domain; name=:i, kind=descriptor.index_kind) do i, ctx_i
        Ai = _rif_binder_elaborate(descriptor, i, ctx_i)
        inner = forall_in(Ai; name=:x, kind=element_kind, context=ctx_i) do x, _
            membership_formula(x, support_carrier)
        end
        if guard_formula === nothing
            return inner
        else
            qi = substitute_bound(guard_formula, i; index=0)
            return ImpliesFormula(qi, inner)
        end
    end
end

"""Construct the exact family coverage target:
`forall i in I, (Q(i) => forall x in A(i), x in U)` (or without `Q(i)` if `index_guard === nothing`).
"""
function _exact_family_coverage_target(descriptor::_RangeIndependentFamilyDescriptor,
        index_domain::FormalTerm, support_carrier::FormalTerm,
        element_kind::FormalKind;
        index_guard::Union{Nothing,Function}=nothing)
    guard_formula = _canonicalize_family_index_guard(index_domain,
        descriptor.index_kind, index_guard)
    return _exact_family_coverage_target_from_guard(descriptor, index_domain,
        support_carrier, element_kind, guard_formula)
end

"""Validate that every declaration referenced by a RIF descriptor (index carrier,
body, membership requirements, and manifest dependencies) is admitted in `origin_theory`,
has matching IR signatures in both `origin_theory` and `checking_theory`, and resolves
to the exact same declaration identity across snapshots."""
function _validate_rif_descriptor_dependencies(origin_theory::TheorySnapshot,
        checking_theory::TheorySnapshot,
        descriptor::_RangeIndependentFamilyDescriptor)
    origin_idx = _entry_for(origin_theory, descriptor.index_carrier)
    checking_idx = _entry_for(checking_theory, descriptor.index_carrier)
    origin_idx.digest == checking_idx.digest &&
        origin_idx.declaration == checking_idx.declaration ||
        throw(ArgumentError("RIF index carrier identity mismatch between origin and checking theories"))
    _is_set_declaration(origin_idx.declaration) || throw(ArgumentError(
        "RIF index carrier is not an admitted set or constructed carrier"))
    SetSemantics.element_kind(origin_idx.declaration) === descriptor.index_kind ||
        throw(ArgumentError("RIF index kind mismatch with resolved index carrier"))

    # Verify all symbols in body and membership requirements in both origin_theory and checking_theory
    _check_signature_symbols!(origin_theory, descriptor.body)
    _check_signature_symbols!(checking_theory, descriptor.body)
    for req in descriptor.membership_requirements
        _check_signature_symbols!(origin_theory, req)
        _check_signature_symbols!(checking_theory, req)
    end

    # Verify every dependency in the descriptor manifest resolves to the exact same declaration in both theories
    for dep_id in descriptor.dependencies
        origin_decl = lookup(origin_theory, dep_id)
        origin_decl === nothing && throw(UnknownDeclarationReferenceError(dep_id))
        checking_decl = lookup(checking_theory, dep_id)
        checking_decl === nothing && throw(UnknownDeclarationReferenceError(dep_id))
        declaration_ref(origin_decl) == declaration_ref(checking_decl) &&
            origin_decl == checking_decl ||
            throw(ArgumentError("RIF dependency '$dep_id' identity mismatch between origin and checking theories"))
    end
    return origin_idx
end

"""Non-core ephemeral support view for a range-independent set-valued family `A(i)`
over index carrier `I` with common element support carrier `U`.

Supports cross-snapshot consumption (`origin_theory` ancestor of `checking_theory`)
without mutating `descriptor.parent_digest`.
"""
struct _CertifiedFamilySupport
    descriptor::_RangeIndependentFamilyDescriptor
    origin_theory::TheorySnapshot
    checking_theory::TheorySnapshot
    index_domain::FormalTerm
    support_carrier::FormalTerm
    element_kind::FormalKind
    index_guard_formula::Union{Nothing,FormalFormula} # canonical under BV0: index_kind
    coverage_target::ForAllInFormula
    coverage_evidence::Union{Theorem,CheckedProofArtifact}
    provenance::_SupportEvidenceProvenance
    view_digest::SemanticDigest

    function _CertifiedFamilySupport(descriptor::_RangeIndependentFamilyDescriptor,
            origin_theory::TheorySnapshot, checking_theory::TheorySnapshot,
            index_domain::FormalTerm, support_carrier::FormalTerm,
            element_kind::FormalKind,
            index_guard_formula::Union{Nothing,FormalFormula},
            coverage_target::ForAllInFormula,
            coverage_evidence::Union{Theorem,CheckedProofArtifact},
            provenance::_SupportEvidenceProvenance, seal::_CertifiedSupportSeal)
        seal === _CERTIFIED_SUPPORT_SEAL || throw(ArgumentError("invalid support seal"))
        guard_hex = index_guard_formula === nothing ? "none" :
            semantic_digest(index_guard_formula).hex
        vdigest = _hash_fields(_FAMILY_SUPPORT_VIEW_DIGEST_DOMAIN,
            checking_theory.profile.digest.hex,
            origin_theory.digest.hex,
            checking_theory.digest.hex,
            _rif_descriptor_digest(descriptor).hex,
            semantic_digest(support_carrier).hex,
            string(element_kind),
            guard_hex,
            semantic_digest(coverage_target).hex,
            provenance.proof_digest.hex)
        return new(descriptor, origin_theory, checking_theory, index_domain,
            support_carrier, element_kind, index_guard_formula, coverage_target,
            coverage_evidence, provenance, vdigest)
    end
end

"""Certify a `_RangeIndependentFamilyDescriptor` (created in `origin_theory`)
with common element support `support_carrier` in `checking_theory`."""
function _certify_family_support(origin_theory::TheorySnapshot,
        checking_theory::TheorySnapshot,
        descriptor::_RangeIndependentFamilyDescriptor,
        rif_state::_RIFValidationState,
        support_carrier::FormalTerm,
        element_kind::FormalKind,
        coverage_evidence;
        index_guard::Union{Nothing,Function}=nothing)
    # 1. Verify origin_theory is an exact ancestor of checking_theory
    _is_theory_ancestor(origin_theory, checking_theory) || throw(ArgumentError(
        "RIF origin theory is not an ancestor of checking theory"))
    # 2. Validate descriptor in its original T0 (never mutate parent_digest)
    descriptor.parent_digest == origin_theory.digest || throw(ArgumentError(
        "RIF descriptor parent_digest does not match origin_theory"))
    descriptor.foundation_digest == origin_theory.profile.digest || throw(ArgumentError(
        "RIF descriptor foundation_digest does not match origin_theory"))
    _validate_rif_descriptor(descriptor, rif_state)
    # 3. Resolve index carrier and all descriptor dependencies in origin_theory and checking_theory
    index_entry = _validate_rif_descriptor_dependencies(origin_theory, checking_theory, descriptor)
    index_domain = formal_symbol(index_entry.declaration)
    # 4. Validate support carrier U in checking_theory
    _validate_support_carrier(checking_theory, support_carrier, element_kind)
    # 5. Canonicalize index_guard ONCE so coverage target and consumed guard bind identical IR
    guard_formula = _canonicalize_family_index_guard(index_domain,
        descriptor.index_kind, index_guard)
    target = _exact_family_coverage_target_from_guard(descriptor, index_domain,
        support_carrier, element_kind, guard_formula)
    prov = _validate_coverage_evidence(checking_theory, target,
        coverage_evidence, support_carrier)
    return _CertifiedFamilySupport(descriptor, origin_theory, checking_theory,
        index_domain, support_carrier, element_kind, guard_formula, target,
        coverage_evidence, prov, _CERTIFIED_SUPPORT_SEAL)
end

"""Re-validate family support view on consumption."""
function _consume_family_support(theory::TheorySnapshot,
        support::_CertifiedFamilySupport)
    support.checking_theory.digest == theory.digest || throw(ArgumentError(
        "stale or foreign family support view: checking theory digest mismatch"))
    support.checking_theory.profile.digest == theory.profile.digest ||
        throw(ArgumentError("family support view foundation mismatch"))
    _validate_support_carrier(theory, support.support_carrier, support.element_kind)
    _validate_coverage_evidence(theory, support.coverage_target,
        support.coverage_evidence, support.support_carrier)
    return support
end

"""Construct the indexed union membership predicate for `element`:
`exists i in I, Q(i) && (element in A(i))` (or `exists i in I, element in A(i)` when unguarded).

Contract:
- By default (`require_carrier_membership=false`), this returns the existential membership
  predicate without checking `element in U` in `context`; callers MUST only interpret it as
  certified bounded consumption over `U` when `element` is bound/known to lie in `U`.
- When `require_carrier_membership=true`, enforces that `membership_formula(element, U)`
  is present in `context` (the active formation context).
- In all cases, this expresses bounded membership semantics, NOT global set existence.
"""
function _supported_indexed_union_membership(theory::TheorySnapshot,
        support::_CertifiedFamilySupport, element::FormalTerm;
        name::Symbol=:i, context::FormationContext=FormationContext(),
        require_carrier_membership::Bool=false)
    _consume_family_support(theory, support)
    formal_kind(element) === support.element_kind || throw(ArgumentError(
        "element kind mismatch for indexed union membership"))
    if require_carrier_membership
        facts = element isa _SurfaceVariableTerm ? context.facts : _formation_facts(context)
        _has_formation_fact(facts, membership_formula(element, support.support_carrier)) ||
            throw(ArgumentError(
                "bounded indexed union membership requires element membership in support carrier in context"))
    end
    return exists_in(support.index_domain; name, kind=support.descriptor.index_kind,
            context) do i, ctx_i
        Ai = _rif_binder_elaborate(support.descriptor, i, ctx_i)
        mem = membership_formula(element, Ai)
        if support.index_guard_formula === nothing
            return mem
        else
            qi = substitute_bound(support.index_guard_formula, i; index=0)
            return AndFormula(qi, mem)
        end
    end
end

"""Restrict a certified family support view with an additional index predicate `R(i)`,
preserving the original guard `Q(i)` as `Q(i) && R(i)` and requiring exact coverage
evidence for the restricted target."""
function _restrict_family_support(origin_theory::TheorySnapshot,
        checking_theory::TheorySnapshot,
        support::_CertifiedFamilySupport,
        rif_state::_RIFValidationState,
        extra_guard::Function,
        restricted_coverage_evidence)
    combined_guard = if support.index_guard_formula === nothing
        extra_guard
    else
        (i, ctx_i) -> begin
            qi = substitute_bound(support.index_guard_formula, i; index=0)
            ri = applicable(extra_guard, i, ctx_i) ? extra_guard(i, ctx_i) : extra_guard(i)
            AndFormula(qi, ri)
        end
    end
    return _certify_family_support(origin_theory, checking_theory,
        support.descriptor, rif_state, support.support_carrier,
        support.element_kind, restricted_coverage_evidence;
        index_guard=combined_guard)
end

# ---------------------------------------------------------------------------
# S4: Non-Authoritative Internal Replay Recipe
# ---------------------------------------------------------------------------

"""Non-authoritative internal replay recipe for certified semantic support.
Replaying this recipe NEVER grants authority; it re-validates carrier admission,
coverage evidence, exact coverage target, and regenerates canonical guarded IR.
"""
struct _SupportReplayRecipe
    schema::String
    version::UInt8
    semantic_set::FormalTerm
    support_carrier::FormalTerm
    element_kind::FormalKind
    guard_kind::Symbol
    universal::Bool
    checking_theory_digest::SemanticDigest
    foundation_digest::SemanticDigest
    coverage_ref::DeclarationRef
    expected_guarded_digest::SemanticDigest
end

function _make_support_replay_recipe(support::_CertifiedSemanticSupport,
        guarded_formula::FormalFormula, universal::Bool)
    support.provenance.evidence_kind === :theorem &&
        support.provenance.evidence_ref !== nothing ||
        throw(ArgumentError("replay recipe requires an admitted coverage theorem"))
    return _SupportReplayRecipe(
        _SUPPORT_REPLAY_SCHEMA,
        _SUPPORT_REPLAY_VERSION,
        support.semantic_set,
        support.support_carrier,
        support.element_kind,
        support.guard_kind,
        universal,
        support.checking_theory_digest,
        support.foundation_digest,
        support.provenance.evidence_ref,
        semantic_digest(guarded_formula))
end

function _replay_support_recipe(theory::TheorySnapshot,
        recipe::_SupportReplayRecipe, body_builder::Function;
        name::Symbol=:x, context::FormationContext=FormationContext())
    recipe.schema == _SUPPORT_REPLAY_SCHEMA || throw(PortableArtifactParseError(
        "unknown support replay recipe schema"))
    recipe.version == _SUPPORT_REPLAY_VERSION || throw(PortableArtifactVersionError(
        Int(recipe.version)))
    recipe.foundation_digest == theory.profile.digest || throw(ReplayVerificationError(
        "support replay foundation mismatch"))
    recipe.checking_theory_digest == theory.digest || throw(ReplayVerificationError(
        "support replay checking theory digest mismatch"))
    entry = _entry_for(theory, recipe.coverage_ref)
    entry.declaration isa Theorem || throw(ReplayVerificationError(
        "support replay coverage reference is not an admitted Theorem"))
    # Re-certify from scratch (never trust recipe fields as authority)
    support = _certify_semantic_support(theory, recipe.semantic_set,
        recipe.support_carrier, recipe.element_kind, entry.declaration;
        guard_kind=recipe.guard_kind)
    regenerated = recipe.universal ?
        _supported_forall(body_builder, theory, support; name, context) :
        _supported_exists(body_builder, theory, support; name, context)
    semantic_digest(regenerated) == recipe.expected_guarded_digest ||
        throw(DigestMismatchError("replayed guarded IR digest mismatch"))
    return (support=support, guarded_formula=regenerated)
end
