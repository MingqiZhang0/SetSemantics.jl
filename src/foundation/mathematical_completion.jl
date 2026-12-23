# Campaign 3B1-PC001 Mathematical Completion:
# - Exact Range Elaboration via Functional Replacement (eliminating pre-declared `Sets`)
# - Minimal Internal FoundationSetEqualityFormula Prototype & Global Membership Verification
# - Internal Replay for Exact Range Elaboration (Non-Wire; Tag 10 deferred)
#
# Internal only (not exported; no public API, proof kernel, binder, or formal
# TheoryBundle wire schema change).

const _SOURCE_SET_FAMILY_DOMAIN = "SetSemantics/SetTheory/SourceSetFamily/v1"
const _EXACT_RANGE_PARAM_SCHEMA = "SetSemanticsExactRangeParam"
const _EXACT_RANGE_PARAM_VERSION = 0x01
const _EXACT_RANGE_REPLAY_SCHEMA = "SetSemanticsExactRangeReplay"
const _EXACT_RANGE_REPLAY_VERSION = 0x01
const _FOUNDATION_SET_EQ_FORMULA_DOMAIN = "SetSemantics/SetTheory/FoundationSetEqualityFormula/v1"

# ---------------------------------------------------------------------------
# MC2: Source Set-Valued Family Parameter & Exact Range Elaboration
# ---------------------------------------------------------------------------

"""Abstract source set-valued family parameter `i in I |-> X_i` (no target carrier `Sets`).

Represents a mathematical family of sets indexed by an admitted set `I` with
explicit functionality contract (`:source_functional_assignment`) under a
reviewed foundation equality interpretation. Does NOT presuppose an ambient
target carrier `Sets` and does NOT wrap a Julia callback.
"""
struct _SourceSetFamilySpec
    parent_digest::SemanticDigest
    foundation_digest::SemanticDigest
    index_ref::DeclarationRef
    index_kind::FormalKind
    family_key::String
    display_name::String
    functionality_basis::Symbol
    equality_interpretation::_RIFEqualityInterpretationID
    digest::SemanticDigest

    function _SourceSetFamilySpec(
            parent_digest::SemanticDigest,
            foundation_digest::SemanticDigest,
            index_ref::DeclarationRef,
            index_kind::FormalKind,
            family_key::AbstractString;
            display_name::AbstractString=family_key,
            functionality_basis::Symbol=:source_functional_assignment,
            equality_interpretation::_RIFEqualityInterpretationID=_EQ_FOUNDATION_EXTENSIONAL)
        fk = _validate_nonempty_utf8(family_key, "source family key")
        dn = _validate_nonempty_utf8(display_name, "source family display name")
        index_kind !== FormulaKind || throw(ArgumentError(
            "source set-valued family index_kind cannot be FormulaKind"))
        functionality_basis === :source_functional_assignment || throw(ArgumentError(
            "unsupported source set-valued family functionality_basis: $functionality_basis"))
        equality_interpretation == _EQ_FOUNDATION_EXTENSIONAL || throw(ArgumentError(
            "exact range elaboration requires foundation extensional equality interpretation"))
        d = _hash_fields(_SOURCE_SET_FAMILY_DOMAIN,
            parent_digest.hex,
            foundation_digest.hex,
            index_ref.semantic_id,
            index_ref.digest.hex,
            string(index_kind),
            fk,
            string(functionality_basis),
            equality_interpretation.id)
        return new(parent_digest, foundation_digest, index_ref, index_kind,
            fk, dn, functionality_basis, equality_interpretation, d)
    end
end

Base.:(==)(a::_SourceSetFamilySpec, b::_SourceSetFamilySpec) =
    a.parent_digest == b.parent_digest &&
    a.foundation_digest == b.foundation_digest &&
    a.index_ref == b.index_ref &&
    a.index_kind === b.index_kind &&
    a.family_key == b.family_key &&
    a.functionality_basis === b.functionality_basis &&
    a.equality_interpretation == b.equality_interpretation &&
    a.digest == b.digest

function _encode_exact_range_param(spec::_SourceSetFamilySpec)
    io = IOBuffer()
    _wstr(io, _EXACT_RANGE_PARAM_SCHEMA)
    _wbyte(io, _EXACT_RANGE_PARAM_VERSION)
    _wstr(io, spec.index_ref.semantic_id)
    _wstr(io, spec.index_ref.digest.hex)
    _wkind(io, spec.index_kind)
    _wstr(io, spec.family_key)
    _wstr(io, string(spec.functionality_basis))
    _wstr(io, spec.equality_interpretation.id)
    return take!(io)
end

function _exact_range_param_artifact(
        theory::TheorySnapshot,
        spec::_SourceSetFamilySpec,
        cap::_FoundationCapabilitySpec)
    spec.foundation_digest == theory.profile.digest || throw(ArgumentError(
        "source set family foundation digest mismatch"))
    spec.parent_digest == theory.digest || throw(ArgumentError(
        "source set family parent theory digest mismatch"))
    payload = _encode_exact_range_param(spec)
    deps = (spec.index_ref,)
    return _OriginParameterArtifact(cap.issuer_spec.schema, cap.issuer_spec.version,
        payload, deps, deps)
end

"""Reviewed deterministic payload verifier for exact range construction (`:FunctionalReplacement`)."""
function _exact_range_payload_verifier(descriptor::_CarrierOriginDescriptor)
    payload = _parameter_payload(descriptor.parameter)
    limits = ReplayLimits()
    reader = _reader(payload, limits)
    schema = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    schema == _EXACT_RANGE_PARAM_SCHEMA || return (ok=false, extracted_refs=())
    ver = try _rbyte(reader) catch; return (ok=false, extracted_refs=()) end
    ver == _EXACT_RANGE_PARAM_VERSION || return (ok=false, extracted_refs=())
    idx_id = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    idx_hex = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    idx_kind = try _rkind(reader) catch; return (ok=false, extracted_refs=()) end
    fam_key = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    func_str = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    eq_id = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    reader.position == length(reader.bytes) + 1 || return (ok=false, extracted_refs=())

    !isempty(fam_key) || return (ok=false, extracted_refs=())
    idx_kind !== FormulaKind || return (ok=false, extracted_refs=())
    descriptor.element_kind === SetKind || return (ok=false, extracted_refs=())
    Symbol(func_str) === :source_functional_assignment || return (ok=false, extracted_refs=())
    eq_id == descriptor.equality_interpretation.id || return (ok=false, extracted_refs=())

    core_id_map = Dict(ref.semantic_id => ref for ref in descriptor.parameter.core_refs)
    haskey(core_id_map, idx_id) && core_id_map[idx_id].digest.hex == idx_hex ||
        return (ok=false, extracted_refs=())
    return (ok=true, extracted_refs=(core_id_map[idx_id],))
end

"""Extend `_pc001_set_theory_provider` with an active `settheory.functional_replacement.v1`
capability (`:FunctionalReplacement`, `:EXACT_IMAGE`, `(:FunctionalReplacement, :Extensionality)`)
for exact range elaboration `R_X = { X_i : i in I }`."""
function _mc_set_theory_provider(foundation_digest::SemanticDigest=_SEMANTIC_SET_CORE_DIGEST)
    base = _pc001_set_theory_provider(foundation_digest)
    trust_digest = _hash_fields("SetSemantics/SetTheory/TrustProfile/v1",
        foundation_digest.hex, "ConstructiveSetTheory.ReplacementUnion.v1")
    spec_repl = _OriginIssuerSpec(foundation_digest, _FOUNDATION_PROVIDER_ISSUER_ID,
        _FOUNDATION_PROVIDER_SCHEMA_REPL, 1)
    cap_repl_active = _FoundationCapabilitySpec(
        foundation_digest,
        "ConstructiveSetTheory.ReplacementUnion.v1",
        "settheory.functional_replacement.v1",
        1,
        :FunctionalReplacement,
        :EXACT_IMAGE,
        (:FunctionalReplacement, :Extensionality),
        _EQ_FOUNDATION_EXTENSIONAL,
        spec_repl,
        trust_digest;
        active=true)
    # Replace the inactive design-reserved `settheory.functional_replacement.v1` with the active one
    other_caps = Tuple(s for s in base.capabilities.specs if s.capability_id != "settheory.functional_replacement.v1")
    other_issuers = Tuple(e for e in base.issuers.entries if e.capability_id != "settheory.functional_replacement.v1")
    cap_reg = _FoundationCapabilityRegistry((other_caps..., cap_repl_active))
    issuer_reg = _ClosedIssuerRegistry((
        other_issuers...,
        _RegisteredIssuerEntry(cap_repl_active.issuer_spec, cap_repl_active.capability_id,
            "2.0.0", trust_digest, _exact_range_payload_verifier; active=true),
    ))
    return (capabilities=cap_reg, issuers=issuer_reg)
end

"""Exact-image surjectivity defining formula for `R_X = { X_i : i in I }` and `X_tilde : I -> R_X`:
    forall Y in R_X, exists i in I, Y =_{R_X} X_tilde(i)
"""
function _exact_range_surjectivity_formula(
        I_sym::DeclaredConstantTerm, index_kind::FormalKind,
        RX_sym::DeclaredConstantTerm, X_tilde_sym::FormalMapSymbol)
    return forall_in(RX_sym; name=:Y, kind=SetKind) do Y, ctx_Y
        exists_in(I_sym; name=:i, kind=index_kind, context=ctx_Y) do i, ctx_Yi
            Xi = apply_term(X_tilde_sym, i; context=ctx_Yi)
            ctx_full = extend_formation_context(ctx_Yi, membership_formula(Xi, RX_sym))
            element_equality_formula(RX_sym, Y, Xi; formation_context=ctx_full)
        end
    end
end

"""Construct the exact range carrier `R_X = { X_i : i in I }` via Functional Replacement
and conservatively elaborate the bounded map `X_tilde : I -> R_X` with exact-image
surjectivity axiom (`T0 -> T3`), WITHOUT pre-declaring an ambient `Sets` carrier."""
function _admit_exact_range_elaboration(
        theory::TheorySnapshot,
        spec::_SourceSetFamilySpec,
        cap_registry::_FoundationCapabilityRegistry,
        issuer_registry::_ClosedIssuerRegistry,
        capability_id::AbstractString,
        range_key::AbstractString,
        map_key::AbstractString;
        range_name::AbstractString=range_key,
        map_name::AbstractString=spec.display_name,
        range_obligations_fn=nothing,
        map_obligations_fn=nothing)
    cap = _lookup_foundation_capability(cap_registry, capability_id, theory.profile.digest)
    cap === nothing && throw(ArgumentError(
        "foundation capability $capability_id is not enabled for this foundation"))
    cap.active || throw(ArgumentError(
        "foundation capability $capability_id is inactive or revoked"))
    cap.construction_kind === :FunctionalReplacement || throw(ArgumentError(
        "capability $capability_id has construction_kind=$(cap.construction_kind), not :FunctionalReplacement"))
    cap.contract_mode === :EXACT_IMAGE || throw(ArgumentError(
        "exact range elaboration requires :EXACT_IMAGE contract mode"))
    for req in (:FunctionalReplacement, :Extensionality)
        req in cap.axiom_rules || throw(ArgumentError(
            "exact range elaboration requires axiom rule $req"))
    end
    spec.equality_interpretation == cap.equality_interpretation || throw(ArgumentError(
        "source set family equality interpretation does not match capability"))

    issuer_entry = _lookup_issuer_entry(issuer_registry, cap.issuer_spec)
    issuer_entry === nothing && throw(ArgumentError(
        "capability issuer spec is not registered in issuer registry"))
    issuer_entry.active || throw(ArgumentError(
        "capability issuer entry is inactive or revoked"))
    issuer_entry.capability_id == cap.capability_id || throw(ArgumentError(
        "issuer registry capability_id mismatch"))
    issuer_entry.trust_profile_digest == cap.trust_profile_digest || throw(ArgumentError(
        "issuer registry trust_profile_digest mismatch"))
    issuer_entry.verifier === _exact_range_payload_verifier || throw(ArgumentError(
        "issuer registry verifier does not match exact range payload verifier"))

    spec.foundation_digest == theory.profile.digest || throw(ArgumentError(
        "source set family foundation digest mismatch"))
    spec.parent_digest == theory.digest || throw(ArgumentError(
        "source set family parent theory digest mismatch"))

    idx_entry = _entry_for(theory, spec.index_ref)
    idx_decl = idx_entry.declaration
    _is_set_declaration(idx_decl) || throw(ArgumentError(
        "source set family index carrier is not an admitted set or constructed carrier"))
    element_kind(idx_decl) === spec.index_kind || throw(ArgumentError(
        "source set family index_kind does not match index carrier element kind"))
    I_sym = formal_symbol(idx_decl)

    assumptions = _collect_entry_assumptions(theory, spec.index_ref)
    qual = _QualifiedFamilyRecord(
        :source_set_valued_family,
        spec.index_ref,
        I_sym,
        spec.index_kind,
        spec.equality_interpretation,
        spec.functionality_basis,
        (spec.index_ref,),
        assumptions,
        nothing,
        false) # presupposes_target_carrier = false!

    param = _exact_range_param_artifact(theory, spec, cap)
    orig_desc = _CarrierOriginDescriptor(
        theory.digest, theory.profile.digest, cap.issuer_spec,
        SetKind, cap.equality_interpretation, param, range_key;
        provenance=_FOUNDATION_CONSTRUCTED_CARRIER)
    receipt = _verify_carrier_origin(issuer_registry, orig_desc)
    origin_id = _structural_origin_id(orig_desc)

    cert_digest = _hash_fields(_FOUNDATION_CONSTRUCTION_DOMAIN,
        cap.digest.hex, theory.digest.hex, origin_id.hex, receipt.digest.hex,
        spec.digest.hex,
        string(qual.family_class), string(qual.respectfulness_basis),
        _refs_digest("SetSemantics/FoundationPremiseRefs/v1", qual.premise_refs).hex)
    basis_digest = _foundation_existence_basis_digest(
        origin_id, theory.profile.digest, theory.digest,
        cap.capability_id, cap.digest, cap.construction_kind, cap.contract_mode,
        cap.axiom_rules, cap.equality_interpretation,
        qual.premise_refs, qual.premise_assumptions, cert_digest)
    basis = _FoundationDerivedExistenceBasis(
        origin_id, theory.profile.digest, theory.digest,
        cap.capability_id, cap.digest, cap.construction_kind, cap.contract_mode,
        cap.axiom_rules, cap.equality_interpretation,
        qual.premise_refs, qual.premise_assumptions, cert_digest,
        basis_digest, _EXISTENCE_BASIS_SEAL)
    cert = _FoundationConstructionCertificate(
        cap, theory.digest, orig_desc, receipt, qual, basis, cert_digest,
        _FOUNDATION_CERT_SEAL)

    # Stage 1: Admit exact range carrier R_X (element_kind = SetKind) via P-axis (T0 -> T1)
    cand_RX = _constructed_carrier_candidate(theory, orig_desc, range_name)
    obs_RX = if range_obligations_fn === nothing
        Tuple(assume_obligation(theory, cand_RX, label)
            for (label, _) in required_obligations(theory, cand_RX))
    else
        range_obligations_fn(theory, cand_RX)
    end
    t1, decl_RX = _admit_constructed_carrier(
        theory, orig_desc, receipt, basis, obs_RX, issuer_registry;
        display_name=range_name, cap_registry=cap_registry)

    # Stage 2: Elaborate total bounded map X_tilde : I -> R_X (T1 -> T2)
    cand_X = map_candidate(t1, map_key, map_name, idx_decl, idx_decl, decl_RX)
    obs_X = if map_obligations_fn === nothing
        Tuple(assume_obligation(t1, cand_X, label)
            for (label, _) in required_obligations(t1, cand_X))
    else
        map_obligations_fn(t1, cand_X)
    end
    t2, decl_X_tilde = admit_mathematical(t1, cand_X, obs_X)

    # Stage 3: Conservative exact-image surjectivity defining axiom (T2 -> T3)
    RX_sym = formal_symbol(decl_RX)
    X_tilde_sym = formal_symbol(t2, decl_X_tilde)
    surj_formula = _exact_range_surjectivity_formula(I_sym, spec.index_kind, RX_sym, X_tilde_sym)
    t3, surj_ax = declare_axiom(t2, "$(range_key)_exact_image_surj",
        "$(range_name)_ExactImageSurjectivity", surj_formula)

    elab_provenance = (
        source_family_digest=spec.digest,
        certificate_digest=cert.digest,
        range_carrier_ref=declaration_ref(decl_RX),
        elaborated_map_ref=declaration_ref(decl_X_tilde),
        surjectivity_axiom_ref=declaration_ref(surj_ax),
        contract_mode=cap.contract_mode,
        axiom_rules=cap.axiom_rules,
        presupposes_target_carrier=false,
        conservative_extension_basis=:REVIEWED_ROUTE_B_EXACT_RANGE_ELABORATION,
    )

    return (
        theory=t3,
        carrier_theory=t1,
        range_carrier=decl_RX,
        elaborated_map=decl_X_tilde,
        surjectivity_axiom=surj_ax,
        source_spec=spec,
        certificate=cert,
        elaboration_provenance=elab_provenance,
    )
end

# ---------------------------------------------------------------------------
# MC4: Minimal Internal FoundationSetEqualityFormula Prototype & Verification
# ---------------------------------------------------------------------------

"""Minimal internal foundation set equality formula `left =_F right`.

- Explicitly distinct from contextual `ElementEqualityFormula` (`a =_C b`),
  structural identity (`DeclarationRef`), and Julia `==`.
- `portability` is `SessionLocal` (formal TheoryBundle Tag 10 codec is deferred).
- Forming this formula does NOT prove `left =_F right`! Proof/certification
  requires `_certify_foundation_set_equality` (or a future Owner-approved kernel
  extension).
"""
struct _FoundationSetEqualityFormula <: FormalFormula
    left::FormalTerm
    right::FormalTerm
    foundation_digest::SemanticDigest
    equality_interpretation::_RIFEqualityInterpretationID
    element_kind::FormalKind

    function _FoundationSetEqualityFormula(
            left::FormalTerm,
            right::FormalTerm,
            foundation_digest::SemanticDigest,
            equality_interpretation::_RIFEqualityInterpretationID,
            element_kind::FormalKind)
        _require_kind(left, SetKind, "foundation equality left set")
        _require_kind(right, SetKind, "foundation equality right set")
        element_kind !== FormulaKind || throw(ArgumentError(
            "foundation set equality element_kind cannot be FormulaKind"))
        equality_interpretation == _EQ_FOUNDATION_EXTENSIONAL || throw(ArgumentError(
            "foundation set equality requires foundation extensional equality interpretation"))
        return new(left, right, foundation_digest, equality_interpretation, element_kind)
    end
end

portability(::_FoundationSetEqualityFormula) = SessionLocal
is_portable(::_FoundationSetEqualityFormula) = false

function _ir_equal(a::_FoundationSetEqualityFormula, b::_FoundationSetEqualityFormula)
    return _ir_equal(a.left, b.left) &&
        _ir_equal(a.right, b.right) &&
        a.foundation_digest == b.foundation_digest &&
        a.equality_interpretation == b.equality_interpretation &&
        a.element_kind === b.element_kind
end

function free_variables(f::_FoundationSetEqualityFormula)
    return union(free_variables(f.left), free_variables(f.right))
end

function declaration_ids(f::_FoundationSetEqualityFormula)
    return union(declaration_ids(f.left), declaration_ids(f.right))
end

"""Verify that two admitted carriers in `theory` share a consistent global membership
interpretation under `expected_eq` (beyond merely sharing `element_kind`)."""
function _verify_global_membership_interpretation(
        theory::TheorySnapshot,
        left_decl::AbstractDeclaration,
        right_decl::AbstractDeclaration,
        expected_eq::_RIFEqualityInterpretationID)
    left_entry = _entry_for(theory, declaration_ref(left_decl))
    right_entry = _entry_for(theory, declaration_ref(right_decl))
    ld, rd = left_entry.declaration, right_entry.declaration
    _is_set_declaration(ld) || throw(ArgumentError("left carrier is not an admitted set or constructed carrier"))
    _is_set_declaration(rd) || throw(ArgumentError("right carrier is not an admitted set or constructed carrier"))
    el_kind = element_kind(ld)
    element_kind(rd) === el_kind || throw(ArgumentError(
        "carrier element kinds do not match: $el_kind vs $(element_kind(rd))"))
    _declaration_foundation(ld) == theory.profile.digest || throw(ArgumentError(
        "left carrier foundation does not match theory foundation"))
    _declaration_foundation(rd) == theory.profile.digest || throw(ArgumentError(
        "right carrier foundation does not match theory foundation"))
    # For constructed carriers, verify their equality interpretation matches `expected_eq`
    if ld isa _ConstructedCarrierDeclaration
        ld.equality_interpretation == expected_eq || throw(ArgumentError(
            "left constructed carrier equality interpretation $(ld.equality_interpretation.id) does not match $(expected_eq.id)"))
    end
    if rd isa _ConstructedCarrierDeclaration
        rd.equality_interpretation == expected_eq || throw(ArgumentError(
            "right constructed carrier equality interpretation $(rd.equality_interpretation.id) does not match $(expected_eq.id)"))
    end
    return (
        foundation_digest=theory.profile.digest,
        equality_interpretation=expected_eq,
        element_kind=el_kind,
        basis=:SAME_FOUNDATION_GLOBAL_MEMBERSHIP_INTERPRETATION,
    )
end

"""Certify foundation set equality `A =_F B`, returning both the formed
`_FoundationSetEqualityFormula` target and the sealed
`_FoundationExtensionalEqualityCertificate` (`authority_class === :FOUNDATION_CERTIFIED_EXTENSIONAL_EQUALITY`)."""
function _certify_foundation_set_equality(
        theory::TheorySnapshot,
        left_decl::AbstractDeclaration,
        right_decl::AbstractDeclaration,
        ab_thm::Theorem,
        ba_thm::Theorem,
        cap_registry::_FoundationCapabilityRegistry,
        capability_id::AbstractString)
    cap = _lookup_foundation_capability(cap_registry, capability_id, theory.profile.digest)
    cap === nothing && throw(ArgumentError(
        "foundation capability $capability_id is not registered for this foundation"))
    mem_interp = _verify_global_membership_interpretation(
        theory, left_decl, right_decl, cap.equality_interpretation)
    cert = _certify_foundation_extensional_equality(
        theory, left_decl, right_decl, ab_thm, ba_thm, cap_registry, capability_id)
    target = _FoundationSetEqualityFormula(
        formal_symbol(left_decl), formal_symbol(right_decl),
        theory.profile.digest, cap.equality_interpretation, mem_interp.element_kind)
    return (
        target=target,
        certificate=cert,
        authority_class=cert.authority_class,
        membership_interpretation=mem_interp,
    )
end

# ---------------------------------------------------------------------------
# MC6: End-to-End PC-001 Without Pre-Declared `Sets` (Exact Range Elaboration)
# ---------------------------------------------------------------------------

"""End-to-end PC-001 (`union_assoc`) starting from `(L, I, R_J, idx_bwd_ax)` and
a raw `_SourceSetFamilySpec` for `X` — with ZERO pre-declared `Sets` carrier."""
function _prove_pc001_union_assoc_range_elaborated(
        t0::TheorySnapshot,
        decl_L::AbstractDeclaration,
        decl_I::AbstractDeclaration,
        decl_RJ::RelationDeclaration,
        source_X::_SourceSetFamilySpec,
        idx_bwd_ax::Axiom,
        cap_registry::_FoundationCapabilityRegistry,
        issuer_registry::_ClosedIssuerRegistry;
        prefix::AbstractString="pc001_mc")
    # Stage 0: Exact Range Elaboration (T0 -> T_rx): R_X = { X_i : i in I }, X_tilde : I -> R_X
    res_rx = _admit_exact_range_elaboration(
        t0, source_X, cap_registry, issuer_registry,
        "settheory.functional_replacement.v1",
        "$(prefix)_RX", "$(prefix)_X_tilde";
        range_name="$(prefix)_R_X", map_name="$(prefix)_X_tilde")

    # Stages 1..5: Reuse existing PC-001 exact union + parameterized separation + KernelChecked inclusions
    res_pc = _prove_pc001_union_assoc(
        res_rx.theory, decl_L, decl_I, decl_RJ, res_rx.elaborated_map, idx_bwd_ax,
        cap_registry, issuer_registry; prefix=prefix)

    # Stage 6: Foundation Set Equality (formed _FoundationSetEqualityFormula + verified global membership)
    eq_res = _certify_foundation_set_equality(
        res_pc.theory, res_pc.left_union.carrier, res_pc.right_union.carrier,
        res_pc.ab_theorem, res_pc.ba_theorem,
        cap_registry, "settheory.parameterized_separation_union.v1")

    return (
        theory=res_pc.theory,
        range_elaboration=res_rx,
        left_union=res_pc.left_union,
        inner_family=res_pc.inner_family,
        right_union=res_pc.right_union,
        ab_theorem=res_pc.ab_theorem,
        ba_theorem=res_pc.ba_theorem,
        foundation_equality=eq_res,
    )
end

# ---------------------------------------------------------------------------
# MC10: Internal Replay Artifact for Exact Range Elaboration (Non-Wire)
# ---------------------------------------------------------------------------

struct _ExactRangeReplayArtifact
    schema::String
    version::UInt8
    parent_digest::SemanticDigest
    foundation_digest::SemanticDigest
    capability_id::String
    range_key::String
    range_name::String
    map_key::String
    map_name::String
    index_ref::DeclarationRef
    index_kind::FormalKind
    family_key::String
    family_display_name::String
    functionality_basis::Symbol
    equality_interpretation_id::String
    encoded_origin_descriptor::Vector{UInt8}
    expected_spec_digest::SemanticDigest
    expected_range_carrier_digest::SemanticDigest
    expected_map_digest::SemanticDigest
    expected_certificate_digest::SemanticDigest
    expected_surjectivity_digest::SemanticDigest
end

function _export_exact_range_replay_artifact(result)
    spec = result.source_spec::_SourceSetFamilySpec
    cert = result.certificate::_FoundationConstructionCertificate
    return _ExactRangeReplayArtifact(
        _EXACT_RANGE_REPLAY_SCHEMA,
        _EXACT_RANGE_REPLAY_VERSION,
        cert.parent_digest,
        cert.capability.foundation_digest,
        cert.capability.capability_id,
        cert.origin_descriptor.declaration_key,
        display_name(result.range_carrier),
        semantic_key(result.elaborated_map),
        display_name(result.elaborated_map),
        spec.index_ref,
        spec.index_kind,
        spec.family_key,
        spec.display_name,
        spec.functionality_basis,
        spec.equality_interpretation.id,
        _encode_carrier_origin_descriptor(cert.origin_descriptor),
        spec.digest,
        semantic_digest(result.range_carrier),
        semantic_digest(result.elaborated_map),
        cert.digest,
        semantic_digest(result.surjectivity_axiom))
end

function _replay_exact_range_elaboration(
        parent_theory::TheorySnapshot,
        artifact::_ExactRangeReplayArtifact,
        cap_registry::_FoundationCapabilityRegistry,
        issuer_registry::_ClosedIssuerRegistry;
        limits::ReplayLimits=ReplayLimits())
    artifact.schema == _EXACT_RANGE_REPLAY_SCHEMA || throw(ArgumentError(
        "invalid exact range replay artifact schema"))
    artifact.version == _EXACT_RANGE_REPLAY_VERSION || throw(ArgumentError(
        "unsupported exact range replay artifact version"))
    artifact.parent_digest == parent_theory.digest || throw(ArgumentError(
        "exact range replay parent theory digest mismatch"))
    artifact.foundation_digest == parent_theory.profile.digest || throw(ArgumentError(
        "exact range replay foundation digest mismatch"))

    parsed_desc = _parse_carrier_origin_descriptor(artifact.encoded_origin_descriptor; limits=limits)
    spec = _SourceSetFamilySpec(
        parent_theory.digest, parent_theory.profile.digest,
        artifact.index_ref, artifact.index_kind, artifact.family_key;
        display_name=artifact.family_display_name,
        functionality_basis=artifact.functionality_basis,
        equality_interpretation=_RIFEqualityInterpretationID(artifact.equality_interpretation_id))
    spec.digest == artifact.expected_spec_digest || throw(ArgumentError(
        "replayed source set family spec digest mismatch"))

    replayed = _admit_exact_range_elaboration(
        parent_theory, spec, cap_registry, issuer_registry,
        artifact.capability_id, artifact.range_key, artifact.map_key;
        range_name=artifact.range_name, map_name=artifact.map_name)

    replayed.certificate.origin_descriptor == parsed_desc || throw(ArgumentError(
        "replayed exact range origin descriptor mismatch"))
    semantic_digest(replayed.range_carrier) == artifact.expected_range_carrier_digest || throw(ArgumentError(
        "replayed exact range carrier digest mismatch"))
    semantic_digest(replayed.elaborated_map) == artifact.expected_map_digest || throw(ArgumentError(
        "replayed elaborated map digest mismatch"))
    replayed.certificate.digest == artifact.expected_certificate_digest || throw(ArgumentError(
        "replayed exact range certificate digest mismatch"))
    semantic_digest(replayed.surjectivity_axiom) == artifact.expected_surjectivity_digest || throw(ArgumentError(
        "replayed exact range surjectivity axiom digest mismatch"))
    return replayed
end
