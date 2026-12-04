# Campaign 3B1-F: Minimal Experimental SetTheory Foundation Provider (Route B).
# Internal only (not exported; no public API, proof kernel, binder, or formal
# TheoryBundle wire schema change).
#
# Architectural responsibility split (HYBRID_RESPONSIBILITY):
# - SetSemantics.jl owns: Formal IR, unmodified proof kernel, TheorySnapshot,
#   provenance (`explain`), fail-closed P-axis carrier-origin protocol, and
#   S-axis certified support.
# - SetTheory provider (this module/layer) owns: explicit opted-in foundation
#   capability governance, reviewed equality interpretation contracts, closed
#   construction schemas (FunctionalReplacement, ExactUnion, Extensionality,
#   FunctionalFamilySupport), and conservative definitional extension helpers.
#
# Non-goals / explicitly excluded from this foundation:
# - Choice, Excluded Middle, universal SetKind carrier, unrestricted comprehension,
#   arbitrary global witness publication.

const _FOUNDATION_CAPABILITY_DOMAIN = "SetSemantics/SetTheory/FoundationCapability/v1"
const _FOUNDATION_CONSTRUCTION_DOMAIN = "SetSemantics/SetTheory/ConstructionCertificate/v1"
const _FOUNDATION_REPLAY_SCHEMA = "SetSemanticsFoundationReplayArtifact"
const _FOUNDATION_REPLAY_VERSION = 0x01

const _FOUNDATION_PROVIDER_ISSUER_ID = "settheory.constructive.provider"
const _FOUNDATION_PROVIDER_SCHEMA_FFS = "functional_family_support"
const _FOUNDATION_PROVIDER_SCHEMA_REPL = "functional_replacement"
const _FOUNDATION_PROVIDER_SCHEMA_UNION = "exact_union"

const _EQ_FOUNDATION_EXTENSIONAL = _RIFEqualityInterpretationID("eq.foundation.extensional.v1")
const _EQ_CONTEXTUAL_BRIDGED = _RIFEqualityInterpretationID("eq.contextual.bridged.v1")

# ---------------------------------------------------------------------------
# F2.1: Explicit Foundation Capability Governance
# ---------------------------------------------------------------------------

"""Explicitly opted-in, versioned, closed foundation capability specification."""
struct _FoundationCapabilitySpec
    foundation_digest::SemanticDigest
    foundation_name::String
    capability_id::String
    schema_version::Int
    construction_kind::Symbol
    contract_mode::Symbol
    axiom_rules::Tuple{Vararg{Symbol}}
    equality_interpretation::_RIFEqualityInterpretationID
    issuer_spec::_OriginIssuerSpec
    trust_profile_digest::SemanticDigest
    active::Bool
    digest::SemanticDigest

    function _FoundationCapabilitySpec(foundation_digest::SemanticDigest,
            foundation_name::AbstractString, capability_id::AbstractString,
            schema_version::Integer, construction_kind::Symbol,
            contract_mode::Symbol, axiom_rules::Tuple{Vararg{Symbol}},
            equality_interpretation::_RIFEqualityInterpretationID,
            issuer_spec::_OriginIssuerSpec, trust_profile_digest::SemanticDigest;
            active::Bool=true)
        fname = _validate_nonempty_utf8(foundation_name, "foundation name")
        cap = _validate_nonempty_utf8(capability_id, "capability id")
        ver = Int(schema_version)
        ver >= 1 || throw(ArgumentError("capability schema version must be >= 1"))
        construction_kind in _ALLOWED_FOUNDATION_CONSTRUCTION_KINDS ||
            throw(ArgumentError("unsupported construction kind: $construction_kind"))
        contract_mode in _ALLOWED_FOUNDATION_CONTRACT_MODES ||
            throw(ArgumentError("unsupported contract mode: $contract_mode"))
        isempty(axiom_rules) && throw(ArgumentError("axiom_rules cannot be empty"))
        for rule in axiom_rules
            rule in _ALLOWED_FOUNDATION_AXIOM_RULES ||
                throw(ArgumentError("disallowed foundation axiom rule: $rule"))
        end
        issuer_spec.foundation_digest == foundation_digest ||
            throw(ArgumentError("issuer spec foundation mismatch"))
        issuer_spec.version == ver ||
            throw(ArgumentError("issuer spec version mismatch"))
        d = _hash_fields(_FOUNDATION_CAPABILITY_DOMAIN,
            foundation_digest.hex, fname, cap, string(ver),
            string(construction_kind), string(contract_mode),
            join((string(r) for r in axiom_rules), ","),
            equality_interpretation.id,
            _issuer_spec_digest(issuer_spec).hex,
            trust_profile_digest.hex,
            active ? "1" : "0")
        return new(foundation_digest, fname, cap, ver, construction_kind,
            contract_mode, axiom_rules, equality_interpretation, issuer_spec,
            trust_profile_digest, active, d)
    end
end

"""Closed immutable registry of reviewed foundation capabilities."""
struct _FoundationCapabilityRegistry
    specs::Tuple{Vararg{_FoundationCapabilitySpec}}
    digest::SemanticDigest

    function _FoundationCapabilityRegistry(specs)
        list = _FoundationCapabilitySpec[s for s in specs]
        seen = Set{String}()
        for s in list
            s.capability_id in seen && throw(ArgumentError(
                "duplicate foundation capability id: $(s.capability_id)"))
            push!(seen, s.capability_id)
        end
        sort!(list; by=s -> (s.foundation_digest.hex, s.capability_id))
        io = IOBuffer()
        for s in list
            _write_string!(io, s.digest.hex)
        end
        return new(Tuple(list), _digest_bytes("SetSemantics/SetTheory/CapabilityRegistry/v1", take!(io)))
    end
end

function _lookup_foundation_capability(reg::_FoundationCapabilityRegistry,
        capability_id::AbstractString, foundation_digest::SemanticDigest)
    for spec in reg.specs
        if spec.capability_id == capability_id && spec.foundation_digest == foundation_digest
            return spec
        end
    end
    return nothing
end

"""Build the default minimal constructive SetTheory capability bundle and matching
P-axis `_ClosedIssuerRegistry` for `foundation_digest`."""
function _default_set_theory_provider(foundation_digest::SemanticDigest=_SEMANTIC_SET_CORE_DIGEST)
    trust_digest = _hash_fields("SetSemantics/SetTheory/TrustProfile/v1",
        foundation_digest.hex, "ConstructiveSetTheory.ReplacementUnion.v1")
    spec_ffs = _OriginIssuerSpec(foundation_digest, _FOUNDATION_PROVIDER_ISSUER_ID,
        _FOUNDATION_PROVIDER_SCHEMA_FFS, 1)
    spec_repl = _OriginIssuerSpec(foundation_digest, _FOUNDATION_PROVIDER_ISSUER_ID,
        _FOUNDATION_PROVIDER_SCHEMA_REPL, 1)
    spec_union = _OriginIssuerSpec(foundation_digest, _FOUNDATION_PROVIDER_ISSUER_ID,
        _FOUNDATION_PROVIDER_SCHEMA_UNION, 1)

    cap_ffs = _FoundationCapabilitySpec(
        foundation_digest,
        "ConstructiveSetTheory.ReplacementUnion.v1",
        "settheory.functional_family_support.v1",
        1,
        :FunctionalFamilySupport,
        :EXACT_UNION,
        (:FunctionalReplacement, :ExactUnion, :Extensionality),
        _EQ_FOUNDATION_EXTENSIONAL,
        spec_ffs,
        trust_digest)
    cap_ffs_bridged = _FoundationCapabilitySpec(
        foundation_digest,
        "ConstructiveSetTheory.ReplacementUnion.v1",
        "settheory.functional_family_support.bridged.v1",
        1,
        :FunctionalFamilySupport,
        :EXACT_UNION,
        (:FunctionalReplacement, :ExactUnion, :Extensionality),
        _EQ_CONTEXTUAL_BRIDGED,
        _OriginIssuerSpec(foundation_digest, _FOUNDATION_PROVIDER_ISSUER_ID,
            "functional_family_support_bridged", 1),
        trust_digest)
    cap_repl = _FoundationCapabilitySpec(
        foundation_digest,
        "ConstructiveSetTheory.ReplacementUnion.v1",
        "settheory.functional_replacement.v1",
        1,
        :FunctionalReplacement,
        :EXACT_IMAGE,
        (:FunctionalReplacement, :Extensionality),
        _EQ_FOUNDATION_EXTENSIONAL,
        spec_repl,
        trust_digest)
    cap_union = _FoundationCapabilitySpec(
        foundation_digest,
        "ConstructiveSetTheory.ReplacementUnion.v1",
        "settheory.exact_union.v1",
        1,
        :ExactUnion,
        :EXACT_UNION,
        (:ExactUnion, :Extensionality),
        _EQ_FOUNDATION_EXTENSIONAL,
        spec_union,
        trust_digest)

    cap_registry = _FoundationCapabilityRegistry((cap_ffs, cap_ffs_bridged, cap_repl, cap_union))
    issuer_registry = _ClosedIssuerRegistry((
        _RegisteredIssuerEntry(cap_ffs.issuer_spec, cap_ffs.capability_id, "1.0.0",
            trust_digest, _rif_payload_verifier),
        _RegisteredIssuerEntry(cap_ffs_bridged.issuer_spec, cap_ffs_bridged.capability_id, "1.0.0",
            trust_digest, _rif_payload_verifier),
        _RegisteredIssuerEntry(cap_repl.issuer_spec, cap_repl.capability_id, "1.0.0",
            trust_digest, _rif_payload_verifier),
        _RegisteredIssuerEntry(cap_union.issuer_spec, cap_union.capability_id, "1.0.0",
            trust_digest, _rif_payload_verifier),
    ))
    return (capabilities=cap_registry, issuers=issuer_registry)
end

# ---------------------------------------------------------------------------
# F1/F2.2: Equality Interpretation & Family Qualification
# ---------------------------------------------------------------------------

"""Qualification record for a `_RangeIndependentFamilyDescriptor` in `T0`."""
struct _QualifiedFamilyRecord
    family_class::Symbol # :constant_set_family, :map_backed_family, :guarded_or_parameterized_family, :nested_carrier_family
    index_ref::DeclarationRef
    index_term::DeclaredConstantTerm
    index_kind::FormalKind
    equality_interpretation::_RIFEqualityInterpretationID
    respectfulness_basis::Symbol # :structural_constant, :admitted_map_obligation, :explicit_premise
    premise_refs::Tuple{Vararg{DeclarationRef}}
    premise_assumptions::Tuple{Vararg{AdmissionAssumptionRef}}
    guard::Union{Nothing,FormalFormula}
    presupposes_target_carrier::Bool
end

function _bv0_free_in(node::_FormalIRNode)
    for v in free_variables(node)
        if v isa Tuple && length(v) == 3 && v[1] === :bound && v[2] == 0
            return true
        end
    end
    return false
end

function _collect_entry_assumptions(theory::TheorySnapshot, ref::DeclarationRef)
    rep = explain(theory, _entry_for(theory, ref).declaration)
    return Tuple{Vararg{AdmissionAssumptionRef}}(rep.admission_assumptions)
end

"""Qualify a real `_RangeIndependentFamilyDescriptor` in `T0` for foundation construction.

Explicitly checks:
1. RIF is portable/closed (not session-local) and bound to `T0` and `T0.profile`.
2. Index carrier is an admitted set or constructed carrier in `T0` with matching `index_kind`.
3. All derived RIF dependencies exist in `T0`.
4. Equality interpretation matches the reviewed capability contract.
5. Functionality & respectfulness are justified (never assumed from equality ID alone!).
"""
function _qualify_rif_for_foundation(theory::TheorySnapshot,
        rif::_RangeIndependentFamilyDescriptor,
        expected_eq::_RIFEqualityInterpretationID;
        guard::Union{Nothing,FormalFormula}=nothing,
        respectfulness_premise::Union{Nothing,Theorem,Axiom}=nothing)
    _rif_session_local(rif) && throw(ArgumentError(
        "session-local RIF descriptor cannot enter foundation set construction"))
    rif.foundation_digest == theory.profile.digest || throw(ArgumentError(
        "RIF foundation digest mismatch"))
    rif.parent_digest == theory.digest || throw(ArgumentError(
        "RIF parent theory digest mismatch"))
    rif.equality_interpretation == expected_eq || throw(ArgumentError(
        "RIF equality interpretation does not match foundation capability contract"))

    # 1. Verify index carrier exists in T0 and is a legitimate set/constructed carrier
    idx_entry = _entry_for(theory, rif.index_carrier)
    idx_decl = idx_entry.declaration
    _is_set_declaration(idx_decl) || throw(ArgumentError(
        "RIF index carrier is not an admitted set or constructed carrier"))
    element_kind(idx_decl) === rif.index_kind || throw(ArgumentError(
        "RIF index kind does not match index carrier element kind"))

    # 2. Verify all derived dependencies exist in T0
    derived_ids = _rif_derived_dependencies(rif.body, rif.membership_requirements,
        rif.respectfulness_requirements, rif.index_carrier)
    dep_refs = DeclarationRef[]
    for id in derived_ids
        found = nothing
        for e in theory_entries(theory)
            if semantic_id(e.declaration) == id
                found = declaration_ref(e.declaration)
                break
            end
        end
        found === nothing && throw(ArgumentError(
            "RIF dependency $id is not admitted in parent theory T0"))
        push!(dep_refs, found)
    end

    # 3. Validate optional guard formula (must be portable, well-formed under BV0:index_kind)
    if guard !== nothing
        is_portable(guard) || throw(ArgumentError("guard formula must be portable"))
        _check_bound_kinds(guard, (rif.index_kind,))
        for gid in declaration_ids(guard)
            found = nothing
            for e in theory_entries(theory)
                if semantic_id(e.declaration) == gid
                    found = declaration_ref(e.declaration)
                    break
                end
            end
            found === nothing && throw(ArgumentError(
                "guard dependency $gid is not admitted in parent theory T0"))
            push!(dep_refs, found)
        end
    end

    # 4. Classify family and verify functionality / respectfulness
    assumptions = AdmissionAssumptionRef[]
    for ref in _canonical_refs(dep_refs)
        append!(assumptions, _collect_entry_assumptions(theory, ref))
    end

    family_class = :guarded_or_parameterized_family
    resp_basis = :explicit_premise
    presupposes_target = false

    if !_bv0_free_in(rif.body)
        # Constant set-valued family: trivially total & respectful without extra premise
        family_class = if rif.body isa DeclaredConstantTerm
            b_entry = _resolve_declared_term(theory, rif.body)
            b_entry.declaration isa _ConstructedCarrierDeclaration ?
                :nested_carrier_family : :constant_set_family
        else
            :constant_set_family
        end
        resp_basis = :structural_constant
    elseif rif.body isa MapApplicationTerm &&
            rif.body.argument isa BoundVariableTerm &&
            rif.body.argument.index == 0
        # Index-dependent map family X(BV0) where X : I -> Sets is admitted in T0
        map_sym = rif.body.map
        map_entry = nothing
        for e in theory_entries(theory)
            if semantic_id(e.declaration) == map_sym.semantic_id
                map_entry = e
                break
            end
        end
        map_entry === nothing && throw(ArgumentError(
            "map-backed family references unadmitted map $(map_sym.semantic_id)"))
        map_decl = map_entry.declaration
        map_decl isa MapDeclaration || throw(ArgumentError(
            "map-backed family symbol is not an admitted MapDeclaration"))
        map_sym.result_kind === SetKind || throw(ArgumentError(
            "map-backed family must be set-valued (SetKind result)"))
        _ir_equal(map_sym.source_set, formal_symbol(idx_decl)) || throw(ArgumentError(
            "map-backed family source does not match RIF index carrier"))
        _ir_equal(map_sym.actual_domain, formal_symbol(idx_decl)) || throw(ArgumentError(
            "map-backed family must be total on index carrier I"))
        family_class = :map_backed_family
        resp_basis = :admitted_map_obligation
        presupposes_target = true
        push!(dep_refs, declaration_ref(map_decl))
    else
        # General parameterized/guarded family requires an explicit respectfulness premise in T0
        respectfulness_premise === nothing && throw(ArgumentError(
            "non-constant, non-map family requires an explicit respectfulness premise (Theorem or Axiom) in T0"))
        prem_ref = declaration_ref(respectfulness_premise)
        prem_entry = _entry_for(theory, prem_ref)
        prem_entry.declaration == respectfulness_premise || throw(ArgumentError(
            "respectfulness premise does not match admitted declaration in T0"))
        push!(dep_refs, prem_ref)
        append!(assumptions, _collect_entry_assumptions(theory, prem_ref))
        family_class = :guarded_or_parameterized_family
        resp_basis = :explicit_premise
    end

    if respectfulness_premise !== nothing && resp_basis !== :explicit_premise
        prem_ref = declaration_ref(respectfulness_premise)
        _entry_for(theory, prem_ref)
        push!(dep_refs, prem_ref)
        append!(assumptions, _collect_entry_assumptions(theory, prem_ref))
    end

    canon_refs = _canonical_refs(dep_refs)
    canon_assumps = Tuple(sort!(unique!(assumptions);
        by=a -> (a.entry_digest.hex, a.label, a.digest.hex)))
    return _QualifiedFamilyRecord(
        family_class,
        rif.index_carrier,
        formal_symbol(idx_decl),
        rif.index_kind,
        rif.equality_interpretation,
        resp_basis,
        canon_refs,
        canon_assumps,
        guard,
        presupposes_target)
end

# ---------------------------------------------------------------------------
# F2.3: Sealed Foundation Construction Certificate & Existence Basis
# ---------------------------------------------------------------------------

struct _FoundationCertSeal end
const _FOUNDATION_CERT_SEAL = _FoundationCertSeal()

"""Sealed foundation construction certificate for Route A (Replacement + Union + Extensionality)."""
struct _FoundationConstructionCertificate
    capability::_FoundationCapabilitySpec
    parent_digest::SemanticDigest
    origin_descriptor::_CarrierOriginDescriptor
    origin_receipt::_OriginVerificationReceipt
    qualification::_QualifiedFamilyRecord
    existence_basis::_FoundationDerivedExistenceBasis
    digest::SemanticDigest

    function _FoundationConstructionCertificate(capability::_FoundationCapabilitySpec,
            parent_digest::SemanticDigest,
            origin_descriptor::_CarrierOriginDescriptor,
            origin_receipt::_OriginVerificationReceipt,
            qualification::_QualifiedFamilyRecord,
            existence_basis::_FoundationDerivedExistenceBasis,
            digest::SemanticDigest, seal::_FoundationCertSeal)
        seal === _FOUNDATION_CERT_SEAL || throw(ArgumentError("invalid foundation certificate seal"))
        return new(capability, parent_digest, origin_descriptor, origin_receipt,
            qualification, existence_basis, digest)
    end
end

"""Construct a reviewed foundation construction certificate and `_FoundationDerivedExistenceBasis`
for a qualified `_RangeIndependentFamilyDescriptor` in `T0`."""
function _certify_foundation_family_support(theory::TheorySnapshot,
        rif::_RangeIndependentFamilyDescriptor,
        cap_registry::_FoundationCapabilityRegistry,
        issuer_registry::_ClosedIssuerRegistry,
        capability_id::AbstractString,
        declaration_key::AbstractString;
        element_kind::FormalKind=ObjectKind,
        guard::Union{Nothing,FormalFormula}=nothing,
        respectfulness_premise::Union{Nothing,Theorem,Axiom}=nothing)
    cap = _lookup_foundation_capability(cap_registry, capability_id, theory.profile.digest)
    cap === nothing && throw(ArgumentError(
        "foundation capability $capability_id is not enabled for this foundation"))
    cap.active || throw(ArgumentError(
        "foundation capability $capability_id is inactive or revoked"))

    qual = _qualify_rif_for_foundation(theory, rif, cap.equality_interpretation;
        guard=guard, respectfulness_premise=respectfulness_premise)

    param = _rif_parameter_artifact(theory, rif, cap.issuer_spec.schema,
        cap.issuer_spec.version; issuer_refs=qual.premise_refs)
    orig_desc = _CarrierOriginDescriptor(
        theory.digest, theory.profile.digest, cap.issuer_spec,
        element_kind, cap.equality_interpretation, param, declaration_key;
        provenance=_FOUNDATION_CONSTRUCTED_CARRIER)
    receipt = _verify_carrier_origin(issuer_registry, orig_desc)
    origin_id = _structural_origin_id(orig_desc)

    cert_digest = _hash_fields(_FOUNDATION_CONSTRUCTION_DOMAIN,
        cap.digest.hex, theory.digest.hex, origin_id.hex, receipt.digest.hex,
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

    return _FoundationConstructionCertificate(
        cap, theory.digest, orig_desc, receipt, qual, basis, cert_digest,
        _FOUNDATION_CERT_SEAL)
end

# ---------------------------------------------------------------------------
# F3: Conservative Carrier Admission, Exact Membership Extension & S Support
# ---------------------------------------------------------------------------

"""Build the exact forward coverage formula for `rif` into admitted carrier `U`:
- Unguarded: `forall i in I, forall x in A(i), x in U`
- Guarded:   `forall i in I, Q(i) => (forall x in A(i), x in U)`
"""
function _exact_union_forward_formula(I::FormalTerm, index_kind::FormalKind,
        body::FormalTerm, U::FormalTerm, element_kind::FormalKind;
        guard::Union{Nothing,FormalFormula}=nothing)
    shifted_U = shift_bound_variables(U, 2)
    inner_cov = _make_forall_in(body, element_kind,
        MembershipFormula(BoundVariableTerm(0, element_kind), shifted_U))
    outer_body = guard === nothing ? inner_cov : ImpliesFormula(guard, inner_cov)
    return _make_forall_in(I, index_kind, outer_body)
end

"""Build the exact backward membership formula for `rif` from admitted carrier `U`:
- Unguarded: `forall x in U, exists i in I, x in A(i)`
- Guarded:   `forall x in U, exists i in I, Q(i) && x in A(i)`
"""
function _exact_union_backward_formula(I::FormalTerm, index_kind::FormalKind,
        body::FormalTerm, U::FormalTerm, element_kind::FormalKind;
        guard::Union{Nothing,FormalFormula}=nothing)
    # Under outer binder x : element_kind (BV0) and inner binder i : index_kind (BV0),
    # x is BV1, i is BV0. `body` and `guard` already use BV0 for i; shift any free >=1 by 1
    # (for closed RIF, body/guard only have BV0, so they stay BV0 under inner binder!).
    shifted_I = shift_bound_variables(I, 1)
    mem_atom = MembershipFormula(BoundVariableTerm(1, element_kind), body)
    exists_body = guard === nothing ? mem_atom : AndFormula(guard, mem_atom)
    inner_exists = _make_exists_in(shifted_I, index_kind, exists_body)
    return _make_forall_in(U, element_kind, inner_exists)
end

"""Full end-to-end F3 production pipeline:
1. Qualify `rif` and issue `_FoundationConstructionCertificate` + `_FoundationDerivedExistenceBasis`.
2. Admit fresh carrier `U` via P-axis `_admit_constructed_carrier` (`T0 -> T1`),
   preserving per-carrier setoid obligations (proven or assumed).
3. Introduce conservative exact-union bidirectional membership defining axioms (`T1 -> T2`):
   - `forward_axiom`:  `forall i in I, [Q(i) =>] forall x in A(i), x in U`
   - `backward_axiom`: `forall x in U, exists i in I, [Q(i) &&] x in A(i)`
4. Derive kernel-checked `coverage_theorem` (`T2 -> T3`) in the unmodified proof kernel.
5. For unguarded families, construct real S-axis `_CertifiedFamilySupport` view over `U`.
"""
function _admit_foundation_family_support(theory::TheorySnapshot,
        rif::_RangeIndependentFamilyDescriptor,
        cap_registry::_FoundationCapabilityRegistry,
        issuer_registry::_ClosedIssuerRegistry,
        capability_id::AbstractString,
        declaration_key::AbstractString;
        display_name::AbstractString=declaration_key,
        element_kind::FormalKind=ObjectKind,
        guard::Union{Nothing,FormalFormula}=nothing,
        respectfulness_premise::Union{Nothing,Theorem,Axiom}=nothing,
        obligations_fn=nothing)
    cert = _certify_foundation_family_support(theory, rif, cap_registry,
        issuer_registry, capability_id, declaration_key;
        element_kind=element_kind, guard=guard,
        respectfulness_premise=respectfulness_premise)

    cand_U = _constructed_carrier_candidate(theory, cert.origin_descriptor, display_name)
    obs_U = if obligations_fn === nothing
        Tuple(assume_obligation(theory, cand_U, label)
            for (label, _) in required_obligations(theory, cand_U))
    else
        obligations_fn(theory, cand_U)
    end

    # Stage 1: P-axis fail-closed carrier admission (T0 -> T1)
    t1, decl_U = _admit_constructed_carrier(
        theory, cert.origin_descriptor, cert.origin_receipt,
        cert.existence_basis, obs_U, issuer_registry;
        display_name=display_name)
    U_sym = formal_symbol(decl_U)
    I_sym = cert.qualification.index_term

    # Stage 2: Conservative exact-union bidirectional membership extension (T1 -> T2)
    fwd_formula = _exact_union_forward_formula(I_sym, rif.index_kind, rif.body,
        U_sym, element_kind; guard=guard)
    bwd_formula = _exact_union_backward_formula(I_sym, rif.index_kind, rif.body,
        U_sym, element_kind; guard=guard)
    t2a, fwd_ax = declare_axiom(t1, "$(declaration_key)_exact_union_fwd",
        "$(display_name)_ExactUnionForward", fwd_formula)
    t2, bwd_ax = declare_axiom(t2a, "$(declaration_key)_exact_union_bwd",
        "$(display_name)_ExactUnionBackward", bwd_formula)

    # Stage 3: Kernel-checked coverage theorem (T2 -> T3) via unmodified proof kernel
    cov_cert = ProofCertificate((HypothesisNode(1),), 1)
    t3, cov_thm = prove_theorem(t2, "$(declaration_key)_coverage_thm",
        "$(display_name)_Coverage", fwd_formula,
        (TopLevelAxiomPremise(declaration_ref(fwd_ax)),), cov_cert)

    # Stage 4: S-axis certified family support (unguarded families)
    s_view = if guard === nothing
        rif_state = _RIFValidationState(
            theory.digest, theory.profile.digest, rif.index_carrier,
            (cert.capability.equality_interpretation.id,),
            rif.respectfulness_requirements)
        _certify_family_support(theory, t3, rif, rif_state,
            U_sym, element_kind, cov_thm)
    else
        nothing
    end

    return (
        theory=t3,
        carrier_theory=t1,
        carrier=decl_U,
        certificate=cert,
        forward_axiom=fwd_ax,
        backward_axiom=bwd_ax,
        coverage_theorem=cov_thm,
        family_support=s_view,
    )
end

# ---------------------------------------------------------------------------
# F3.2: Internal Replay Artifact (No TheoryBundle Tag 10 Change)
# ---------------------------------------------------------------------------

"""Internal replay artifact for foundation-constructed carriers (non-wire)."""
struct _FoundationReplayArtifact
    schema::String
    version::UInt8
    parent_digest::SemanticDigest
    foundation_digest::SemanticDigest
    capability_id::String
    declaration_key::String
    display_name::String
    element_kind::FormalKind
    encoded_rif::Vector{UInt8}
    encoded_origin_descriptor::Vector{UInt8}
    expected_carrier_digest::SemanticDigest
    expected_certificate_digest::SemanticDigest
end

function _export_foundation_replay_artifact(result, rif::_RangeIndependentFamilyDescriptor)
    cert = result.certificate::_FoundationConstructionCertificate
    return _FoundationReplayArtifact(
        _FOUNDATION_REPLAY_SCHEMA,
        _FOUNDATION_REPLAY_VERSION,
        cert.parent_digest,
        cert.capability.foundation_digest,
        cert.capability.capability_id,
        cert.origin_descriptor.declaration_key,
        display_name(result.carrier),
        element_kind(result.carrier),
        _encode_rif_descriptor(rif),
        _encode_carrier_origin_descriptor(cert.origin_descriptor),
        semantic_digest(result.carrier),
        cert.digest)
end

"""Defensively replay a `_FoundationReplayArtifact` from `parent_theory` `T0`.

Never trusts decoded bytes for authority: re-parses RIF and origin descriptor,
re-verifies capability, re-qualifies RIF in `T0`, re-issues existence basis,
re-admits carrier via P-axis, re-derives coverage in unmodified proof kernel,
and checks exact carrier and certificate digests.
"""
function _replay_foundation_family_support(parent_theory::TheorySnapshot,
        artifact::_FoundationReplayArtifact,
        cap_registry::_FoundationCapabilityRegistry,
        issuer_registry::_ClosedIssuerRegistry;
        guard::Union{Nothing,FormalFormula}=nothing,
        respectfulness_premise::Union{Nothing,Theorem,Axiom}=nothing,
        obligations_fn=nothing,
        limits::ReplayLimits=ReplayLimits())
    artifact.schema == _FOUNDATION_REPLAY_SCHEMA || throw(ArgumentError(
        "invalid foundation replay artifact schema"))
    artifact.version == _FOUNDATION_REPLAY_VERSION || throw(ArgumentError(
        "unsupported foundation replay artifact version"))
    artifact.parent_digest == parent_theory.digest || throw(ArgumentError(
        "foundation replay parent theory digest mismatch"))
    artifact.foundation_digest == parent_theory.profile.digest || throw(ArgumentError(
        "foundation replay foundation digest mismatch"))

    rif = _parse_rif_descriptor(artifact.encoded_rif; limits=limits)
    parsed_desc = _parse_carrier_origin_descriptor(artifact.encoded_origin_descriptor; limits=limits)

    replayed = _admit_foundation_family_support(parent_theory, rif,
        cap_registry, issuer_registry, artifact.capability_id, artifact.declaration_key;
        display_name=artifact.display_name, element_kind=artifact.element_kind,
        guard=guard, respectfulness_premise=respectfulness_premise,
        obligations_fn=obligations_fn)

    replayed.certificate.origin_descriptor == parsed_desc || throw(ArgumentError(
        "replayed origin descriptor does not match encoded descriptor"))
    semantic_digest(replayed.carrier) == artifact.expected_carrier_digest || throw(ArgumentError(
        "replayed carrier digest mismatch"))
    replayed.certificate.digest == artifact.expected_certificate_digest || throw(ArgumentError(
        "replayed foundation certificate digest mismatch"))
    return replayed
end
