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
#   BoundedSeparation, FunctionalFamilySupport), and conservative definitional
#   extension helpers.
#
# Non-goals / explicitly excluded from this foundation:
# - Choice, Excluded Middle, universal SetKind carrier, unrestricted comprehension,
#   arbitrary global witness publication.

const _FOUNDATION_CAPABILITY_DOMAIN = "SetSemantics/SetTheory/FoundationCapability/v1"
const _FOUNDATION_CONSTRUCTION_DOMAIN = "SetSemantics/SetTheory/ConstructionCertificate/v1"
const _FOUNDATION_CONSTRUCTION_PARAM_SCHEMA = "SetSemanticsFoundationConstructionParam"
const _FOUNDATION_CONSTRUCTION_PARAM_VERSION = 0x01
const _FOUNDATION_GUARD_DIGEST_DOMAIN = "SetSemantics/SetTheory/CanonicalGuard/v1"
const _FOUNDATION_REPLAY_SCHEMA = "SetSemanticsFoundationReplayArtifact"
const _FOUNDATION_REPLAY_VERSION = 0x02

const _FOUNDATION_PROVIDER_ISSUER_ID = "settheory.constructive.provider"
const _FOUNDATION_PROVIDER_SCHEMA_FFS = "functional_family_support"
const _FOUNDATION_PROVIDER_SCHEMA_FFS_BRIDGED = "functional_family_support_bridged"
const _FOUNDATION_PROVIDER_SCHEMA_FFS_GUARDED = "functional_family_support_guarded"
const _FOUNDATION_PROVIDER_SCHEMA_REPL = "functional_replacement"
const _FOUNDATION_PROVIDER_SCHEMA_UNION = "exact_union"

const _EQ_FOUNDATION_EXTENSIONAL = _RIFEqualityInterpretationID("eq.foundation.extensional.v1")
const _EQ_CONTEXTUAL_BRIDGED = _RIFEqualityInterpretationID("eq.contextual.bridged.v1")

struct _ReplayGuardUnspecified end
const _REPLAY_GUARD_UNSPECIFIED = _ReplayGuardUnspecified()

# ---------------------------------------------------------------------------
# F2.1: Explicit Foundation Capability Governance & Closed Contract Mapping
# ---------------------------------------------------------------------------

function _validate_capability_contract_correspondence(
        construction_kind::Symbol, contract_mode::Symbol,
        axiom_rules::Tuple{Vararg{Symbol}})
    if construction_kind === :FunctionalFamilySupport
        contract_mode === :EXACT_UNION || throw(ArgumentError(
            "FunctionalFamilySupport requires :EXACT_UNION contract mode; got $contract_mode"))
        for req in (:FunctionalReplacement, :ExactUnion, :Extensionality)
            req in axiom_rules || throw(ArgumentError(
                "FunctionalFamilySupport requires axiom rule $req"))
        end
    elseif construction_kind === :FunctionalReplacement
        contract_mode === :EXACT_IMAGE || throw(ArgumentError(
            "FunctionalReplacement requires :EXACT_IMAGE contract mode; got $contract_mode"))
        for req in (:FunctionalReplacement, :Extensionality)
            req in axiom_rules || throw(ArgumentError(
                "FunctionalReplacement requires axiom rule $req"))
        end
    elseif construction_kind === :ExactUnion
        contract_mode === :EXACT_UNION || throw(ArgumentError(
            "ExactUnion requires :EXACT_UNION contract mode; got $contract_mode"))
        for req in (:ExactUnion, :Extensionality)
            req in axiom_rules || throw(ArgumentError(
                "ExactUnion requires axiom rule $req"))
        end
    elseif construction_kind === :BoundedSeparation
        contract_mode === :EXACT_SEPARATION || throw(ArgumentError(
            "BoundedSeparation requires :EXACT_SEPARATION contract mode; got $contract_mode"))
        for req in (:BoundedSeparation, :Extensionality)
            req in axiom_rules || throw(ArgumentError(
                "BoundedSeparation requires axiom rule $req"))
        end
    elseif construction_kind === :CartesianProduct
        contract_mode === :EXACT_PRODUCT || throw(ArgumentError(
            "CartesianProduct requires :EXACT_PRODUCT contract mode; got $contract_mode"))
        for req in (:Pairing, :ExactUnion, :BoundedSeparation, :Extensionality)
            req in axiom_rules || throw(ArgumentError(
                "CartesianProduct requires axiom rule $req"))
        end
    elseif construction_kind === :FunctionalRelationMap
        contract_mode === :STRICT_UNIQUE_EXISTENCE || throw(ArgumentError(
            "FunctionalRelationMap requires :STRICT_UNIQUE_EXISTENCE contract mode; got $contract_mode"))
        for req in (:Pairing, :ExactUnion, :BoundedSeparation, :Extensionality, :UniqueChoice)
            req in axiom_rules || throw(ArgumentError(
                "FunctionalRelationMap requires axiom rule $req"))
        end
    elseif construction_kind === :QuotientCarrier
        contract_mode === :STRICT_UNIQUE_EXISTENCE || throw(ArgumentError(
            "QuotientCarrier requires :STRICT_UNIQUE_EXISTENCE contract mode; got $contract_mode"))
        for req in (:BoundedSeparation, :ParameterizedSeparation, :FunctionalReplacement, :Extensionality)
            req in axiom_rules || throw(ArgumentError(
                "QuotientCarrier requires axiom rule $req"))
        end
    else
        throw(ArgumentError("unsupported construction kind: $construction_kind"))
    end
    return nothing
end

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
        _validate_capability_contract_correspondence(construction_kind, contract_mode, axiom_rules)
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

# ---------------------------------------------------------------------------
# F-C01: Canonical Foundation Construction Parameter Encoding & Verification
# ---------------------------------------------------------------------------

function _encode_canonical_guard(guard::Union{Nothing,FormalFormula})
    guard === nothing && return UInt8[]
    is_portable(guard) || throw(ArgumentError("guard formula must be portable"))
    io = IOBuffer()
    _wformal(io, guard)
    return take!(io)
end

function _parse_canonical_guard(bytes::AbstractVector{UInt8};
        limits::ReplayLimits=ReplayLimits())
    isempty(bytes) && return nothing
    reader = _reader(bytes, limits)
    node = _rformal(reader)
    _rif_require_exhausted(reader)
    node isa FormalFormula || throw(PortableArtifactParseError("guard payload is not a FormalFormula"))
    return node
end

function _guard_canonical_digest(guard::Union{Nothing,FormalFormula})
    guard === nothing && return _hash_fields(_FOUNDATION_GUARD_DIGEST_DOMAIN, "NONE")
    return _digest_bytes(_FOUNDATION_GUARD_DIGEST_DOMAIN, _encode_canonical_guard(guard))
end

"""Build a canonical foundation construction `_OriginParameterArtifact` binding:
exact RIF, guard presence/absence, canonical guard IR, index_kind, element_kind,
construction_kind, contract_mode, and mathematical dependencies."""
function _foundation_construction_parameter_artifact(theory::TheorySnapshot,
        rif::_RangeIndependentFamilyDescriptor,
        guard::Union{Nothing,FormalFormula},
        element_kind::FormalKind,
        cap::_FoundationCapabilitySpec;
        issuer_refs::Tuple{Vararg{DeclarationRef}}=())
    _rif_session_local(rif) && throw(ArgumentError(
        "session-local RIF descriptor cannot enter foundation construction parameter"))
    rif.foundation_digest == theory.profile.digest || throw(ArgumentError(
        "RIF foundation does not match theory foundation"))
    rif.parent_digest == theory.digest || throw(ArgumentError(
        "RIF parent digest does not match theory digest"))

    derived_ids = Set{String}(_rif_derived_dependencies(rif.body, rif.membership_requirements,
        rif.respectfulness_requirements, rif.index_carrier))
    if guard !== nothing
        union!(derived_ids, declaration_ids(guard))
    end
    resolved = DeclarationRef[]
    for id in sort!(collect(derived_ids))
        found = nothing
        for entry in theory_entries(theory)
            if semantic_id(entry.declaration) == id
                found = declaration_ref(entry.declaration)
                break
            end
        end
        found === nothing && throw(ArgumentError(
            "construction dependency $id is not admitted in parent theory"))
        push!(resolved, found)
    end

    rif_bytes = _encode_rif_descriptor(rif)
    guard_bytes = _encode_canonical_guard(guard)
    io = IOBuffer()
    _wstr(io, _FOUNDATION_CONSTRUCTION_PARAM_SCHEMA)
    _wbyte(io, _FOUNDATION_CONSTRUCTION_PARAM_VERSION)
    _wu32(io, length(rif_bytes))
    write(io, rif_bytes)
    _wbyte(io, guard === nothing ? 0x00 : 0x01)
    _wu32(io, length(guard_bytes))
    write(io, guard_bytes)
    _wkind(io, rif.index_kind)
    _wkind(io, element_kind)
    _wstr(io, string(cap.construction_kind))
    _wstr(io, string(cap.contract_mode))
    return _OriginParameterArtifact(cap.issuer_spec.schema, cap.issuer_spec.version,
        take!(io), _canonical_refs(resolved), _canonical_refs(issuer_refs))
end

"""Reviewed deterministic verifier for foundation construction parameter payloads."""
function _foundation_construction_payload_verifier(descriptor::_CarrierOriginDescriptor)
    payload = _parameter_payload(descriptor.parameter)
    limits = ReplayLimits()
    reader = _reader(payload, limits)
    schema = try
        _rstr(reader)
    catch
        return (ok=false, extracted_refs=())
    end
    schema == _FOUNDATION_CONSTRUCTION_PARAM_SCHEMA || return (ok=false, extracted_refs=())
    version = try
        _rbyte(reader)
    catch
        return (ok=false, extracted_refs=())
    end
    version == _FOUNDATION_CONSTRUCTION_PARAM_VERSION || return (ok=false, extracted_refs=())

    rif_len = try
        _ru32(reader)
    catch
        return (ok=false, extracted_refs=())
    end
    length(reader.bytes) - reader.position + 1 >= rif_len || return (ok=false, extracted_refs=())
    rif_bytes = reader.bytes[reader.position:(reader.position + rif_len - 1)]
    reader.position += rif_len

    has_guard_byte = try
        _rbyte(reader)
    catch
        return (ok=false, extracted_refs=())
    end
    (has_guard_byte == 0x00 || has_guard_byte == 0x01) || return (ok=false, extracted_refs=())
    guard_len = try
        _ru32(reader)
    catch
        return (ok=false, extracted_refs=())
    end
    length(reader.bytes) - reader.position + 1 >= guard_len || return (ok=false, extracted_refs=())
    guard_bytes = reader.bytes[reader.position:(reader.position + guard_len - 1)]
    reader.position += guard_len
    if has_guard_byte == 0x00 && !isempty(guard_bytes)
        return (ok=false, extracted_refs=())
    end
    if has_guard_byte == 0x01 && isempty(guard_bytes)
        return (ok=false, extracted_refs=())
    end

    idx_kind = try
        _rkind(reader)
    catch
        return (ok=false, extracted_refs=())
    end
    el_kind = try
        _rkind(reader)
    catch
        return (ok=false, extracted_refs=())
    end
    ckind_str = try
        _rstr(reader)
    catch
        return (ok=false, extracted_refs=())
    end
    cmode_str = try
        _rstr(reader)
    catch
        return (ok=false, extracted_refs=())
    end
    reader.position == length(reader.bytes) + 1 || return (ok=false, extracted_refs=())

    rif = try
        _parse_rif_descriptor(rif_bytes; limits=limits)
    catch
        return (ok=false, extracted_refs=())
    end
    _rif_session_local(rif) && return (ok=false, extracted_refs=())
    rif.foundation_digest == descriptor.foundation_digest || return (ok=false, extracted_refs=())
    rif.parent_digest == descriptor.parent_digest || return (ok=false, extracted_refs=())
    rif.equality_interpretation == descriptor.equality_interpretation || return (ok=false, extracted_refs=())
    rif.index_kind === idx_kind || return (ok=false, extracted_refs=())
    el_kind === descriptor.element_kind || return (ok=false, extracted_refs=())
    Symbol(ckind_str) in _ALLOWED_FOUNDATION_CONSTRUCTION_KINDS || return (ok=false, extracted_refs=())
    Symbol(cmode_str) in _ALLOWED_FOUNDATION_CONTRACT_MODES || return (ok=false, extracted_refs=())

    derived_ids = Set{String}(_rif_derived_dependencies(rif.body, rif.membership_requirements,
        rif.respectfulness_requirements, rif.index_carrier))
    if has_guard_byte == 0x01
        guard = try
            _parse_canonical_guard(guard_bytes; limits=limits)
        catch
            return (ok=false, extracted_refs=())
        end
        guard === nothing && return (ok=false, extracted_refs=())
        is_portable(guard) || return (ok=false, extracted_refs=())
        try
            _check_bound_kinds(guard, (rif.index_kind,))
        catch
            return (ok=false, extracted_refs=())
        end
        union!(derived_ids, declaration_ids(guard))
    end

    core_id_map = Dict(ref.semantic_id => ref for ref in descriptor.parameter.core_refs)
    extracted = DeclarationRef[]
    for id in sort!(collect(derived_ids))
        haskey(core_id_map, id) || return (ok=false, extracted_refs=())
        push!(extracted, core_id_map[id])
    end
    return (ok=true, extracted_refs=Tuple(extracted))
end

# ---------------------------------------------------------------------------
# F-C04: Foundation-Derived Authority Revalidation Hook
# ---------------------------------------------------------------------------

function _revalidate_foundation_basis_capability(
        basis::_FoundationDerivedExistenceBasis,
        descriptor::_CarrierOriginDescriptor,
        entry::_RegisteredIssuerEntry,
        cap_registry::_FoundationCapabilityRegistry)
    cap = _lookup_foundation_capability(cap_registry, basis.capability_id,
        descriptor.foundation_digest)
    cap === nothing && throw(ArgumentError(
        "foundation capability $(basis.capability_id) is not registered for this foundation"))
    cap.active || throw(ArgumentError(
        "foundation capability $(basis.capability_id) is inactive or revoked"))
    cap.digest == basis.capability_digest || throw(ArgumentError(
        "foundation capability digest mismatch"))
    cap.issuer_spec == descriptor.issuer_spec || throw(ArgumentError(
        "foundation capability issuer spec does not match descriptor"))
    cap.issuer_spec == entry.spec || throw(ArgumentError(
        "foundation capability issuer spec does not match registered issuer"))
    cap.capability_id == entry.capability_id || throw(ArgumentError(
        "foundation capability id does not match registered issuer"))
    cap.trust_profile_digest == entry.trust_profile_digest || throw(ArgumentError(
        "foundation capability trust profile digest does not match registered issuer"))
    cap.construction_kind === basis.construction_kind || throw(ArgumentError(
        "foundation capability construction kind mismatch"))
    cap.contract_mode === basis.contract_mode || throw(ArgumentError(
        "foundation capability contract mode mismatch"))
    cap.axiom_rules == basis.axiom_rules || throw(ArgumentError(
        "foundation capability axiom rules mismatch"))
    cap.equality_interpretation == basis.equality_interpretation || throw(ArgumentError(
        "foundation capability equality interpretation mismatch"))
    return nothing
end

"""Build the default minimal constructive SetTheory capability bundle and matching
P-axis `_ClosedIssuerRegistry` for `foundation_digest`."""
function _default_set_theory_provider(foundation_digest::SemanticDigest=_SEMANTIC_SET_CORE_DIGEST)
    trust_digest = _hash_fields("SetSemantics/SetTheory/TrustProfile/v1",
        foundation_digest.hex, "ConstructiveSetTheory.ReplacementUnion.v1")
    spec_ffs = _OriginIssuerSpec(foundation_digest, _FOUNDATION_PROVIDER_ISSUER_ID,
        _FOUNDATION_PROVIDER_SCHEMA_FFS, 1)
    spec_ffs_bridged = _OriginIssuerSpec(foundation_digest, _FOUNDATION_PROVIDER_ISSUER_ID,
        _FOUNDATION_PROVIDER_SCHEMA_FFS_BRIDGED, 1)
    spec_ffs_guarded = _OriginIssuerSpec(foundation_digest, _FOUNDATION_PROVIDER_ISSUER_ID,
        _FOUNDATION_PROVIDER_SCHEMA_FFS_GUARDED, 1)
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
        spec_ffs_bridged,
        trust_digest)
    cap_ffs_guarded = _FoundationCapabilitySpec(
        foundation_digest,
        "ConstructiveSetTheory.ReplacementUnion.v1",
        "settheory.functional_family_support.guarded.v1",
        1,
        :FunctionalFamilySupport,
        :EXACT_UNION,
        (:BoundedSeparation, :FunctionalReplacement, :ExactUnion, :Extensionality),
        _EQ_FOUNDATION_EXTENSIONAL,
        spec_ffs_guarded,
        trust_digest)
    # Design-reserved standalone capabilities (inactive until standalone production entrypoints exist)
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
        trust_digest;
        active=false)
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
        trust_digest;
        active=false)

    cap_registry = _FoundationCapabilityRegistry((
        cap_ffs, cap_ffs_bridged, cap_ffs_guarded, cap_repl, cap_union))
    issuer_registry = _ClosedIssuerRegistry((
        _RegisteredIssuerEntry(cap_ffs.issuer_spec, cap_ffs.capability_id, "2.0.0",
            trust_digest, _foundation_construction_payload_verifier),
        _RegisteredIssuerEntry(cap_ffs_bridged.issuer_spec, cap_ffs_bridged.capability_id, "2.0.0",
            trust_digest, _foundation_construction_payload_verifier),
        _RegisteredIssuerEntry(cap_ffs_guarded.issuer_spec, cap_ffs_guarded.capability_id, "2.0.0",
            trust_digest, _foundation_construction_payload_verifier),
        _RegisteredIssuerEntry(cap_repl.issuer_spec, cap_repl.capability_id, "2.0.0",
            trust_digest, _foundation_construction_payload_verifier; active=false),
        _RegisteredIssuerEntry(cap_union.issuer_spec, cap_union.capability_id, "2.0.0",
            trust_digest, _foundation_construction_payload_verifier; active=false),
    ))
    return (capabilities=cap_registry, issuers=issuer_registry)
end

# ---------------------------------------------------------------------------
# F1/F2.2: Equality Interpretation & Family Qualification (F-C03)
# ---------------------------------------------------------------------------

"""Qualification record for a `_RangeIndependentFamilyDescriptor` in `T0`."""
struct _QualifiedFamilyRecord
    family_class::Symbol # :constant_set_family, :map_backed_family, :nested_carrier_family
    index_ref::DeclarationRef
    index_term::DeclaredConstantTerm
    index_kind::FormalKind
    equality_interpretation::_RIFEqualityInterpretationID
    respectfulness_basis::Symbol # :structural_constant, :admitted_map_obligation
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

function _check_only_bv0_free(node::_FormalIRNode, label::AbstractString)
    for v in free_variables(node)
        if v isa Tuple && length(v) == 3 && v[1] === :bound && v[2] == 0
            continue
        end
        throw(ArgumentError("$label contains unsupported free variable or parameter: $v"))
    end
    return nothing
end

function _collect_entry_assumptions(theory::TheorySnapshot, ref::DeclarationRef)
    rep = explain(theory, _entry_for(theory, ref).declaration)
    return Tuple{Vararg{AdmissionAssumptionRef}}(rep.admission_assumptions)
end

"""Qualify a real `_RangeIndependentFamilyDescriptor` in `T0` for foundation construction.

Explicitly checks:
1. RIF is portable/closed (not session-local) and bound to `T0` and `T0.profile`.
2. Index carrier is an admitted set or constructed carrier in `T0` with matching `index_kind`.
3. All derived RIF dependencies exist in `T0`, and no free ParameterTerms or foreign variables appear.
4. Equality interpretation matches the reviewed capability contract.
5. Membership requirements are actually satisfied (never treated as unproven facts).
6. Functionality & respectfulness are genuinely justified:
   - Constant family: admitted set / constructed carrier constant in `T0`.
   - Map-backed family: admitted total `MapDeclaration` in `T0` with exact signature match.
   - General non-constant, non-map families: rejected cleanly until formal IR can express
     and verify exact foundation respectfulness statements.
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
    idx_sym = formal_symbol(idx_decl)

    # 2. Scope closure: only BV0 may be free in body (no free ParameterTerm or surface var)
    _check_only_bv0_free(rif.body, "RIF body")

    # 3. Verify membership requirements are actually satisfied (only trivial `BV0 in I` is automatic)
    trivial_idx_mem = membership_formula(BoundVariableTerm(0, rif.index_kind), idx_sym)
    for req in rif.membership_requirements
        _check_only_bv0_free(req, "RIF membership requirement")
        _ir_equal(req, trivial_idx_mem) || throw(ArgumentError(
            "unverified RIF membership requirement: $req"))
    end

    # 4. Verify all derived dependencies exist in T0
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

    # 5. Validate optional guard formula (must be portable, well-formed under BV0:index_kind, no free params)
    if guard !== nothing
        is_portable(guard) || throw(ArgumentError("guard formula must be portable"))
        _check_bound_kinds(guard, (rif.index_kind,))
        _check_only_bv0_free(guard, "guard formula")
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

    # 6. Classify family and verify real mathematical functionality / respectfulness
    family_class = :constant_set_family
    resp_basis = :structural_constant
    presupposes_target = false

    if !_bv0_free_in(rif.body)
        # Constant set-valued family: must be an admitted set or constructed carrier constant in T0
        rif.body isa DeclaredConstantTerm || throw(ArgumentError(
            "constant RIF family body must be an admitted set constant in T0 (unverified compound constant terms are rejected)"))
        b_entry = _resolve_declared_term(theory, rif.body)
        _is_set_declaration(b_entry.declaration) || throw(ArgumentError(
            "constant RIF family body does not resolve to an admitted set or constructed carrier"))
        family_class = b_entry.declaration isa _ConstructedCarrierDeclaration ?
            :nested_carrier_family : :constant_set_family
        resp_basis = :structural_constant
        push!(dep_refs, declaration_ref(b_entry.declaration))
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
        expected_map_sym = formal_symbol(theory, map_decl)
        map_sym == expected_map_sym || throw(ArgumentError(
            "map-backed family symbol signature does not match admitted MapDeclaration in T0"))
        map_sym.result_kind === SetKind || throw(ArgumentError(
            "map-backed family must be set-valued (SetKind result)"))
        _ir_equal(map_sym.source_set, idx_sym) || throw(ArgumentError(
            "map-backed family source does not match RIF index carrier"))
        _ir_equal(map_sym.actual_domain, idx_sym) || throw(ArgumentError(
            "map-backed family must be total on index carrier I"))
        _ir_equal(rif.body.qualification, trivial_idx_mem) || throw(ArgumentError(
            "map-backed family domain qualification formula must match BV0 in I"))
        family_class = :map_backed_family
        resp_basis = :admitted_map_obligation
        presupposes_target = true
        push!(dep_refs, declaration_ref(map_decl))
    else
        # General non-constant, non-map families cannot currently have their exact
        # foundation respectfulness statement verified in the formal IR; reject fail-closed.
        throw(ArgumentError(
            "general non-constant, non-map set-valued families are not yet supported: " *
            "arbitrary Theorem/Axiom premises cannot certify unverified foundation respectfulness"))
    end

    if respectfulness_premise !== nothing
        prem_ref = declaration_ref(respectfulness_premise)
        prem_entry = _entry_for(theory, prem_ref)
        prem_entry.declaration == respectfulness_premise || throw(ArgumentError(
            "respectfulness premise does not match admitted declaration in T0"))
        push!(dep_refs, prem_ref)
    end

    canon_refs = _canonical_refs(dep_refs)
    assumptions = AdmissionAssumptionRef[]
    for ref in canon_refs
        append!(assumptions, _collect_entry_assumptions(theory, ref))
    end
    canon_assumps = Tuple(sort!(unique!(assumptions);
        by=a -> (a.entry_digest.hex, a.label, a.digest.hex)))
    return _QualifiedFamilyRecord(
        family_class,
        rif.index_carrier,
        idx_sym,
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

"""Sealed foundation construction certificate for Route B (Replacement + Union + Extensionality [+ BoundedSeparation])."""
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

    # F-C02: Enforce closed capability-to-construction correspondence
    cap.construction_kind === :FunctionalFamilySupport || throw(ArgumentError(
        "capability $capability_id has construction_kind=$(cap.construction_kind), not :FunctionalFamilySupport"))
    cap.contract_mode === :EXACT_UNION || throw(ArgumentError(
        "FunctionalFamilySupport requires :EXACT_UNION contract mode; got $(cap.contract_mode)"))
    if guard !== nothing
        :BoundedSeparation in cap.axiom_rules || throw(ArgumentError(
            "guarded family construction requires :BoundedSeparation in capability axiom_rules"))
    end

    # F-C02 (7.4): Enforce capability-to-issuer trust binding
    issuer_entry = _lookup_issuer_entry(issuer_registry, cap.issuer_spec)
    issuer_entry === nothing && throw(ArgumentError(
        "foundation capability issuer spec is not registered in issuer registry"))
    issuer_entry.active || throw(ArgumentError(
        "foundation capability issuer entry is inactive or revoked"))
    issuer_entry.capability_id == cap.capability_id || throw(ArgumentError(
        "issuer registry capability_id does not match foundation capability"))
    issuer_entry.trust_profile_digest == cap.trust_profile_digest || throw(ArgumentError(
        "issuer registry trust_profile_digest does not match foundation capability"))
    issuer_entry.verifier === _foundation_construction_payload_verifier || throw(ArgumentError(
        "issuer registry verifier does not match reviewed foundation construction verifier"))

    qual = _qualify_rif_for_foundation(theory, rif, cap.equality_interpretation;
        guard=guard, respectfulness_premise=respectfulness_premise)

    # F-C01: Bind exact RIF, guard, kinds, and construction contract into parameter artifact
    param = _foundation_construction_parameter_artifact(theory, rif, guard,
        element_kind, cap; issuer_refs=qual.premise_refs)
    orig_desc = _CarrierOriginDescriptor(
        theory.digest, theory.profile.digest, cap.issuer_spec,
        element_kind, cap.equality_interpretation, param, declaration_key;
        provenance=_FOUNDATION_CONSTRUCTED_CARRIER)
    receipt = _verify_carrier_origin(issuer_registry, orig_desc)
    origin_id = _structural_origin_id(orig_desc)
    guard_digest = _guard_canonical_digest(guard)

    cert_digest = _hash_fields(_FOUNDATION_CONSTRUCTION_DOMAIN,
        cap.digest.hex, theory.digest.hex, origin_id.hex, receipt.digest.hex,
        guard_digest.hex,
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
    shifted_I = shift_bound_variables(I, 1)
    mem_atom = MembershipFormula(BoundVariableTerm(1, element_kind), body)
    exists_body = guard === nothing ? mem_atom : AndFormula(guard, mem_atom)
    inner_exists = _make_exists_in(shifted_I, index_kind, exists_body)
    return _make_forall_in(U, element_kind, inner_exists)
end

"""Full end-to-end F3 production pipeline (Route B reviewed definitional extension):
1. Qualify `rif` and issue `_FoundationConstructionCertificate` + `_FoundationDerivedExistenceBasis`.
2. Admit fresh carrier `U` via P-axis `_admit_constructed_carrier` (`T0 -> T1`) with
   explicit `cap_registry` revalidation, preserving per-carrier setoid obligations.
3. Introduce conservative exact-union bidirectional membership defining axioms (`T1 -> T2`):
   - `forward_axiom`:  `forall i in I, [Q(i) =>] forall x in A(i), x in U`
   - `backward_axiom`: `forall x in U, exists i in I, [Q(i) &&] x in A(i)`
   (Note: `coverage_theorem` is kernel-checked *under* `forward_axiom`, not an independent
   proof of unbounded set existence in the unmodified natural-deduction kernel.)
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

    # Stage 1: P-axis fail-closed carrier admission (T0 -> T1) with capability revalidation
    t1, decl_U = _admit_constructed_carrier(
        theory, cert.origin_descriptor, cert.origin_receipt,
        cert.existence_basis, obs_U, issuer_registry;
        display_name=display_name, cap_registry=cap_registry)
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

    # Stage 3: Kernel-checked coverage theorem (T2 -> T3) under forward_axiom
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

    # F-C05: Explicit provenance link between defining axioms and construction certificate
    ext_provenance = (
        certificate_digest=cert.digest,
        carrier_ref=declaration_ref(decl_U),
        forward_axiom_ref=declaration_ref(fwd_ax),
        backward_axiom_ref=declaration_ref(bwd_ax),
        contract_mode=cert.capability.contract_mode,
        axiom_rules=cert.capability.axiom_rules,
        conservative_extension_basis=:REVIEWED_ROUTE_B_DEFINITIONAL_EXTENSION,
    )

    return (
        theory=t3,
        carrier_theory=t1,
        carrier=decl_U,
        certificate=cert,
        forward_axiom=fwd_ax,
        backward_axiom=bwd_ax,
        coverage_theorem=cov_thm,
        family_support=s_view,
        defining_extension_provenance=ext_provenance,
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
    has_guard::Bool
    encoded_guard::Vector{UInt8}
    encoded_origin_descriptor::Vector{UInt8}
    expected_carrier_digest::SemanticDigest
    expected_certificate_digest::SemanticDigest
    expected_forward_digest::SemanticDigest
    expected_backward_digest::SemanticDigest
end

function _export_foundation_replay_artifact(result, rif::_RangeIndependentFamilyDescriptor)
    cert = result.certificate::_FoundationConstructionCertificate
    g = cert.qualification.guard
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
        g !== nothing,
        _encode_canonical_guard(g),
        _encode_carrier_origin_descriptor(cert.origin_descriptor),
        semantic_digest(result.carrier),
        cert.digest,
        semantic_digest(result.forward_axiom),
        semantic_digest(result.backward_axiom))
end

"""Defensively replay a `_FoundationReplayArtifact` from `parent_theory` `T0`.

Never trusts decoded bytes for authority: re-parses RIF, canonical guard, and origin
descriptor, rejects any caller-supplied guard that mismatches the artifact-bound guard,
re-verifies capability, re-qualifies RIF in `T0`, re-issues existence basis, re-admits
carrier via P-axis with capability revalidation, re-derives coverage in unmodified proof
kernel, and checks exact carrier, certificate, and defining axiom digests.
"""
function _replay_foundation_family_support(parent_theory::TheorySnapshot,
        artifact::_FoundationReplayArtifact,
        cap_registry::_FoundationCapabilityRegistry,
        issuer_registry::_ClosedIssuerRegistry;
        guard::Union{_ReplayGuardUnspecified,Nothing,FormalFormula}=_REPLAY_GUARD_UNSPECIFIED,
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

    if artifact.has_guard && isempty(artifact.encoded_guard)
        throw(ArgumentError("foundation replay artifact claims guard but encoded_guard is empty"))
    end
    if !artifact.has_guard && !isempty(artifact.encoded_guard)
        throw(ArgumentError("foundation replay artifact claims no guard but encoded_guard is non-empty"))
    end
    artifact_guard = artifact.has_guard ?
        _parse_canonical_guard(artifact.encoded_guard; limits=limits) : nothing

    effective_guard = if guard === _REPLAY_GUARD_UNSPECIFIED
        artifact_guard
    elseif guard === nothing
        artifact_guard === nothing || throw(ArgumentError(
            "replay guard mismatch: artifact is guarded, cannot replay as unguarded"))
        nothing
    else
        artifact_guard !== nothing || throw(ArgumentError(
            "replay guard mismatch: artifact is unguarded, cannot replay with guard"))
        _ir_equal(guard, artifact_guard) || throw(ArgumentError(
            "replay guard mismatch: caller-supplied guard does not match artifact-bound guard"))
        artifact_guard
    end

    replayed = _admit_foundation_family_support(parent_theory, rif,
        cap_registry, issuer_registry, artifact.capability_id, artifact.declaration_key;
        display_name=artifact.display_name, element_kind=artifact.element_kind,
        guard=effective_guard, respectfulness_premise=respectfulness_premise,
        obligations_fn=obligations_fn)

    replayed.certificate.origin_descriptor == parsed_desc || throw(ArgumentError(
        "replayed origin descriptor does not match encoded descriptor"))
    semantic_digest(replayed.carrier) == artifact.expected_carrier_digest || throw(ArgumentError(
        "replayed carrier digest mismatch"))
    replayed.certificate.digest == artifact.expected_certificate_digest || throw(ArgumentError(
        "replayed foundation certificate digest mismatch"))
    semantic_digest(replayed.forward_axiom) == artifact.expected_forward_digest || throw(ArgumentError(
        "replayed forward defining axiom digest mismatch"))
    semantic_digest(replayed.backward_axiom) == artifact.expected_backward_digest || throw(ArgumentError(
        "replayed backward defining axiom digest mismatch"))
    return replayed
end
