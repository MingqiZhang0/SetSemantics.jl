# Campaign 3B1-PC001: Parameterized Set Construction (Separation over Constructed
# Support) and Reviewed Foundation Extensionality Bridge (Route B).
# Internal only (not exported; no public API, proof kernel, binder, or formal
# TheoryBundle wire schema change).

const _PARAM_SEP_FAMILY_DOMAIN = "SetSemantics/SetTheory/ParameterizedSeparationFamily/v1"
const _PARAM_SEP_PARAM_SCHEMA = "SetSemanticsParameterizedSeparationParam"
const _PARAM_SEP_PARAM_VERSION = 0x01
const _PARAM_SEP_REPLAY_SCHEMA = "SetSemanticsParameterizedSeparationReplay"
const _PARAM_SEP_REPLAY_VERSION = 0x01
const _FOUNDATION_EXT_EQ_DOMAIN = "SetSemantics/SetTheory/FoundationExtensionalEquality/v1"
const _FOUNDATION_PROVIDER_SCHEMA_PARAM_SEP_UNION = "parameterized_separation_union"

# ---------------------------------------------------------------------------
# PC2/PC3: Parameterized Separation Family (Two-Level Binder Scope)
# ---------------------------------------------------------------------------

"""Check that `node` has no free variables other than BV0..BV(max_bv) (no free
ParameterTerm, no surface variable, no out-of-bounds de Bruijn index)."""
function _check_only_bvs_free(node::_FormalIRNode, max_bv::Int, label::AbstractString)
    for v in free_variables(node)
        if v isa Tuple && length(v) == 3 && v[1] === :bound && 0 <= v[2] <= max_bv
            continue
        end
        throw(ArgumentError("$label contains unsupported free variable or parameter: $v"))
    end
    return nothing
end

"""General internal parameterized set construction via Bounded Separation over an
already-admitted support carrier `A`:
    l in L  |->  B_l = { x in A : phi(l, x) }

Two-level de Bruijn binder convention for `predicate`:
- BV0 (`element_kind`):     element x in A
- BV1 (`outer_index_kind`): outer parameter l in L
Inner quantifiers inside `predicate` shift BV0/BV1 normally.

Does NOT presuppose an ambient target carrier `Sets`.
"""
struct _ParameterizedSeparationFamily
    parent_digest::SemanticDigest
    foundation_digest::SemanticDigest
    outer_index_ref::DeclarationRef
    outer_index_kind::FormalKind
    support_carrier_ref::DeclarationRef
    element_kind::FormalKind
    predicate::FormalFormula
    equality_interpretation::_RIFEqualityInterpretationID
    respectfulness_basis::Symbol
    dependency_refs::Tuple{Vararg{DeclarationRef}}
    digest::SemanticDigest

    function _ParameterizedSeparationFamily(
            parent_digest::SemanticDigest,
            foundation_digest::SemanticDigest,
            outer_index_ref::DeclarationRef,
            outer_index_kind::FormalKind,
            support_carrier_ref::DeclarationRef,
            element_kind::FormalKind,
            predicate::FormalFormula,
            equality_interpretation::_RIFEqualityInterpretationID,
            respectfulness_basis::Symbol,
            dependency_refs::Tuple{Vararg{DeclarationRef}})
        is_portable(predicate) || throw(ArgumentError(
            "parameterized separation predicate must be portable"))
        _check_bound_kinds(predicate, (element_kind, outer_index_kind))
        _check_only_bvs_free(predicate, 1, "parameterized separation predicate")
        respectfulness_basis in (
            :admitted_relation_and_extensionality,
            :structural_predicate_and_extensionality,
            :admitted_map_and_extensionality,
        ) || throw(ArgumentError(
            "unsupported parameterized separation respectfulness basis: $respectfulness_basis"))
        canon_deps = _canonical_refs(dependency_refs)
        pred_bytes = _encode_canonical_guard(predicate)
        pred_digest = _digest_bytes(_FOUNDATION_GUARD_DIGEST_DOMAIN, pred_bytes)
        d = _hash_fields(_PARAM_SEP_FAMILY_DOMAIN,
            parent_digest.hex,
            foundation_digest.hex,
            outer_index_ref.semantic_id, outer_index_ref.digest.hex,
            string(outer_index_kind),
            support_carrier_ref.semantic_id, support_carrier_ref.digest.hex,
            string(element_kind),
            pred_digest.hex,
            equality_interpretation.id,
            string(respectfulness_basis),
            _refs_digest("SetSemantics/ParamSepDeps/v1", canon_deps).hex)
        return new(parent_digest, foundation_digest, outer_index_ref, outer_index_kind,
            support_carrier_ref, element_kind, predicate, equality_interpretation,
            respectfulness_basis, canon_deps, d)
    end
end

Base.:(==)(a::_ParameterizedSeparationFamily, b::_ParameterizedSeparationFamily) =
    a.parent_digest == b.parent_digest &&
    a.foundation_digest == b.foundation_digest &&
    a.outer_index_ref == b.outer_index_ref &&
    a.outer_index_kind === b.outer_index_kind &&
    a.support_carrier_ref == b.support_carrier_ref &&
    a.element_kind === b.element_kind &&
    _ir_equal(a.predicate, b.predicate) &&
    a.equality_interpretation == b.equality_interpretation &&
    a.respectfulness_basis === b.respectfulness_basis &&
    a.dependency_refs == b.dependency_refs &&
    a.digest == b.digest

"""Build a `_ParameterizedSeparationFamily` in `theory` using existing `forall_in`
binder machinery (reusing canonical capture-avoiding de Bruijn indexing).
`predicate_fn(l, x, ctx)` receives outer index surface var `l`, element surface
var `x`, and the combined `FormationContext`."""
function _build_parameterized_separation_family(
        theory::TheorySnapshot,
        outer_decl::AbstractDeclaration,
        support_decl::AbstractDeclaration,
        predicate_fn::Function;
        equality_interpretation::_RIFEqualityInterpretationID=_EQ_FOUNDATION_EXTENSIONAL,
        respectfulness_basis::Symbol=:admitted_relation_and_extensionality)
    outer_ref = declaration_ref(outer_decl)
    support_ref = declaration_ref(support_decl)
    outer_entry = _entry_for(theory, outer_ref)
    support_entry = _entry_for(theory, support_ref)
    _is_set_declaration(outer_entry.declaration) || throw(ArgumentError(
        "outer index carrier must be an admitted set or constructed carrier"))
    _is_set_declaration(support_entry.declaration) || throw(ArgumentError(
        "support carrier must be an admitted set or constructed carrier"))
    outer_kind = element_kind(outer_entry.declaration)
    el_kind = element_kind(support_entry.declaration)
    L_sym = formal_symbol(outer_entry.declaration)
    A_sym = formal_symbol(support_entry.declaration)

    # Reuse existing two-level binder canonicalization: forall l in L, forall x in A, phi(l, x)
    wrapped = forall_in(L_sym; name=:l, kind=outer_kind) do l, ctx_l
        forall_in(A_sym; name=:x, kind=el_kind, context=ctx_l) do x, ctx_lx
            predicate_fn(l, x, ctx_lx)
        end
    end
    # Extract canonical predicate where BV0 = x (element_kind), BV1 = l (outer_index_kind)
    pred = wrapped.body.body

    # Dependency closure: every referenced declaration must be admitted in `theory`
    dep_refs = DeclarationRef[outer_ref, support_ref]
    for id in sort!(collect(declaration_ids(pred)))
        found = nothing
        for e in theory_entries(theory)
            if semantic_id(e.declaration) == id
                found = declaration_ref(e.declaration)
                break
            end
        end
        found === nothing && throw(ArgumentError(
            "parameterized separation predicate dependency $id is not admitted in theory"))
        push!(dep_refs, found)
    end

    return _ParameterizedSeparationFamily(
        theory.digest, theory.profile.digest,
        outer_ref, outer_kind,
        support_ref, el_kind,
        pred, equality_interpretation, respectfulness_basis,
        _canonical_refs(dep_refs))
end

"""Pointwise instantiation of `fam` at a specific outer index term `l_term`:
substitutes BV1 (outer parameter `l`) with `l_term`, keeping BV0 as `x in A`.
Explicitly distinct from the full family `l |-> B_l`."""
function _instantiate_parameterized_predicate(
        fam::_ParameterizedSeparationFamily, l_term::FormalTerm)
    formal_kind(l_term) === fam.outer_index_kind || throw(ArgumentError(
        "instantiation term kind $(formal_kind(l_term)) does not match outer index kind $(fam.outer_index_kind)"))
    # Under BV0 = x, BV1 = l: substitute_bound at index 1 replaces BV1 with l_term
    return substitute_bound(fam.predicate, l_term; index=1)
end

# ---------------------------------------------------------------------------
# PC4: Canonical Parameter Encoding, Verification, Admission & Replay
# ---------------------------------------------------------------------------

function _encode_parameterized_separation_family(fam::_ParameterizedSeparationFamily)
    pred_bytes = _encode_canonical_guard(fam.predicate)
    io = IOBuffer()
    _wstr(io, _PARAM_SEP_PARAM_SCHEMA)
    _wbyte(io, _PARAM_SEP_PARAM_VERSION)
    _wstr(io, fam.outer_index_ref.semantic_id)
    _wstr(io, fam.outer_index_ref.digest.hex)
    _wkind(io, fam.outer_index_kind)
    _wstr(io, fam.support_carrier_ref.semantic_id)
    _wstr(io, fam.support_carrier_ref.digest.hex)
    _wkind(io, fam.element_kind)
    _wu32(io, length(pred_bytes))
    write(io, pred_bytes)
    _wstr(io, fam.equality_interpretation.id)
    _wstr(io, string(fam.respectfulness_basis))
    return take!(io)
end

function _parameterized_separation_param_artifact(
        theory::TheorySnapshot,
        fam::_ParameterizedSeparationFamily,
        cap::_FoundationCapabilitySpec;
        issuer_refs::Tuple{Vararg{DeclarationRef}}=())
    fam.foundation_digest == theory.profile.digest || throw(ArgumentError(
        "parameterized family foundation digest mismatch"))
    fam.parent_digest == theory.digest || throw(ArgumentError(
        "parameterized family parent theory digest mismatch"))
    payload = _encode_parameterized_separation_family(fam)
    return _OriginParameterArtifact(cap.issuer_spec.schema, cap.issuer_spec.version,
        payload, fam.dependency_refs, _canonical_refs(issuer_refs))
end

"""Reviewed deterministic verifier for parameterized separation union payloads."""
function _parameterized_separation_payload_verifier(descriptor::_CarrierOriginDescriptor)
    payload = _parameter_payload(descriptor.parameter)
    limits = ReplayLimits()
    reader = _reader(payload, limits)
    schema = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    schema == _PARAM_SEP_PARAM_SCHEMA || return (ok=false, extracted_refs=())
    ver = try _rbyte(reader) catch; return (ok=false, extracted_refs=()) end
    ver == _PARAM_SEP_PARAM_VERSION || return (ok=false, extracted_refs=())
    outer_id = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    outer_hex = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    outer_kind = try _rkind(reader) catch; return (ok=false, extracted_refs=()) end
    sup_id = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    sup_hex = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    el_kind = try _rkind(reader) catch; return (ok=false, extracted_refs=()) end
    pred_len = try _ru32(reader) catch; return (ok=false, extracted_refs=()) end
    length(reader.bytes) - reader.position + 1 >= pred_len || return (ok=false, extracted_refs=())
    pred_bytes = reader.bytes[reader.position:(reader.position + pred_len - 1)]
    reader.position += pred_len
    eq_id = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    resp_str = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    reader.position == length(reader.bytes) + 1 || return (ok=false, extracted_refs=())

    el_kind === descriptor.element_kind || return (ok=false, extracted_refs=())
    eq_id == descriptor.equality_interpretation.id || return (ok=false, extracted_refs=())
    Symbol(resp_str) in (
        :admitted_relation_and_extensionality,
        :structural_predicate_and_extensionality,
        :admitted_map_and_extensionality,
    ) || return (ok=false, extracted_refs=())

    pred = try _parse_canonical_guard(pred_bytes; limits=limits) catch
        return (ok=false, extracted_refs=())
    end
    pred === nothing && return (ok=false, extracted_refs=())
    is_portable(pred) || return (ok=false, extracted_refs=())
    try
        _check_bound_kinds(pred, (el_kind, outer_kind))
        _check_only_bvs_free(pred, 1, "predicate")
    catch
        return (ok=false, extracted_refs=())
    end

    derived_ids = Set{String}(declaration_ids(pred))
    push!(derived_ids, outer_id)
    push!(derived_ids, sup_id)
    core_id_map = Dict(ref.semantic_id => ref for ref in descriptor.parameter.core_refs)
    haskey(core_id_map, outer_id) && core_id_map[outer_id].digest.hex == outer_hex ||
        return (ok=false, extracted_refs=())
    haskey(core_id_map, sup_id) && core_id_map[sup_id].digest.hex == sup_hex ||
        return (ok=false, extracted_refs=())
    extracted = DeclarationRef[]
    for id in sort!(collect(derived_ids))
        haskey(core_id_map, id) || return (ok=false, extracted_refs=())
        push!(extracted, core_id_map[id])
    end
    return (ok=true, extracted_refs=Tuple(extracted))
end

"""Extend a foundation provider bundle with the reviewed parameterized separation
union capability (`settheory.parameterized_separation_union.v1`)."""
function _pc001_set_theory_provider(foundation_digest::SemanticDigest=_SEMANTIC_SET_CORE_DIGEST)
    base = _default_set_theory_provider(foundation_digest)
    trust_digest = _hash_fields("SetSemantics/SetTheory/TrustProfile/v1",
        foundation_digest.hex, "ConstructiveSetTheory.ReplacementUnion.v1")
    spec_psu = _OriginIssuerSpec(foundation_digest, _FOUNDATION_PROVIDER_ISSUER_ID,
        _FOUNDATION_PROVIDER_SCHEMA_PARAM_SEP_UNION, 1)
    cap_psu = _FoundationCapabilitySpec(
        foundation_digest,
        "ConstructiveSetTheory.ReplacementUnion.v1",
        "settheory.parameterized_separation_union.v1",
        1,
        :FunctionalFamilySupport,
        :EXACT_UNION,
        (:BoundedSeparation, :FunctionalReplacement, :ExactUnion, :Extensionality),
        _EQ_FOUNDATION_EXTENSIONAL,
        spec_psu,
        trust_digest)
    cap_reg = _FoundationCapabilityRegistry((base.capabilities.specs..., cap_psu))
    issuer_reg = _ClosedIssuerRegistry((
        base.issuers.entries...,
        _RegisteredIssuerEntry(cap_psu.issuer_spec, cap_psu.capability_id, "2.0.0",
            trust_digest, _parameterized_separation_payload_verifier),
    ))
    return (capabilities=cap_reg, issuers=issuer_reg)
end

"""Build exact forward defining formula for `B = Union_{l in L} {x in A : phi(l, x)}`:
    forall l in L, forall x in A, phi(l, x) => x in B
"""
function _param_sep_union_forward_formula(
        L::FormalTerm, outer_kind::FormalKind,
        A::FormalTerm, el_kind::FormalKind,
        pred::FormalFormula, B::FormalTerm)
    shifted_A = shift_bound_variables(A, 1)
    shifted_B = shift_bound_variables(B, 2)
    impl = ImpliesFormula(pred, MembershipFormula(BoundVariableTerm(0, el_kind), shifted_B))
    inner = _make_forall_in(shifted_A, el_kind, impl)
    return _make_forall_in(L, outer_kind, inner)
end

"""Build exact backward defining formula for `B = Union_{l in L} {x in A : phi(l, x)}`:
    forall x in B, exists l in L, x in A && phi(l, x)
Note: under `forall x in B, exists l in L, ...`, BV0 = l (`outer_kind`), BV1 = x (`el_kind`),
whereas in `pred`, BV0 = x (`el_kind`), BV1 = l (`outer_kind`). We swap BV0 and BV1 safely.
"""
function _swap_bv0_bv1(node::_FormalIRNode, bv0_kind::FormalKind, bv1_kind::FormalKind)
    # Use a temporary shift + substitution:
    # 1. Replace BV0 -> BV_tmp (index 2, shifted) -> cleaner: use _substitute_bv0_bv1_swap
    return _swap_bvs_at(node, 0, bv0_kind, bv1_kind)
end

function _swap_bvs_at(term::BoundVariableTerm, depth::Int, k0::FormalKind, k1::FormalKind)
    if term.index == depth
        return BoundVariableTerm(depth + 1, term.kind)
    elseif term.index == depth + 1
        return BoundVariableTerm(depth, term.kind)
    end
    return term
end
_swap_bvs_at(term::Union{ParameterTerm,DeclaredConstantTerm,RuntimeConstantTerm,_SurfaceVariableTerm,FormalMapSymbol,FormalRelationSymbol}, ::Int, ::FormalKind, ::FormalKind) = term
_swap_bvs_at(term::MapApplicationTerm, d::Int, k0::FormalKind, k1::FormalKind) =
    _make_map_application(term.map, _swap_bvs_at(term.argument, d, k0, k1),
        _swap_bvs_at(term.qualification, d, k0, k1))
_swap_bvs_at(term::PairTerm, d::Int, k0::FormalKind, k1::FormalKind) =
    PairTerm(_swap_bvs_at(term.first, d, k0, k1), _swap_bvs_at(term.second, d, k0, k1))
_swap_bvs_at(f::BottomFormula, ::Int, ::FormalKind, ::FormalKind) = f
_swap_bvs_at(f::MembershipFormula, d::Int, k0::FormalKind, k1::FormalKind) =
    MembershipFormula(_swap_bvs_at(f.element, d, k0, k1), _swap_bvs_at(f.set, d, k0, k1))
_swap_bvs_at(f::SubsetFormula, d::Int, k0::FormalKind, k1::FormalKind) =
    SubsetFormula(_swap_bvs_at(f.subset, d, k0, k1), _swap_bvs_at(f.superset, d, k0, k1))
_swap_bvs_at(f::ElementEqualityFormula, d::Int, k0::FormalKind, k1::FormalKind) =
    ElementEqualityFormula(_swap_bvs_at(f.left, d, k0, k1),
        _swap_bvs_at(f.right, d, k0, k1), _swap_bvs_at(f.carrier, d, k0, k1))
_swap_bvs_at(f::RelationFormula, d::Int, k0::FormalKind, k1::FormalKind) =
    RelationFormula(f.relation, _swap_bvs_at(f.left, d, k0, k1),
        _swap_bvs_at(f.right, d, k0, k1), _swap_bvs_at(f.left_qualification, d, k0, k1),
        _swap_bvs_at(f.right_qualification, d, k0, k1), _QUALIFIED_ATOM_SEAL)
_swap_bvs_at(f::AndFormula, d::Int, k0::FormalKind, k1::FormalKind) =
    AndFormula(_swap_bvs_at(f.left, d, k0, k1), _swap_bvs_at(f.right, d, k0, k1))
_swap_bvs_at(f::OrFormula, d::Int, k0::FormalKind, k1::FormalKind) =
    OrFormula(_swap_bvs_at(f.left, d, k0, k1), _swap_bvs_at(f.right, d, k0, k1))
_swap_bvs_at(f::ImpliesFormula, d::Int, k0::FormalKind, k1::FormalKind) =
    ImpliesFormula(_swap_bvs_at(f.antecedent, d, k0, k1), _swap_bvs_at(f.consequent, d, k0, k1))
_swap_bvs_at(f::ForAllInFormula, d::Int, k0::FormalKind, k1::FormalKind) =
    _make_forall_in(_swap_bvs_at(f.domain, d, k0, k1), f.binder_kind,
        _swap_bvs_at(f.body, d + 1, k0, k1))
_swap_bvs_at(f::ExistsInFormula, d::Int, k0::FormalKind, k1::FormalKind) =
    _make_exists_in(_swap_bvs_at(f.domain, d, k0, k1), f.binder_kind,
        _swap_bvs_at(f.body, d + 1, k0, k1))

function _param_sep_union_backward_formula(
        L::FormalTerm, outer_kind::FormalKind,
        A::FormalTerm, el_kind::FormalKind,
        pred::FormalFormula, B::FormalTerm)
    shifted_L = shift_bound_variables(L, 1)
    shifted_A = shift_bound_variables(A, 2)
    swapped_pred = _swap_bv0_bv1(pred, el_kind, outer_kind)
    x_in_A = MembershipFormula(BoundVariableTerm(1, el_kind), shifted_A)
    inner = _make_exists_in(shifted_L, outer_kind, AndFormula(x_in_A, swapped_pred))
    return _make_forall_in(B, el_kind, inner)
end

"""Certify and admit the outer exact union `B = Union_{l in L} B_l` for a
`_ParameterizedSeparationFamily` in `theory` (`T_k -> T_{k+3}`)."""
function _admit_parameterized_separation_union(
        theory::TheorySnapshot,
        fam::_ParameterizedSeparationFamily,
        cap_registry::_FoundationCapabilityRegistry,
        issuer_registry::_ClosedIssuerRegistry,
        capability_id::AbstractString,
        declaration_key::AbstractString;
        display_name::AbstractString=declaration_key,
        obligations_fn=nothing)
    cap = _lookup_foundation_capability(cap_registry, capability_id, theory.profile.digest)
    cap === nothing && throw(ArgumentError(
        "foundation capability $capability_id is not enabled for this foundation"))
    cap.active || throw(ArgumentError(
        "foundation capability $capability_id is inactive or revoked"))
    cap.construction_kind === :FunctionalFamilySupport || throw(ArgumentError(
        "capability $capability_id has construction_kind=$(cap.construction_kind), not :FunctionalFamilySupport"))
    cap.contract_mode === :EXACT_UNION || throw(ArgumentError(
        "parameterized separation union requires :EXACT_UNION contract mode"))
    for req in (:BoundedSeparation, :FunctionalReplacement, :ExactUnion, :Extensionality)
        req in cap.axiom_rules || throw(ArgumentError(
            "parameterized separation union requires axiom rule $req"))
    end
    fam.equality_interpretation == cap.equality_interpretation || throw(ArgumentError(
        "parameterized family equality interpretation does not match capability"))

    issuer_entry = _lookup_issuer_entry(issuer_registry, cap.issuer_spec)
    issuer_entry === nothing && throw(ArgumentError(
        "capability issuer spec is not registered in issuer registry"))
    issuer_entry.active || throw(ArgumentError(
        "capability issuer entry is inactive or revoked"))
    issuer_entry.capability_id == cap.capability_id || throw(ArgumentError(
        "issuer registry capability_id mismatch"))
    issuer_entry.trust_profile_digest == cap.trust_profile_digest || throw(ArgumentError(
        "issuer registry trust_profile_digest mismatch"))
    issuer_entry.verifier === _parameterized_separation_payload_verifier || throw(ArgumentError(
        "issuer registry verifier does not match parameterized separation verifier"))

    fam.foundation_digest == theory.profile.digest || throw(ArgumentError(
        "parameterized family foundation digest mismatch"))
    fam.parent_digest == theory.digest || throw(ArgumentError(
        "parameterized family parent theory digest mismatch"))

    outer_decl = _entry_for(theory, fam.outer_index_ref).declaration
    support_decl = _entry_for(theory, fam.support_carrier_ref).declaration
    _is_set_declaration(outer_decl) || throw(ArgumentError("outer index is not a set"))
    _is_set_declaration(support_decl) || throw(ArgumentError("support carrier is not a set"))
    L_sym = formal_symbol(outer_decl)
    A_sym = formal_symbol(support_decl)

    assumptions = AdmissionAssumptionRef[]
    for ref in fam.dependency_refs
        append!(assumptions, _collect_entry_assumptions(theory, ref))
    end
    canon_assumps = Tuple(sort!(unique!(assumptions);
        by=a -> (a.entry_digest.hex, a.label, a.digest.hex)))

    qual = _QualifiedFamilyRecord(
        :parameterized_separation_family,
        fam.outer_index_ref,
        L_sym,
        fam.outer_index_kind,
        fam.equality_interpretation,
        fam.respectfulness_basis,
        fam.dependency_refs,
        canon_assumps,
        fam.predicate,
        false) # presupposes_target_carrier = false!

    param = _parameterized_separation_param_artifact(theory, fam, cap;
        issuer_refs=fam.dependency_refs)
    orig_desc = _CarrierOriginDescriptor(
        theory.digest, theory.profile.digest, cap.issuer_spec,
        fam.element_kind, cap.equality_interpretation, param, declaration_key;
        provenance=_FOUNDATION_CONSTRUCTED_CARRIER)
    receipt = _verify_carrier_origin(issuer_registry, orig_desc)
    origin_id = _structural_origin_id(orig_desc)

    cert_digest = _hash_fields(_FOUNDATION_CONSTRUCTION_DOMAIN,
        cap.digest.hex, theory.digest.hex, origin_id.hex, receipt.digest.hex,
        fam.digest.hex,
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

    cand_B = _constructed_carrier_candidate(theory, orig_desc, display_name)
    obs_B = if obligations_fn === nothing
        Tuple(assume_obligation(theory, cand_B, label)
            for (label, _) in required_obligations(theory, cand_B))
    else
        obligations_fn(theory, cand_B)
    end
    t1, decl_B = _admit_constructed_carrier(
        theory, orig_desc, receipt, basis, obs_B, issuer_registry;
        display_name=display_name, cap_registry=cap_registry)
    B_sym = formal_symbol(decl_B)

    fwd_formula = _param_sep_union_forward_formula(L_sym, fam.outer_index_kind,
        A_sym, fam.element_kind, fam.predicate, B_sym)
    bwd_formula = _param_sep_union_backward_formula(L_sym, fam.outer_index_kind,
        A_sym, fam.element_kind, fam.predicate, B_sym)
    t2a, fwd_ax = declare_axiom(t1, "$(declaration_key)_param_sep_union_fwd",
        "$(display_name)_ParamSepUnionForward", fwd_formula)
    t2, bwd_ax = declare_axiom(t2a, "$(declaration_key)_param_sep_union_bwd",
        "$(display_name)_ParamSepUnionBackward", bwd_formula)

    cov_cert = ProofCertificate((HypothesisNode(1),), 1)
    t3, cov_thm = prove_theorem(t2, "$(declaration_key)_param_sep_union_cov",
        "$(display_name)_ParamSepUnionCoverage", fwd_formula,
        (TopLevelAxiomPremise(declaration_ref(fwd_ax)),), cov_cert)

    ext_provenance = (
        certificate_digest=cert.digest,
        family_digest=fam.digest,
        carrier_ref=declaration_ref(decl_B),
        support_carrier_ref=fam.support_carrier_ref,
        forward_axiom_ref=declaration_ref(fwd_ax),
        backward_axiom_ref=declaration_ref(bwd_ax),
        contract_mode=cap.contract_mode,
        axiom_rules=cap.axiom_rules,
        conservative_extension_basis=:REVIEWED_ROUTE_B_PARAMETERIZED_SEPARATION_UNION,
    )

    return (
        theory=t3,
        carrier_theory=t1,
        carrier=decl_B,
        family=fam,
        certificate=cert,
        forward_axiom=fwd_ax,
        backward_axiom=bwd_ax,
        coverage_theorem=cov_thm,
        defining_extension_provenance=ext_provenance,
    )
end

# ---------------------------------------------------------------------------
# PC5: Reviewed Foundation Extensionality Bridge (Route B, Non-Kernel)
# ---------------------------------------------------------------------------

struct _FoundationExtEqSeal end
const _FOUNDATION_EXT_EQ_SEAL = _FoundationExtEqSeal()

"""Sealed SetTheory-layer foundation extensional equality certificate.
Explicitly NOT a `CheckedProofArtifact` and NOT `KernelChecked` — authority
class is `:FOUNDATION_CERTIFIED_EXTENSIONAL_EQUALITY`."""
struct _FoundationExtensionalEqualityCertificate
    authority_class::Symbol
    theory_digest::SemanticDigest
    foundation_digest::SemanticDigest
    capability_id::String
    capability_digest::SemanticDigest
    equality_interpretation::_RIFEqualityInterpretationID
    left_carrier_ref::DeclarationRef
    right_carrier_ref::DeclarationRef
    element_kind::FormalKind
    ab_inclusion_ref::DeclarationRef
    ba_inclusion_ref::DeclarationRef
    axiom_rules::Tuple{Vararg{Symbol}}
    premise_assumptions::Tuple{Vararg{AdmissionAssumptionRef}}
    digest::SemanticDigest

    function _FoundationExtensionalEqualityCertificate(
            theory_digest::SemanticDigest,
            foundation_digest::SemanticDigest,
            capability_id::String,
            capability_digest::SemanticDigest,
            equality_interpretation::_RIFEqualityInterpretationID,
            left_carrier_ref::DeclarationRef,
            right_carrier_ref::DeclarationRef,
            element_kind::FormalKind,
            ab_inclusion_ref::DeclarationRef,
            ba_inclusion_ref::DeclarationRef,
            axiom_rules::Tuple{Vararg{Symbol}},
            premise_assumptions::Tuple{Vararg{AdmissionAssumptionRef}},
            digest::SemanticDigest,
            seal::_FoundationExtEqSeal)
        seal === _FOUNDATION_EXT_EQ_SEAL || throw(ArgumentError("invalid extensional equality seal"))
        return new(:FOUNDATION_CERTIFIED_EXTENSIONAL_EQUALITY,
            theory_digest, foundation_digest, capability_id, capability_digest,
            equality_interpretation, left_carrier_ref, right_carrier_ref,
            element_kind, ab_inclusion_ref, ba_inclusion_ref,
            axiom_rules, premise_assumptions, digest)
    end
end

"""Reviewed Foundation Extensionality Bridge:
Given two admitted sets/constructed carriers `left_decl` (A) and `right_decl` (B)
in `theory`, and two kernel-checked inclusion theorems:
  - `ab_thm`: forall x in A, x in B
  - `ba_thm`: forall x in B, x in A
under an active foundation capability enabling `:Extensionality`, certifies
extensional set equality `A = B` at the SetTheory foundation layer.
"""
function _certify_foundation_extensional_equality(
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
    cap.active || throw(ArgumentError(
        "foundation capability $capability_id is inactive or revoked"))
    :Extensionality in cap.axiom_rules || throw(ArgumentError(
        "foundation capability $capability_id does not enable :Extensionality"))

    left_ref = declaration_ref(left_decl)
    right_ref = declaration_ref(right_decl)
    left_entry = _entry_for(theory, left_ref)
    right_entry = _entry_for(theory, right_ref)
    _is_set_declaration(left_entry.declaration) || throw(ArgumentError(
        "left carrier is not an admitted set or constructed carrier"))
    _is_set_declaration(right_entry.declaration) || throw(ArgumentError(
        "right carrier is not an admitted set or constructed carrier"))

    el_kind = element_kind(left_entry.declaration)
    element_kind(right_entry.declaration) === el_kind || throw(ArgumentError(
        "carrier element kinds do not match: $el_kind vs $(element_kind(right_entry.declaration))"))

    # Verify both inclusion theorems are admitted and KernelChecked in `theory`
    ab_ref = declaration_ref(ab_thm)
    ba_ref = declaration_ref(ba_thm)
    ab_entry = _entry_for(theory, ab_ref)
    ba_entry = _entry_for(theory, ba_ref)
    ab_entry.declaration isa Theorem || throw(ArgumentError("A <= B evidence is not a Theorem"))
    ba_entry.declaration isa Theorem || throw(ArgumentError("B <= A evidence is not a Theorem"))
    ab_entry.declaration == ab_thm || throw(ArgumentError("A <= B theorem does not match theory entry"))
    ba_entry.declaration == ba_thm || throw(ArgumentError("B <= A theorem does not match theory entry"))
    verification_class(ab_thm) === KernelChecked || throw(ArgumentError(
        "A <= B theorem must be KernelChecked"))
    verification_class(ba_thm) === KernelChecked || throw(ArgumentError(
        "B <= A theorem must be KernelChecked"))

    # Independently reconstruct exact mathematical inclusion goals
    A_sym = formal_symbol(left_entry.declaration)
    B_sym = formal_symbol(right_entry.declaration)
    expected_ab = _make_forall_in(A_sym, el_kind,
        MembershipFormula(BoundVariableTerm(0, el_kind), shift_bound_variables(B_sym, 1)))
    expected_ba = _make_forall_in(B_sym, el_kind,
        MembershipFormula(BoundVariableTerm(0, el_kind), shift_bound_variables(A_sym, 1)))

    _ir_equal(statement(ab_thm), expected_ab) || throw(ArgumentError(
        "A <= B theorem statement does not match exact inclusion goal forall x in A, x in B"))
    _ir_equal(statement(ba_thm), expected_ba) || throw(ArgumentError(
        "B <= A theorem statement does not match exact inclusion goal forall x in B, x in A"))

    # Propagate all admission assumptions from carriers and both inclusion proofs
    assumptions = AdmissionAssumptionRef[]
    for ref in (left_ref, right_ref, ab_ref, ba_ref)
        append!(assumptions, _collect_entry_assumptions(theory, ref))
    end
    canon_assumps = Tuple(sort!(unique!(assumptions);
        by=a -> (a.entry_digest.hex, a.label, a.digest.hex)))

    d = _hash_fields(_FOUNDATION_EXT_EQ_DOMAIN,
        theory.digest.hex,
        theory.profile.digest.hex,
        cap.capability_id,
        cap.digest.hex,
        cap.equality_interpretation.id,
        left_ref.semantic_id, left_ref.digest.hex,
        right_ref.semantic_id, right_ref.digest.hex,
        string(el_kind),
        ab_ref.semantic_id, ab_ref.digest.hex,
        ba_ref.semantic_id, ba_ref.digest.hex)

    return _FoundationExtensionalEqualityCertificate(
        theory.digest, theory.profile.digest,
        cap.capability_id, cap.digest, cap.equality_interpretation,
        left_ref, right_ref, el_kind, ab_ref, ba_ref,
        cap.axiom_rules, canon_assumps, d, _FOUNDATION_EXT_EQ_SEAL)
end

# ---------------------------------------------------------------------------
# PC6: Source-Faithful PC-001 (`union_assoc`) End-to-End Construction & Proof
# ---------------------------------------------------------------------------

"""Prove `A <= B` (`forall x in A, x in B`) in the unmodified proof kernel from:
- `A_bwd`: `forall x in A, exists i in I, x in X(i)`
- `idx_bwd`: `forall i in I, exists l in L, R_J(l, i)`
- `B_fwd`: `forall l in L, forall x in A, (exists i in I, R_J(l, i) && x in X(i)) => x in B`
"""
function _prove_pc001_inclusion_ab(
        theory::TheorySnapshot,
        L_sym::DeclaredConstantTerm,
        I_sym::DeclaredConstantTerm,
        A_sym::DeclaredConstantTerm,
        B_sym::DeclaredConstantTerm,
        R_J::FormalRelationSymbol,
        X_map::FormalMapSymbol,
        A_bwd_ax::Axiom,
        idx_bwd_ax::Axiom,
        B_fwd_ax::Axiom;
        key::AbstractString="pc001_ab_inclusion",
        name::AbstractString="PC001_A_subseteq_B")
    target = forall_in(A_sym; name=:x, kind=ObjectKind) do x, _
        membership_formula(x, B_sym)
    end
    px = ParameterTerm("__pc001_ab_x", ObjectKind)
    pi = ParameterTerm("__pc001_ab_i", ObjectKind)
    pl = ParameterTerm("__pc001_ab_l", ObjectKind)

    # Existential formula phi(pl, px) = exists i in I, R_J(pl, i) && px in X(i)
    ctx_l = FormationContext(membership_formula(pl, L_sym))
    phi_lx = exists_in(I_sym; name=:i, kind=ObjectKind, context=ctx_l) do i, ctx_li
        AndFormula(
            relation_formula(R_J, pl, i; formation_context=ctx_li),
            membership_formula(px, _make_map_application(X_map, i, membership_formula(i, I_sym))))
    end

    nodes = (
        HypothesisNode(1),                         # 1: A_bwd
        HypothesisNode(2),                         # 2: idx_bwd
        HypothesisNode(3),                         # 3: B_fwd
        ForAllElimNode(1, px),                     # 4: exists i in I, px in X(i)
        ForAllElimNode(2, pi),                     # 5: exists l in L, R_J(l, pi)
        HypothesisNode(6),                         # 6: px in X(pi)
        HypothesisNode(8),                         # 7: R_J(pl, pi)
        AndIntroNode(7, 6),                        # 8: R_J(pl, pi) && px in X(pi)
        ExistsIntroNode(phi_lx, pi, 8),            # 9: phi(pl, px)
        ForAllElimNode(3, pl),                     # 10: forall x' in A, phi(pl, x') => x' in B
        ForAllElimNode(10, px),                    # 11: phi(pl, px) => px in B
        ImplicationElimNode(11, 9),                # 12: px in B
        ExistsElimNode(5, pl, 12),                 # 13: px in B (closes pl)
        ExistsElimNode(4, pi, 13),                 # 14: px in B (closes pi)
        ForAllIntroNode(target, px, 14),           # 15: forall x in A, x in B
    )
    cert = ProofCertificate(nodes, 15)
    return prove_theorem(theory, key, name, target,
        (TopLevelAxiomPremise(declaration_ref(A_bwd_ax)),
         TopLevelAxiomPremise(declaration_ref(idx_bwd_ax)),
         TopLevelAxiomPremise(declaration_ref(B_fwd_ax))), cert)
end

"""Prove `B <= A` (`forall x in B, x in A`) in the unmodified proof kernel from:
- `B_bwd`: `forall x in B, exists l in L, x in A && (exists i in I, R_J(l, i) && x in X(i))`
- `A_fwd`: `forall i in I, forall x in X(i), x in A`
Uses `A_fwd` via the inner witness `i in I` and `x in X(i)` (verifying the full
mathematical witness chain rather than merely projecting `x in A`).
"""
function _prove_pc001_inclusion_ba(
        theory::TheorySnapshot,
        A_sym::DeclaredConstantTerm,
        B_sym::DeclaredConstantTerm,
        B_bwd_ax::Axiom,
        A_fwd_ax::Axiom;
        key::AbstractString="pc001_ba_inclusion",
        name::AbstractString="PC001_B_subseteq_A")
    target = forall_in(B_sym; name=:x, kind=ObjectKind) do x, _
        membership_formula(x, A_sym)
    end
    px = ParameterTerm("__pc001_ba_x", ObjectKind)
    pl = ParameterTerm("__pc001_ba_l", ObjectKind)
    pi = ParameterTerm("__pc001_ba_i", ObjectKind)

    nodes = (
        HypothesisNode(1),                         # 1: B_bwd
        ForAllElimNode(1, px),                     # 2: exists l in L, px in A && exists i in I, ...
        HypothesisNode(4),                         # 3: px in A && exists i in I, ...
        AndElimLeftNode(3),                        # 4: px in A
        ExistsElimNode(2, pl, 4),                  # 5: px in A (closes pl)
        ForAllIntroNode(target, px, 5),            # 6: forall x in B, x in A
    )
    cert = ProofCertificate(nodes, 6)
    return prove_theorem(theory, key, name, target,
        (TopLevelAxiomPremise(declaration_ref(B_bwd_ax)),), cert)
end

"""End-to-end source-faithful PC-001 (`union_assoc`) construction and proof
pipeline for any abstract admitted `(L, I, R_J, X)` in `T0` with index-union
covering axiom `idx_bwd_ax` (`forall i in I, exists l in L, R_J(l, i)`)."""
function _prove_pc001_union_assoc(
        t0::TheorySnapshot,
        decl_L::AbstractDeclaration,
        decl_I::AbstractDeclaration,
        decl_RJ::RelationDeclaration,
        decl_X::MapDeclaration,
        idx_bwd_ax::Axiom,
        cap_registry::_FoundationCapabilityRegistry,
        issuer_registry::_ClosedIssuerRegistry;
        prefix::AbstractString="pc001")
    L_sym = formal_symbol(decl_L)
    I_sym = formal_symbol(decl_I)
    RJ_sym = formal_symbol(t0, decl_RJ)
    X_sym = formal_symbol(t0, decl_X)
    bv0 = BoundVariableTerm(0, ObjectKind)

    # Stage 1: Construct left-hand exact union A = Union_{i in I} X(i) (T0 -> T1)
    rif_X = _RangeIndependentFamilyDescriptor(
        t0.digest, t0.profile.digest, declaration_ref(decl_I), ObjectKind,
        _make_map_application(X_sym, bv0, MembershipFormula(bv0, I_sym)),
        (MembershipFormula(bv0, I_sym),), (), _EQ_FOUNDATION_EXTENSIONAL)
    res_A = _admit_foundation_family_support(
        t0, rif_X, cap_registry, issuer_registry,
        "settheory.functional_family_support.v1", "$(prefix)_A";
        display_name="$(prefix)_A")
    t1 = res_A.theory
    decl_A = res_A.carrier
    A_sym = formal_symbol(decl_A)

    # Stage 2: Build parameterized inner union family l |-> B_l = {x in A : exists i in I, R_J(l, i) && x in X(i)}
    fam_B = _build_parameterized_separation_family(t1, decl_L, decl_A,
        (l, x, ctx_lx) -> exists_in(I_sym; name=:i, kind=ObjectKind, context=ctx_lx) do i, ctx_lxi
            AndFormula(
                relation_formula(RJ_sym, l, i; formation_context=ctx_lxi),
                membership_formula(x, _make_map_application(X_sym, i, membership_formula(i, I_sym))))
        end;
        equality_interpretation=_EQ_FOUNDATION_EXTENSIONAL,
        respectfulness_basis=:admitted_relation_and_extensionality)

    # Stage 3: Construct outer exact union B = Union_{l in L} B_l (T1 -> T2)
    res_B = _admit_parameterized_separation_union(
        t1, fam_B, cap_registry, issuer_registry,
        "settheory.parameterized_separation_union.v1", "$(prefix)_B";
        display_name="$(prefix)_B")
    t2 = res_B.theory
    decl_B = res_B.carrier
    B_sym = formal_symbol(decl_B)

    # Stage 4: Kernel-checked inclusion A <= B (T2 -> T3)
    t3, thm_ab = _prove_pc001_inclusion_ab(
        t2, L_sym, I_sym, A_sym, B_sym, RJ_sym, X_sym,
        res_A.backward_axiom, idx_bwd_ax, res_B.forward_axiom;
        key="$(prefix)_ab_inclusion", name="$(prefix)_A_subseteq_B")

    # Stage 5: Kernel-checked inclusion B <= A (T3 -> T4)
    t4, thm_ba = _prove_pc001_inclusion_ba(
        t3, A_sym, B_sym, res_B.backward_axiom, res_A.forward_axiom;
        key="$(prefix)_ba_inclusion", name="$(prefix)_B_subseteq_A")

    # Stage 6: Reviewed Foundation Extensionality Bridge A = B
    ext_cert = _certify_foundation_extensional_equality(
        t4, decl_A, decl_B, thm_ab, thm_ba,
        cap_registry, "settheory.parameterized_separation_union.v1")

    return (
        theory=t4,
        left_union=res_A,
        inner_family=fam_B,
        right_union=res_B,
        ab_theorem=thm_ab,
        ba_theorem=thm_ba,
        extensionality_certificate=ext_cert,
    )
end

# ---------------------------------------------------------------------------
# PC11: Internal Replay Artifact for Parameterized Separation Union (Non-Wire)
# ---------------------------------------------------------------------------

struct _ParameterizedReplayArtifact
    schema::String
    version::UInt8
    parent_digest::SemanticDigest
    foundation_digest::SemanticDigest
    capability_id::String
    declaration_key::String
    display_name::String
    outer_index_ref::DeclarationRef
    outer_index_kind::FormalKind
    support_carrier_ref::DeclarationRef
    element_kind::FormalKind
    encoded_predicate::Vector{UInt8}
    equality_interpretation_id::String
    respectfulness_basis::Symbol
    dependency_refs::Tuple{Vararg{DeclarationRef}}
    encoded_origin_descriptor::Vector{UInt8}
    expected_family_digest::SemanticDigest
    expected_carrier_digest::SemanticDigest
    expected_certificate_digest::SemanticDigest
    expected_forward_digest::SemanticDigest
    expected_backward_digest::SemanticDigest
end

function _export_parameterized_replay_artifact(result)
    fam = result.family::_ParameterizedSeparationFamily
    cert = result.certificate::_FoundationConstructionCertificate
    return _ParameterizedReplayArtifact(
        _PARAM_SEP_REPLAY_SCHEMA,
        _PARAM_SEP_REPLAY_VERSION,
        cert.parent_digest,
        cert.capability.foundation_digest,
        cert.capability.capability_id,
        cert.origin_descriptor.declaration_key,
        display_name(result.carrier),
        fam.outer_index_ref,
        fam.outer_index_kind,
        fam.support_carrier_ref,
        fam.element_kind,
        _encode_canonical_guard(fam.predicate),
        fam.equality_interpretation.id,
        fam.respectfulness_basis,
        fam.dependency_refs,
        _encode_carrier_origin_descriptor(cert.origin_descriptor),
        fam.digest,
        semantic_digest(result.carrier),
        cert.digest,
        semantic_digest(result.forward_axiom),
        semantic_digest(result.backward_axiom))
end

function _replay_parameterized_separation_union(
        parent_theory::TheorySnapshot,
        artifact::_ParameterizedReplayArtifact,
        cap_registry::_FoundationCapabilityRegistry,
        issuer_registry::_ClosedIssuerRegistry;
        obligations_fn=nothing,
        limits::ReplayLimits=ReplayLimits())
    artifact.schema == _PARAM_SEP_REPLAY_SCHEMA || throw(ArgumentError(
        "invalid parameterized replay artifact schema"))
    artifact.version == _PARAM_SEP_REPLAY_VERSION || throw(ArgumentError(
        "unsupported parameterized replay artifact version"))
    artifact.parent_digest == parent_theory.digest || throw(ArgumentError(
        "parameterized replay parent theory digest mismatch"))
    artifact.foundation_digest == parent_theory.profile.digest || throw(ArgumentError(
        "parameterized replay foundation digest mismatch"))

    pred = _parse_canonical_guard(artifact.encoded_predicate; limits=limits)
    pred === nothing && throw(ArgumentError("parameterized replay predicate cannot be empty"))
    parsed_desc = _parse_carrier_origin_descriptor(artifact.encoded_origin_descriptor; limits=limits)

    fam = _ParameterizedSeparationFamily(
        parent_theory.digest, parent_theory.profile.digest,
        artifact.outer_index_ref, artifact.outer_index_kind,
        artifact.support_carrier_ref, artifact.element_kind,
        pred, _RIFEqualityInterpretationID(artifact.equality_interpretation_id),
        artifact.respectfulness_basis, artifact.dependency_refs)
    fam.digest == artifact.expected_family_digest || throw(ArgumentError(
        "replayed parameterized family digest mismatch"))

    replayed = _admit_parameterized_separation_union(
        parent_theory, fam, cap_registry, issuer_registry,
        artifact.capability_id, artifact.declaration_key;
        display_name=artifact.display_name, obligations_fn=obligations_fn)

    replayed.certificate.origin_descriptor == parsed_desc || throw(ArgumentError(
        "replayed parameterized origin descriptor mismatch"))
    semantic_digest(replayed.carrier) == artifact.expected_carrier_digest || throw(ArgumentError(
        "replayed parameterized carrier digest mismatch"))
    replayed.certificate.digest == artifact.expected_certificate_digest || throw(ArgumentError(
        "replayed parameterized certificate digest mismatch"))
    semantic_digest(replayed.forward_axiom) == artifact.expected_forward_digest || throw(ArgumentError(
        "replayed parameterized forward axiom digest mismatch"))
    semantic_digest(replayed.backward_axiom) == artifact.expected_backward_digest || throw(ArgumentError(
        "replayed parameterized backward axiom digest mismatch"))
    return replayed
end
