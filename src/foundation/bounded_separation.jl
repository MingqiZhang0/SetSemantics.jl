# JMC-ST0 Research Candidate: Standalone Bounded Separation (Setoid Subobject)
# Internal only (not exported; no public API, proof kernel, binder, or formal
# TheoryBundle wire schema change).
#
# Mathematical contract:
# Given an admitted support carrier A (SetDeclaration or _ConstructedCarrierDeclaration),
# a well-formed portable predicate P(x) (with BV0 = x : element_kind(A) and no other
# free variables), and admitted equality-compatibility evidence:
#     ∀x∈A, ∀y∈A, (P(x) ∧ x =_A y) ⇒ P(y)
# the reviewed foundation capability `settheory.bounded_separation.v1` constructs:
#   1. Constructed carrier B = {x ∈ A : P(x)} (`_ConstructedCarrierDeclaration`)
#      with `_FoundationDerivedExistenceBasis` (:BoundedSeparation, :EXACT_SEPARATION,
#      axiom_rules=(:BoundedSeparation, :Extensionality)).
#   2. Canonical inclusion map ι : B → A (`MapDeclaration`, total & respectful).
#   3. Foundation-certified defining extension axioms (explicitly NOT KernelChecked):
#      - Soundness:           ∀b∈B, P(ι(b))
#      - Completeness:        ∀a∈A, P(a) ⇒ ∃b∈B, ι(b) =_A a
#      - Equality reflection: ∀b∈B, ∀c∈B, ι(b) =_A ι(c) ⇒ b =_B c
#      (Respectfulness ∀b,c∈B, b =_B c ⇒ ι(b) =_A ι(c) is ι's map.respectfulness.)

const _BOUNDED_SEP_SPEC_DOMAIN = "SetSemantics/SetTheory/BoundedSeparationSpec/v1"
const _BOUNDED_SEP_PARAM_SCHEMA = "SetSemanticsBoundedSeparationParam"
const _BOUNDED_SEP_PARAM_VERSION = 0x01
const _BOUNDED_SEP_REPLAY_SCHEMA = "SetSemanticsBoundedSeparationReplay"
const _BOUNDED_SEP_REPLAY_VERSION = 0x01
const _FOUNDATION_PROVIDER_SCHEMA_BOUNDED_SEP = "bounded_separation"

# ---------------------------------------------------------------------------
# ST0-B/C: Predicate Compatibility & Bounded Separation Specification
# ---------------------------------------------------------------------------

"""Build the setoid equality-compatibility formula for predicate `pred` (BV0 = x)
over support carrier `A_sym`:
    ∀x∈A, ∀y∈A, (P(x) ∧ x =_A y) ⇒ P(y)
"""
function _bounded_separation_compatibility_formula(
        A_sym::FormalTerm, el_kind::FormalKind, pred::FormalFormula)
    return forall_in(A_sym; name=:x, kind=el_kind) do x, ctx_x
        forall_in(A_sym; name=:y, kind=el_kind, context=ctx_x) do y, ctx_xy
            px = _st2_subst_formula(pred, FormalTerm[x], 0)
            py = _st2_subst_formula(pred, FormalTerm[y], 0)
            eq_xy = element_equality_formula(A_sym, x, y; formation_context=ctx_xy)
            implies_formula(and_formula(px, eq_xy), py)
        end
    end
end

"""Build the soundness formula for `(B, ι : B → A)` and predicate `pred` (BV0 = x):
    ∀b∈B, P(ι(b))
"""
function _bounded_separation_soundness_formula(
        B_sym::FormalTerm, el_kind::FormalKind, iota_sym::FormalTerm, pred::FormalFormula)
    return forall_in(B_sym; name=:b, kind=el_kind) do b, ctx_b
        ib = apply_term(iota_sym, b; context=ctx_b)
        _st2_subst_formula(pred, FormalTerm[ib], 0)
    end
end

"""Build the completeness formula for `(B, ι : B → A)` and predicate `pred` (BV0 = x):
    ∀a∈A, P(a) ⇒ ∃b∈B, ι(b) =_A a
"""
function _bounded_separation_completeness_formula(
        A_sym::FormalTerm, B_sym::FormalTerm, el_kind::FormalKind,
        iota_sym::FormalTerm, pred::FormalFormula)
    return forall_in(A_sym; name=:a, kind=el_kind) do a, ctx_a
        pa = _st2_subst_formula(pred, FormalTerm[a], 0)
        ex_b = exists_in(B_sym; name=:b, kind=el_kind, context=ctx_a) do b, ctx_ab
            ib = apply_term(iota_sym, b; context=ctx_ab)
            element_equality_formula(A_sym, ib, a; formation_context=ctx_ab)
        end
        implies_formula(pa, ex_b)
    end
end

"""Build the equality-reflection formula for `(B, ι : B → A)`:
    ∀b∈B, ∀c∈B, ι(b) =_A ι(c) ⇒ b =_B c
"""
function _bounded_separation_eq_reflection_formula(
        A_sym::FormalTerm, B_sym::FormalTerm, el_kind::FormalKind, iota_sym::FormalTerm)
    return forall_in(B_sym; name=:b, kind=el_kind) do b, ctx_b
        forall_in(B_sym; name=:c, kind=el_kind, context=ctx_b) do c, ctx_bc
            ib = apply_term(iota_sym, b; context=ctx_bc)
            ic = apply_term(iota_sym, c; context=ctx_bc)
            implies_formula(
                element_equality_formula(A_sym, ib, ic; formation_context=ctx_bc),
                element_equality_formula(B_sym, b, c; formation_context=ctx_bc))
        end
    end
end

"""Verify that `pred` belongs to the CZF Δ₀ (bounded-quantifier, intuitionistic)
fragment over `theory`: portable, only BV0 free with `element_kind(support_decl)`,
and every subformula is a bounded-quantifier or atomic/propositional SS formula."""
function _verify_bounded_czf_predicate(pred::FormalFormula, el_kind::FormalKind)
    is_portable(pred) || throw(ArgumentError("bounded separation predicate must be portable"))
    _check_bound_kinds(pred, (el_kind,))
    _check_only_bvs_free(pred, 0, "bounded separation predicate")
    stack = FormalFormula[pred]
    while !isempty(stack)
        f = pop!(stack)
        if f isa BottomFormula || f isa MembershipFormula || f isa SubsetFormula ||
                f isa ElementEqualityFormula || f isa RelationFormula
            continue
        elseif f isa AndFormula || f isa OrFormula
            push!(stack, f.left)
            push!(stack, f.right)
        elseif f isa ImpliesFormula
            push!(stack, f.antecedent)
            push!(stack, f.consequent)
        elseif f isa ForAllInFormula || f isa ExistsInFormula
            # All SS quantifiers are syntactically bounded by a SetKind term (Δ₀ in CZF).
            push!(stack, f.body)
        else
            throw(ArgumentError(
                "predicate formula node $(typeof(f)) is outside the CZF Δ₀ bounded separation fragment"))
        end
    end
    return nothing
end

"""Validated specification for standalone Bounded Separation `B = {x ∈ A : P(x)}`."""
struct _BoundedSeparationSpec
    parent_digest::SemanticDigest
    foundation_digest::SemanticDigest
    support_carrier_ref::DeclarationRef
    element_kind::FormalKind
    predicate::FormalFormula
    equality_interpretation::_RIFEqualityInterpretationID
    compatibility_evidence_ref::DeclarationRef
    dependency_refs::Tuple{Vararg{DeclarationRef}}
    digest::SemanticDigest

    function _BoundedSeparationSpec(
            parent_digest::SemanticDigest,
            foundation_digest::SemanticDigest,
            support_carrier_ref::DeclarationRef,
            element_kind::FormalKind,
            predicate::FormalFormula,
            equality_interpretation::_RIFEqualityInterpretationID,
            compatibility_evidence_ref::DeclarationRef,
            dependency_refs::Tuple{Vararg{DeclarationRef}})
        _verify_bounded_czf_predicate(predicate, element_kind)
        canon_deps = _canonical_refs(dependency_refs)
        pred_bytes = _encode_canonical_guard(predicate)
        pred_digest = _digest_bytes(_FOUNDATION_GUARD_DIGEST_DOMAIN, pred_bytes)
        d = _hash_fields(_BOUNDED_SEP_SPEC_DOMAIN,
            parent_digest.hex,
            foundation_digest.hex,
            support_carrier_ref.semantic_id, support_carrier_ref.digest.hex,
            string(element_kind),
            pred_digest.hex,
            equality_interpretation.id,
            compatibility_evidence_ref.semantic_id, compatibility_evidence_ref.digest.hex,
            _refs_digest("SetSemantics/BoundedSepDeps/v1", canon_deps).hex)
        return new(parent_digest, foundation_digest, support_carrier_ref, element_kind,
            predicate, equality_interpretation, compatibility_evidence_ref, canon_deps, d)
    end
end

Base.:(==)(a::_BoundedSeparationSpec, b::_BoundedSeparationSpec) =
    a.parent_digest == b.parent_digest &&
    a.foundation_digest == b.foundation_digest &&
    a.support_carrier_ref == b.support_carrier_ref &&
    a.element_kind === b.element_kind &&
    _ir_equal(a.predicate, b.predicate) &&
    a.equality_interpretation == b.equality_interpretation &&
    a.compatibility_evidence_ref == b.compatibility_evidence_ref &&
    a.dependency_refs == b.dependency_refs &&
    a.digest == b.digest

function _verify_compatibility_evidence(
        theory::TheorySnapshot,
        support_decl::AbstractDeclaration,
        pred::FormalFormula,
        compat_ev::AbstractDeclaration)
    (compat_ev isa Theorem || compat_ev isa Axiom) || throw(ArgumentError(
        "predicate compatibility evidence must be an admitted Theorem or Axiom"))
    ref = declaration_ref(compat_ev)
    looked_up = lookup(theory, ref)
    looked_up == compat_ev || throw(ArgumentError(
        "predicate compatibility evidence is not admitted in the provided TheorySnapshot"))
    expected = _bounded_separation_compatibility_formula(
        formal_symbol(support_decl), element_kind(support_decl), pred)
    canonicalize(statement(compat_ev)) == canonicalize(expected) || throw(ArgumentError(
        "predicate compatibility evidence statement does not match required setoid compatibility formula"))
    return ref
end

"""Build a `_BoundedSeparationSpec` in `theory` by freezing `predicate_fn(x, ctx)`
into a canonical `FormalFormula` (BV0 = x : element_kind(A)) and verifying
predicate equality-compatibility evidence in `theory`."""
function _build_bounded_separation_spec(
        theory::TheorySnapshot,
        support_decl::AbstractDeclaration,
        predicate_fn::Function,
        compatibility_evidence::AbstractDeclaration;
        equality_interpretation::_RIFEqualityInterpretationID=_EQ_FOUNDATION_EXTENSIONAL)
    support_ref = declaration_ref(support_decl)
    support_entry = _entry_for(theory, support_ref)
    _is_set_declaration(support_entry.declaration) || throw(ArgumentError(
        "support carrier must be an admitted set or constructed carrier"))
    el_kind = element_kind(support_entry.declaration)
    A_sym = formal_symbol(support_entry.declaration)

    # Freeze Julia builder callback into canonical de Bruijn FormalFormula (BV0 = x)
    wrapped = forall_in(A_sym; name=:x, kind=el_kind) do x, ctx_x
        predicate_fn(x, ctx_x)
    end
    _check_research_symbols!(theory, wrapped)
    pred = wrapped.body

    compat_ref = _verify_compatibility_evidence(
        theory, support_entry.declaration, pred, compatibility_evidence)

    dep_refs = DeclarationRef[support_ref, compat_ref]
    for id in sort!(collect(declaration_ids(pred)))
        found = nothing
        for e in theory_entries(theory)
            if semantic_id(e.declaration) == id
                found = declaration_ref(e.declaration)
                break
            end
        end
        found === nothing && throw(ArgumentError(
            "bounded separation predicate dependency $id is not admitted in theory"))
        push!(dep_refs, found)
    end

    return _BoundedSeparationSpec(
        theory.digest, theory.profile.digest,
        support_ref, el_kind, pred,
        equality_interpretation, compat_ref,
        _canonical_refs(dep_refs))
end

# ---------------------------------------------------------------------------
# ST0-D: Canonical Parameter Encoding, Verifier & Provider Registration
# ---------------------------------------------------------------------------

function _encode_bounded_separation_spec(spec::_BoundedSeparationSpec)
    pred_bytes = _encode_canonical_guard(spec.predicate)
    io = IOBuffer()
    _wstr(io, _BOUNDED_SEP_PARAM_SCHEMA)
    _wbyte(io, _BOUNDED_SEP_PARAM_VERSION)
    _wstr(io, spec.support_carrier_ref.semantic_id)
    _wstr(io, spec.support_carrier_ref.digest.hex)
    _wkind(io, spec.element_kind)
    _wu32(io, length(pred_bytes))
    write(io, pred_bytes)
    _wstr(io, spec.equality_interpretation.id)
    _wstr(io, spec.compatibility_evidence_ref.semantic_id)
    _wstr(io, spec.compatibility_evidence_ref.digest.hex)
    return take!(io)
end

function _bounded_separation_param_artifact(
        theory::TheorySnapshot,
        spec::_BoundedSeparationSpec,
        cap::_FoundationCapabilitySpec;
        issuer_refs::Tuple{Vararg{DeclarationRef}}=())
    spec.foundation_digest == theory.profile.digest || throw(ArgumentError(
        "bounded separation spec foundation digest mismatch"))
    spec.parent_digest == theory.digest || throw(ArgumentError(
        "bounded separation spec parent theory digest mismatch"))
    payload = _encode_bounded_separation_spec(spec)
    return _OriginParameterArtifact(cap.issuer_spec.schema, cap.issuer_spec.version,
        payload, spec.dependency_refs, _canonical_refs(issuer_refs))
end

"""Reviewed deterministic verifier for standalone bounded separation payloads."""
function _bounded_separation_payload_verifier(descriptor::_CarrierOriginDescriptor)
    payload = _parameter_payload(descriptor.parameter)
    limits = ReplayLimits()
    reader = _reader(payload, limits)
    schema = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    schema == _BOUNDED_SEP_PARAM_SCHEMA || return (ok=false, extracted_refs=())
    ver = try _rbyte(reader) catch; return (ok=false, extracted_refs=()) end
    ver == _BOUNDED_SEP_PARAM_VERSION || return (ok=false, extracted_refs=())
    sup_id = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    sup_hex = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    el_kind = try _rkind(reader) catch; return (ok=false, extracted_refs=()) end
    pred_len = try _ru32(reader) catch; return (ok=false, extracted_refs=()) end
    length(reader.bytes) - reader.position + 1 >= pred_len || return (ok=false, extracted_refs=())
    pred_bytes = reader.bytes[reader.position:(reader.position + pred_len - 1)]
    reader.position += pred_len
    eq_id = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    compat_id = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    compat_hex = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    reader.position == length(reader.bytes) + 1 || return (ok=false, extracted_refs=())

    el_kind === descriptor.element_kind || return (ok=false, extracted_refs=())
    eq_id == descriptor.equality_interpretation.id || return (ok=false, extracted_refs=())

    pred = try _parse_canonical_guard(pred_bytes; limits=limits) catch
        return (ok=false, extracted_refs=())
    end
    pred === nothing && return (ok=false, extracted_refs=())
    is_portable(pred) || return (ok=false, extracted_refs=())
    try
        _check_bound_kinds(pred, (el_kind,))
        _check_only_bvs_free(pred, 0, "predicate")
    catch
        return (ok=false, extracted_refs=())
    end

    derived_ids = Set{String}(declaration_ids(pred))
    push!(derived_ids, sup_id)
    push!(derived_ids, compat_id)
    core_id_map = Dict(ref.semantic_id => ref for ref in descriptor.parameter.core_refs)
    haskey(core_id_map, sup_id) && core_id_map[sup_id].digest.hex == sup_hex ||
        return (ok=false, extracted_refs=())
    haskey(core_id_map, compat_id) && core_id_map[compat_id].digest.hex == compat_hex ||
        return (ok=false, extracted_refs=())
    extracted = DeclarationRef[]
    for id in sort!(collect(derived_ids))
        haskey(core_id_map, id) || return (ok=false, extracted_refs=())
        push!(extracted, core_id_map[id])
    end
    return (ok=true, extracted_refs=Tuple(extracted))
end

"""Extend the foundation provider bundle with the ST0 research candidate capability
`settheory.bounded_separation.v1`."""
function _st0_set_theory_provider(foundation_digest::SemanticDigest=_SEMANTIC_SET_CORE_DIGEST)
    base = _pc001_set_theory_provider(foundation_digest)
    trust_digest = _hash_fields("SetSemantics/SetTheory/TrustProfile/v1",
        foundation_digest.hex, "ConstructiveSetTheory.BoundedSeparation.v1")
    spec_bs = _OriginIssuerSpec(foundation_digest, _FOUNDATION_PROVIDER_ISSUER_ID,
        _FOUNDATION_PROVIDER_SCHEMA_BOUNDED_SEP, 1)
    cap_bs = _FoundationCapabilitySpec(
        foundation_digest,
        "ConstructiveSetTheory.BoundedSeparation.v1",
        "settheory.bounded_separation.v1",
        1,
        :BoundedSeparation,
        :EXACT_SEPARATION,
        (:BoundedSeparation, :Extensionality),
        _EQ_FOUNDATION_EXTENSIONAL,
        spec_bs,
        trust_digest)
    cap_reg = _FoundationCapabilityRegistry((base.capabilities.specs..., cap_bs))
    issuer_reg = _ClosedIssuerRegistry((
        base.issuers.entries...,
        _RegisteredIssuerEntry(cap_bs.issuer_spec, cap_bs.capability_id, "2.0.0",
            trust_digest, _bounded_separation_payload_verifier),
    ))
    return (capabilities=cap_reg, issuers=issuer_reg)
end

# ---------------------------------------------------------------------------
# ST0-D: Admission of Constructed Carrier B & Canonical Inclusion ι : B → A
# ---------------------------------------------------------------------------

"""Certify and admit the bounded separation subobject `B = {x ∈ A : P(x)}` together
with its canonical inclusion map `ι : B → A` and foundation-certified defining
extension axioms (Soundness, Completeness, Equality Reflection)."""
function _admit_bounded_separation(
        theory::TheorySnapshot,
        spec::_BoundedSeparationSpec,
        cap_registry::_FoundationCapabilityRegistry,
        issuer_registry::_ClosedIssuerRegistry,
        capability_id::AbstractString,
        declaration_key::AbstractString;
        display_name::AbstractString=declaration_key,
        inclusion_key::AbstractString="$(declaration_key)_incl",
        inclusion_name::AbstractString="$(display_name)_Inclusion",
        obligations_fn=nothing)
    cap = _lookup_foundation_capability(cap_registry, capability_id, theory.profile.digest)
    cap === nothing && throw(ArgumentError(
        "foundation capability $capability_id is not enabled for this foundation"))
    cap.active || throw(ArgumentError(
        "foundation capability $capability_id is inactive or revoked"))
    cap.construction_kind === :BoundedSeparation || throw(ArgumentError(
        "capability $capability_id has construction_kind=$(cap.construction_kind), not :BoundedSeparation"))
    cap.contract_mode === :EXACT_SEPARATION || throw(ArgumentError(
        "bounded separation requires :EXACT_SEPARATION contract mode"))
    for req in (:BoundedSeparation, :Extensionality)
        req in cap.axiom_rules || throw(ArgumentError(
            "bounded separation requires axiom rule $req"))
    end
    spec.equality_interpretation == cap.equality_interpretation || throw(ArgumentError(
        "bounded separation spec equality interpretation does not match capability"))

    issuer_entry = _lookup_issuer_entry(issuer_registry, cap.issuer_spec)
    issuer_entry === nothing && throw(ArgumentError(
        "capability issuer spec is not registered in issuer registry"))
    issuer_entry.active || throw(ArgumentError(
        "capability issuer entry is inactive or revoked"))
    issuer_entry.capability_id == cap.capability_id || throw(ArgumentError(
        "issuer registry capability_id mismatch"))
    issuer_entry.trust_profile_digest == cap.trust_profile_digest || throw(ArgumentError(
        "issuer registry trust_profile_digest mismatch"))
    issuer_entry.verifier === _bounded_separation_payload_verifier || throw(ArgumentError(
        "issuer registry verifier does not match bounded separation verifier"))

    spec.foundation_digest == theory.profile.digest || throw(ArgumentError(
        "bounded separation spec foundation digest mismatch"))
    spec.parent_digest == theory.digest || throw(ArgumentError(
        "bounded separation spec parent theory digest mismatch"))

    support_decl = _entry_for(theory, spec.support_carrier_ref).declaration
    _is_set_declaration(support_decl) || throw(ArgumentError("support carrier is not a set"))
    element_kind(support_decl) === spec.element_kind || throw(ArgumentError(
        "support carrier element kind $(element_kind(support_decl)) does not match spec element_kind $(spec.element_kind)"))
    compat_decl = _entry_for(theory, spec.compatibility_evidence_ref).declaration
    _verify_compatibility_evidence(theory, support_decl, spec.predicate, compat_decl)

    A_sym = formal_symbol(support_decl)
    wrapped_pred = _make_forall_in(A_sym, spec.element_kind, spec.predicate)
    _check_research_symbols!(theory, wrapped_pred)

    assumptions = AdmissionAssumptionRef[]
    for ref in spec.dependency_refs
        append!(assumptions, _collect_entry_assumptions(theory, ref))
    end
    canon_assumps = Tuple(sort!(unique!(assumptions);
        by=a -> (a.entry_digest.hex, a.label, a.digest.hex)))

    qual = _QualifiedFamilyRecord(
        :bounded_separation_subobject,
        spec.support_carrier_ref,
        A_sym,
        spec.element_kind,
        spec.equality_interpretation,
        :setoid_compatible_predicate_and_extensionality,
        spec.dependency_refs,
        canon_assumps,
        spec.predicate,
        false)

    param = _bounded_separation_param_artifact(theory, spec, cap;
        issuer_refs=spec.dependency_refs)
    orig_desc = _CarrierOriginDescriptor(
        theory.digest, theory.profile.digest, cap.issuer_spec,
        spec.element_kind, cap.equality_interpretation, param, declaration_key;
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

    # 1. Admit constructed carrier B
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

    # 2. Admit canonical inclusion map ι : B → A (with map.respectfulness)
    cand_iota = map_candidate(t1, inclusion_key, inclusion_name, decl_B, decl_B, support_decl)
    obs_iota = Tuple(assume_obligation(t1, cand_iota, first(o))
        for o in required_obligations(t1, cand_iota))
    t2, iota_decl = admit_mathematical(t1, cand_iota, obs_iota)
    iota_sym = formal_symbol(iota_decl)
    iota_resp_ref = only(filter(r -> r.label == "map.respectfulness",
        admission_assumption_refs(t2, iota_decl)))

    # 3. Admit foundation-certified defining extension axioms for (B, ι)
    sound_f = _bounded_separation_soundness_formula(B_sym, spec.element_kind, iota_sym, spec.predicate)
    comp_f = _bounded_separation_completeness_formula(A_sym, B_sym, spec.element_kind, iota_sym, spec.predicate)
    refl_f = _bounded_separation_eq_reflection_formula(A_sym, B_sym, spec.element_kind, iota_sym)

    t3a, sound_ax = declare_axiom(t2, "$(declaration_key)_sep_sound",
        "$(display_name)_SeparationSoundness", sound_f)
    t3b, comp_ax = declare_axiom(t3a, "$(declaration_key)_sep_complete",
        "$(display_name)_SeparationCompleteness", comp_f)
    t3, eq_refl_ax = declare_axiom(t3b, "$(declaration_key)_sep_eq_refl",
        "$(display_name)_SeparationEqualityReflection", refl_f)

    ext_provenance = (
        authority_class=:FOUNDATION_CERTIFIED_DEFINING_EXTENSION,
        certificate_digest=cert.digest,
        spec_digest=spec.digest,
        carrier_ref=declaration_ref(decl_B),
        support_carrier_ref=spec.support_carrier_ref,
        compatibility_evidence_ref=spec.compatibility_evidence_ref,
        inclusion_map_ref=declaration_ref(iota_decl),
        soundness_axiom_ref=declaration_ref(sound_ax),
        completeness_axiom_ref=declaration_ref(comp_ax),
        equality_reflection_axiom_ref=declaration_ref(eq_refl_ax),
        contract_mode=cap.contract_mode,
        axiom_rules=cap.axiom_rules,
        conservative_extension_basis=:ST0_BOUNDED_SEPARATION_SETOID_SUBOBJECT,
    )

    return (
        theory=t3,
        carrier_theory=t1,
        carrier=decl_B,
        inclusion_map=iota_decl,
        inclusion_resp_ref=iota_resp_ref,
        spec=spec,
        certificate=cert,
        soundness_axiom=sound_ax,
        completeness_axiom=comp_ax,
        equality_reflection_axiom=eq_refl_ax,
        defining_extension_provenance=ext_provenance,
    )
end

# ---------------------------------------------------------------------------
# ST0-H: Isolated Internal Replay Artifact (NOT Formal TheoryBundle)
# ---------------------------------------------------------------------------

"""Encode an isolated ST0 bounded separation replay artifact.
Explicitly NOT a formal `TheoryBundle` wire record."""
function _encode_bounded_separation_replay_artifact(res;
        display_name::AbstractString=res.carrier.display_name,
        inclusion_key::AbstractString=res.inclusion_map.semantic_key,
        inclusion_name::AbstractString=res.inclusion_map.display_name)
    desc_bytes = _encode_carrier_origin_descriptor(res.certificate.origin_descriptor)
    io = IOBuffer()
    _wstr(io, _BOUNDED_SEP_REPLAY_SCHEMA)
    _wbyte(io, _BOUNDED_SEP_REPLAY_VERSION)
    _wstr(io, res.certificate.capability.capability_id)
    _wstr(io, String(display_name))
    _wstr(io, String(inclusion_key))
    _wstr(io, String(inclusion_name))
    _wu32(io, length(desc_bytes))
    write(io, desc_bytes)
    _wstr(io, res.carrier.semantic_id)
    _wstr(io, res.carrier.digest.hex)
    return take!(io)
end

"""Replay an isolated ST0 bounded separation artifact into `parent_theory`,
re-verifying the descriptor, payload, support carrier, compatibility evidence,
and foundation capability from scratch."""
function _replay_bounded_separation(
        parent_theory::TheorySnapshot,
        encoded::AbstractVector{UInt8},
        cap_registry::_FoundationCapabilityRegistry,
        issuer_registry::_ClosedIssuerRegistry;
        limits::ReplayLimits=ReplayLimits())
    reader = _reader(encoded, limits)
    schema = _rstr(reader)
    schema == _BOUNDED_SEP_REPLAY_SCHEMA || throw(PortableArtifactParseError(
        "unexpected bounded separation replay schema: $schema"))
    ver = _rbyte(reader)
    ver == _BOUNDED_SEP_REPLAY_VERSION || throw(PortableArtifactParseError(
        "unexpected bounded separation replay version: $ver"))
    cap_id = _rstr(reader)
    disp_name = _rstr(reader)
    incl_key = _rstr(reader)
    incl_name = _rstr(reader)
    desc_len = _ru32(reader)
    length(reader.bytes) - reader.position + 1 >= desc_len ||
        throw(PortableArtifactParseError("truncated descriptor bytes in replay artifact"))
    desc_bytes = reader.bytes[reader.position:(reader.position + desc_len - 1)]
    reader.position += desc_len
    expected_sem_id = _rstr(reader)
    expected_digest_hex = _rstr(reader)
    _rif_require_exhausted(reader)

    desc = _parse_carrier_origin_descriptor(desc_bytes; limits=limits)
    payload = _parameter_payload(desc.parameter)
    preader = _reader(payload, limits)
    _rstr(preader) == _BOUNDED_SEP_PARAM_SCHEMA || throw(PortableArtifactParseError("bad param schema"))
    _rbyte(preader) == _BOUNDED_SEP_PARAM_VERSION || throw(PortableArtifactParseError("bad param version"))
    sup_id = _rstr(preader)
    sup_hex = _rstr(preader)
    el_kind = _rkind(preader)
    pred_len = _ru32(preader)
    pred_bytes = preader.bytes[preader.position:(preader.position + pred_len - 1)]
    preader.position += pred_len
    eq_id = _rstr(preader)
    compat_id = _rstr(preader)
    compat_hex = _rstr(preader)
    _rif_require_exhausted(preader)

    pred = _parse_canonical_guard(pred_bytes; limits=limits)
    core_map = Dict(ref.semantic_id => ref for ref in desc.parameter.core_refs)
    haskey(core_map, sup_id) && core_map[sup_id].digest.hex == sup_hex ||
        throw(ArgumentError("support carrier ref missing or mismatched in replay artifact"))
    haskey(core_map, compat_id) && core_map[compat_id].digest.hex == compat_hex ||
        throw(ArgumentError("compatibility evidence ref missing or mismatched in replay artifact"))

    spec = _BoundedSeparationSpec(
        parent_theory.digest, parent_theory.profile.digest,
        core_map[sup_id], el_kind, pred,
        _RIFEqualityInterpretationID(eq_id),
        core_map[compat_id],
        desc.parameter.core_refs)

    replayed = _admit_bounded_separation(
        parent_theory, spec, cap_registry, issuer_registry, cap_id, desc.declaration_key;
        display_name=disp_name, inclusion_key=incl_key, inclusion_name=incl_name)

    replayed.carrier.semantic_id == expected_sem_id || throw(ArgumentError(
        "replayed constructed carrier semantic_id mismatch"))
    replayed.carrier.digest.hex == expected_digest_hex || throw(ArgumentError(
        "replayed constructed carrier digest mismatch"))
    return replayed
end
