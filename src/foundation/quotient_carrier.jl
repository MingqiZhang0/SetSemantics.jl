# JMC-ST3 Research Candidate: Constructed Quotient Carriers & Canonical Projections
# Internal only (not exported; no public API, proof kernel, binder, or formal
# TheoryBundle wire schema change).
#
# Mathematical contract (`settheory.quotient_carrier.v1`):
# Given:
#   - An admitted carrier A :: AbstractCarrierDeclaration
#   - A portable closed binary relation schema `E_schema`: `∀x∈A, ∀y∈A, E(x, y)`
#   - Admitted/proven evidence in `theory`:
#     1. Reflexivity:         ∀x∈A, E(x, x)
#     2. Symmetry:            ∀x∈A, ∀y∈A, E(x, y) ⇒ E(y, x)
#     3. Transitivity:        ∀x∈A, ∀y∈A, ∀z∈A, (E(x, y) ∧ E(y, z)) ⇒ E(x, z)
#     4. Equality compat:     ∀x∈A, ∀y∈A, x =_A y ⇒ E(x, y)
#
# Construction (reusing Parameterized Bounded Separation + Functional Replacement + Extensionality):
#   1. Forms the parameterized equivalence-class family:
#        a ∈ A  |->  [a]_E = { x ∈ A : E(x, a) }
#      via `_build_parameterized_separation_family` (two-level de Bruijn scope,
#      does NOT require full Powerset).
#   2. Collects the quotient carrier `Q = A / E = { [a]_E : a ∈ A }` as a
#      foundation-constructed carrier with certified extensional equality
#      (`_EQ_FOUNDATION_EXTENSIONAL`, because elements of Q are equivalence classes / sets).
#   3. Admits canonical projection `q : A → Q` (`MapDeclaration`, total & respectful).
#   4. Admits foundation-certified defining extension axioms (explicitly NOT KernelChecked):
#      - Surjectivity:    ∀c∈Q, ∃a∈A, q(a) =_Q c
#      - Kernel forward:  ∀x∈A, ∀y∈A, q(x) =_Q q(y) ⇒ E(x, y)
#      - Kernel backward: ∀x∈A, ∀y∈A, E(x, y) ⇒ q(x) =_Q q(y)
#   5. Empty carrier A is supported without any non-emptiness assumption.

const _QUOTIENT_CARRIER_SPEC_DOMAIN = "SetSemantics/SetTheory/QuotientCarrierSpec/v1"
const _QUOTIENT_CARRIER_PARAM_SCHEMA = "SetSemanticsQuotientCarrierParam"
const _QUOTIENT_CARRIER_PARAM_VERSION = 0x01
const _FOUNDATION_PROVIDER_SCHEMA_QUOTIENT = "quotient_carrier"

# ---------------------------------------------------------------------------
# ST3-A: Equivalence Relation & Equality Compatibility Formulas
# ---------------------------------------------------------------------------

"""Reflexivity: `∀x∈A, E(x, x)`."""
function _quotient_reflexivity_formula(
        A_sym::FormalTerm, A_kind::FormalKind, rel_schema::FormalFormula)
    return forall_in(A_sym; name=:x, kind=A_kind) do x, _
        _instantiate_binary_relation(rel_schema, x, x)
    end
end

"""Symmetry: `∀x∈A, ∀y∈A, E(x, y) ⇒ E(y, x)`."""
function _quotient_symmetry_formula(
        A_sym::FormalTerm, A_kind::FormalKind, rel_schema::FormalFormula)
    return forall_in(A_sym; name=:x, kind=A_kind) do x, ctx_x
        forall_in(A_sym; name=:y, kind=A_kind, context=ctx_x) do y, _
            implies_formula(
                _instantiate_binary_relation(rel_schema, x, y),
                _instantiate_binary_relation(rel_schema, y, x))
        end
    end
end

"""Transitivity: `∀x∈A, ∀y∈A, ∀z∈A, (E(x, y) ∧ E(y, z)) ⇒ E(x, z)`."""
function _quotient_transitivity_formula(
        A_sym::FormalTerm, A_kind::FormalKind, rel_schema::FormalFormula)
    return forall_in(A_sym; name=:x, kind=A_kind) do x, ctx_x
        forall_in(A_sym; name=:y, kind=A_kind, context=ctx_x) do y, ctx_xy
            forall_in(A_sym; name=:z, kind=A_kind, context=ctx_xy) do z, _
                implies_formula(
                    and_formula(
                        _instantiate_binary_relation(rel_schema, x, y),
                        _instantiate_binary_relation(rel_schema, y, z)),
                    _instantiate_binary_relation(rel_schema, x, z))
            end
        end
    end
end

"""Setoid equality compatibility: `∀x∈A, ∀y∈A, x =_A y ⇒ E(x, y)`."""
function _quotient_eq_compat_formula(
        A_sym::FormalTerm, A_kind::FormalKind, rel_schema::FormalFormula)
    return forall_in(A_sym; name=:x, kind=A_kind) do x, ctx_x
        forall_in(A_sym; name=:y, kind=A_kind, context=ctx_x) do y, ctx_xy
            implies_formula(
                element_equality_formula(A_sym, x, y; formation_context=ctx_xy),
                _instantiate_binary_relation(rel_schema, x, y))
        end
    end
end

# ---------------------------------------------------------------------------
# ST3-D: Canonical Projection Defining Extension Formulas
# ---------------------------------------------------------------------------

"""Surjectivity: `∀c∈Q, ∃a∈A, q(a) =_Q c`."""
function _quotient_surjectivity_formula(
        A_sym::FormalTerm, A_kind::FormalKind,
        Q_sym::FormalTerm, Q_kind::FormalKind,
        q_sym::FormalTerm)
    return forall_in(Q_sym; name=:c, kind=Q_kind) do c, ctx_c
        exists_in(A_sym; name=:a, kind=A_kind, context=ctx_c) do a, ctx_ca
            element_equality_formula(Q_sym, apply_term(q_sym, a; context=ctx_ca), c; formation_context=ctx_ca)
        end
    end
end

"""Kernel forward (equality reflection): `∀x∈A, ∀y∈A, q(x) =_Q q(y) ⇒ E(x, y)`."""
function _quotient_kernel_fwd_formula(
        A_sym::FormalTerm, A_kind::FormalKind,
        Q_sym::FormalTerm, q_sym::FormalTerm,
        rel_schema::FormalFormula)
    return forall_in(A_sym; name=:x, kind=A_kind) do x, ctx_x
        forall_in(A_sym; name=:y, kind=A_kind, context=ctx_x) do y, ctx_xy
            implies_formula(
                element_equality_formula(Q_sym,
                    apply_term(q_sym, x; context=ctx_xy),
                    apply_term(q_sym, y; context=ctx_xy);
                    formation_context=ctx_xy),
                _instantiate_binary_relation(rel_schema, x, y))
        end
    end
end

"""Kernel backward (equality reflection): `∀x∈A, ∀y∈A, E(x, y) ⇒ q(x) =_Q q(y)`."""
function _quotient_kernel_bwd_formula(
        A_sym::FormalTerm, A_kind::FormalKind,
        Q_sym::FormalTerm, q_sym::FormalTerm,
        rel_schema::FormalFormula)
    return forall_in(A_sym; name=:x, kind=A_kind) do x, ctx_x
        forall_in(A_sym; name=:y, kind=A_kind, context=ctx_x) do y, ctx_xy
            implies_formula(
                _instantiate_binary_relation(rel_schema, x, y),
                element_equality_formula(Q_sym,
                    apply_term(q_sym, x; context=ctx_xy),
                    apply_term(q_sym, y; context=ctx_xy);
                    formation_context=ctx_xy))
        end
    end
end

# ---------------------------------------------------------------------------
# Specification & Certificate Types
# ---------------------------------------------------------------------------

struct _QuotientCarrierSpec
    parent_digest::SemanticDigest
    foundation_digest::SemanticDigest
    support_carrier_ref::DeclarationRef
    element_kind::FormalKind
    relation_schema::FormalFormula
    refl_evidence_ref::DeclarationRef
    sym_evidence_ref::DeclarationRef
    trans_evidence_ref::DeclarationRef
    eq_compat_evidence_ref::DeclarationRef
    equality_interpretation::_RIFEqualityInterpretationID
    dependency_refs::Tuple{Vararg{DeclarationRef}}
    digest::SemanticDigest

    function _QuotientCarrierSpec(
            parent_digest::SemanticDigest,
            foundation_digest::SemanticDigest,
            support_carrier_ref::DeclarationRef,
            element_kind::FormalKind,
            relation_schema::FormalFormula,
            refl_evidence_ref::DeclarationRef,
            sym_evidence_ref::DeclarationRef,
            trans_evidence_ref::DeclarationRef,
            eq_compat_evidence_ref::DeclarationRef,
            equality_interpretation::_RIFEqualityInterpretationID,
            dependency_refs::Tuple{Vararg{DeclarationRef}})
        canon_deps = _canonical_refs((
            support_carrier_ref,
            refl_evidence_ref, sym_evidence_ref,
            trans_evidence_ref, eq_compat_evidence_ref,
            dependency_refs...))
        d = _hash_fields(_QUOTIENT_CARRIER_SPEC_DOMAIN,
            parent_digest.hex,
            foundation_digest.hex,
            support_carrier_ref.semantic_id, support_carrier_ref.digest.hex,
            string(element_kind),
            semantic_digest(relation_schema).hex,
            refl_evidence_ref.semantic_id, refl_evidence_ref.digest.hex,
            sym_evidence_ref.semantic_id, sym_evidence_ref.digest.hex,
            trans_evidence_ref.semantic_id, trans_evidence_ref.digest.hex,
            eq_compat_evidence_ref.semantic_id, eq_compat_evidence_ref.digest.hex,
            equality_interpretation.id,
            _refs_digest("SetSemantics/QuotientCarrierDeps/v1", canon_deps).hex)
        return new(parent_digest, foundation_digest,
            support_carrier_ref, element_kind, relation_schema,
            refl_evidence_ref, sym_evidence_ref, trans_evidence_ref, eq_compat_evidence_ref,
            equality_interpretation, canon_deps, d)
    end
end

struct _QuotientCarrierCertificate
    capability::_FoundationCapabilitySpec
    spec::_QuotientCarrierSpec
    origin_descriptor::_CarrierOriginDescriptor
    carrier_ref::DeclarationRef
    projection_map_ref::DeclarationRef
    surjectivity_axiom_ref::DeclarationRef
    kernel_fwd_axiom_ref::DeclarationRef
    kernel_bwd_axiom_ref::DeclarationRef
    class_family_digest::SemanticDigest
    digest::SemanticDigest
end

# ---------------------------------------------------------------------------
# Spec Builder (ST3-A + ST3-B)
# ---------------------------------------------------------------------------

function _build_quotient_carrier_spec(
        theory::TheorySnapshot,
        support_decl::AbstractCarrierDeclaration,
        relation_schema::FormalFormula,
        refl_ref::DeclarationRef,
        sym_ref::DeclarationRef,
        trans_ref::DeclarationRef,
        eq_compat_ref::DeclarationRef;
        equality_interpretation::_RIFEqualityInterpretationID=_EQ_FOUNDATION_EXTENSIONAL)
    verify_carrier_in_theory(theory, support_decl)
    A_sym = formal_symbol(support_decl)
    A_kind = element_kind(support_decl)

    _verify_binary_relation_schema(relation_schema, A_sym, A_kind, A_sym, A_kind)

    # ST3-A: Strictly verify reflexivity, symmetry, transitivity, and setoid compatibility
    _verify_evidence_statement(theory, refl_ref,
        _quotient_reflexivity_formula(A_sym, A_kind, relation_schema), "equivalence reflexivity")
    _verify_evidence_statement(theory, sym_ref,
        _quotient_symmetry_formula(A_sym, A_kind, relation_schema), "equivalence symmetry")
    _verify_evidence_statement(theory, trans_ref,
        _quotient_transitivity_formula(A_sym, A_kind, relation_schema), "equivalence transitivity")
    _verify_evidence_statement(theory, eq_compat_ref,
        _quotient_eq_compat_formula(A_sym, A_kind, relation_schema), "setoid equality compatibility")

    # Dependency closure over all symbols referenced in relation_schema
    sup_ref = declaration_ref(support_decl)
    dep_refs = DeclarationRef[sup_ref, refl_ref, sym_ref, trans_ref, eq_compat_ref]
    for id in sort!(collect(declaration_ids(relation_schema)))
        found = nothing
        for e in theory_entries(theory)
            if semantic_id(e.declaration) == id
                found = declaration_ref(e.declaration)
                break
            end
        end
        found === nothing && throw(ArgumentError(
            "quotient relation schema dependency $id is not admitted in theory"))
        push!(dep_refs, found)
    end

    return _QuotientCarrierSpec(
        theory.digest, theory.profile.digest,
        sup_ref, ObjectKind, relation_schema,
        refl_ref, sym_ref, trans_ref, eq_compat_ref,
        equality_interpretation, _canonical_refs(dep_refs))
end

# ---------------------------------------------------------------------------
# Canonical Parameter Encoding & Issuer Payload Verifier
# ---------------------------------------------------------------------------

function _encode_quotient_carrier_spec(spec::_QuotientCarrierSpec)
    rel_bytes = _encode_canonical_guard(spec.relation_schema)
    io = IOBuffer()
    _wstr(io, _QUOTIENT_CARRIER_PARAM_SCHEMA)
    _wbyte(io, _QUOTIENT_CARRIER_PARAM_VERSION)
    _wstr(io, spec.support_carrier_ref.semantic_id)
    _wstr(io, spec.support_carrier_ref.digest.hex)
    _wkind(io, spec.element_kind)
    _wu32(io, length(rel_bytes))
    write(io, rel_bytes)
    _wstr(io, spec.refl_evidence_ref.semantic_id)
    _wstr(io, spec.refl_evidence_ref.digest.hex)
    _wstr(io, spec.sym_evidence_ref.semantic_id)
    _wstr(io, spec.sym_evidence_ref.digest.hex)
    _wstr(io, spec.trans_evidence_ref.semantic_id)
    _wstr(io, spec.trans_evidence_ref.digest.hex)
    _wstr(io, spec.eq_compat_evidence_ref.semantic_id)
    _wstr(io, spec.eq_compat_evidence_ref.digest.hex)
    _wstr(io, spec.equality_interpretation.id)
    return take!(io)
end

function _quotient_carrier_param_artifact(
        theory::TheorySnapshot,
        spec::_QuotientCarrierSpec,
        cap::_FoundationCapabilitySpec;
        issuer_refs::Tuple{Vararg{DeclarationRef}}=spec.dependency_refs)
    payload = _encode_quotient_carrier_spec(spec)
    return _OriginParameterArtifact(
        cap.issuer_spec.schema,
        cap.issuer_spec.version,
        payload,
        spec.dependency_refs,
        _canonical_refs(issuer_refs))
end

function _quotient_carrier_payload_verifier(descriptor::_CarrierOriginDescriptor)
    payload = _parameter_payload(descriptor.parameter)
    limits = ReplayLimits()
    reader = _reader(payload, limits)
    schema = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    schema == _QUOTIENT_CARRIER_PARAM_SCHEMA || return (ok=false, extracted_refs=())
    ver = try _rbyte(reader) catch; return (ok=false, extracted_refs=()) end
    ver == _QUOTIENT_CARRIER_PARAM_VERSION || return (ok=false, extracted_refs=())
    sup_id = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    sup_hex = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    el_kind = try _rkind(reader) catch; return (ok=false, extracted_refs=()) end
    rel_len = try _ru32(reader) catch; return (ok=false, extracted_refs=()) end
    length(reader.bytes) - reader.position + 1 >= rel_len || return (ok=false, extracted_refs=())
    rel_bytes = reader.bytes[reader.position:(reader.position + rel_len - 1)]
    reader.position += rel_len
    refl_id = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    refl_hex = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    sym_id = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    sym_hex = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    trans_id = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    trans_hex = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    compat_id = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    compat_hex = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    eq_id = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    reader.position == length(reader.bytes) + 1 || return (ok=false, extracted_refs=())

    el_kind === descriptor.element_kind || return (ok=false, extracted_refs=())
    eq_id == descriptor.equality_interpretation.id || return (ok=false, extracted_refs=())
    rel_schema = try _parse_canonical_guard(rel_bytes; limits=limits) catch; return (ok=false, extracted_refs=()) end
    is_portable(rel_schema) && is_closed(rel_schema) || return (ok=false, extracted_refs=())

    core_id_map = Dict(ref.semantic_id => ref for ref in descriptor.parameter.core_refs)
    for (id, hex) in ((sup_id, sup_hex), (refl_id, refl_hex), (sym_id, sym_hex),
                      (trans_id, trans_hex), (compat_id, compat_hex))
        haskey(core_id_map, id) && core_id_map[id].digest.hex == hex ||
            return (ok=false, extracted_refs=())
    end
    extracted = _canonical_refs((
        core_id_map[sup_id], core_id_map[refl_id], core_id_map[sym_id],
        core_id_map[trans_id], core_id_map[compat_id]))
    return (ok=true, extracted_refs=extracted)
end

# ---------------------------------------------------------------------------
# ST3 Provider Registration
# ---------------------------------------------------------------------------

"""Extend the ST2 foundation provider bundle with the ST3 research candidate
capability `settheory.quotient_carrier.v1`."""
function _st3_set_theory_provider(foundation_digest::SemanticDigest=_SEMANTIC_SET_CORE_DIGEST)
    base = _st2_set_theory_provider()
    trust_digest = _hash_fields("SetSemantics/SetTheory/TrustProfile/v1",
        foundation_digest.hex, "ConstructiveSetTheory.QuotientCarrier.v1")
    spec_q = _OriginIssuerSpec(foundation_digest, _FOUNDATION_PROVIDER_ISSUER_ID,
        _FOUNDATION_PROVIDER_SCHEMA_QUOTIENT, 1)
    cap_q = _FoundationCapabilitySpec(
        foundation_digest,
        "ConstructiveSetTheory.QuotientCarrier.v1",
        "settheory.quotient_carrier.v1",
        1,
        :QuotientCarrier,
        :STRICT_UNIQUE_EXISTENCE,
        (:BoundedSeparation, :ParameterizedSeparation, :FunctionalReplacement, :Extensionality),
        _EQ_FOUNDATION_EXTENSIONAL,
        spec_q,
        trust_digest)
    cap_reg = _FoundationCapabilityRegistry((base.capabilities.specs..., cap_q))
    issuer_reg = _ClosedIssuerRegistry((
        base.issuers.entries...,
        _RegisteredIssuerEntry(cap_q.issuer_spec, cap_q.capability_id, "3.0.0",
            trust_digest, _quotient_carrier_payload_verifier),
    ))
    return (capabilities=cap_reg, issuers=issuer_reg)
end

# ---------------------------------------------------------------------------
# ST3-B/C/D: Admission of Constructed Quotient Carrier Q = A / E & Projection q
# ---------------------------------------------------------------------------

"""Certify and admit the constructed quotient carrier `Q = A / E` together with
canonical total respectful projection `q : A → Q` and foundation-certified
defining extension axioms (`surjectivity`, `kernel_fwd`, `kernel_bwd`)."""
function _admit_quotient_carrier(
        theory::TheorySnapshot,
        spec::_QuotientCarrierSpec,
        cap_registry::_FoundationCapabilityRegistry,
        issuer_registry::_ClosedIssuerRegistry,
        capability_id::AbstractString,
        declaration_key::AbstractString;
        display_name::AbstractString=declaration_key,
        proj_key::AbstractString="$(declaration_key)_proj",
        proj_name::AbstractString="$(display_name)_Proj",
        obligations_fn=nothing)
    cap = _lookup_foundation_capability(cap_registry, capability_id, theory.profile.digest)
    cap === nothing && throw(ArgumentError(
        "foundation capability $capability_id is not enabled for this foundation"))
    cap.active || throw(ArgumentError(
        "foundation capability $capability_id is inactive or revoked"))
    cap.construction_kind === :QuotientCarrier || throw(ArgumentError(
        "capability $capability_id has construction_kind=$(cap.construction_kind), not :QuotientCarrier"))
    cap.contract_mode === :STRICT_UNIQUE_EXISTENCE || throw(ArgumentError(
        "quotient carrier requires :STRICT_UNIQUE_EXISTENCE contract mode"))
    for req in (:BoundedSeparation, :ParameterizedSeparation, :FunctionalReplacement, :Extensionality)
        req in cap.axiom_rules || throw(ArgumentError(
            "quotient carrier requires axiom rule $req"))
    end
    spec.equality_interpretation == cap.equality_interpretation || throw(ArgumentError(
        "quotient carrier spec equality interpretation does not match capability"))

    issuer_entry = _lookup_issuer_entry(issuer_registry, cap.issuer_spec)
    issuer_entry === nothing && throw(ArgumentError(
        "capability issuer spec is not registered in issuer registry"))
    issuer_entry.active || throw(ArgumentError(
        "capability issuer entry is inactive or revoked"))
    issuer_entry.capability_id == cap.capability_id || throw(ArgumentError(
        "issuer registry capability_id mismatch"))
    issuer_entry.trust_profile_digest == cap.trust_profile_digest || throw(ArgumentError(
        "issuer registry trust_profile_digest mismatch"))
    issuer_entry.verifier === _quotient_carrier_payload_verifier || throw(ArgumentError(
        "issuer registry verifier does not match quotient carrier verifier"))

    spec.foundation_digest == theory.profile.digest || throw(ArgumentError(
        "quotient carrier spec foundation digest mismatch"))
    spec.parent_digest == theory.digest || throw(ArgumentError(
        "quotient carrier spec parent theory digest mismatch"))

    support_decl = _entry_for(theory, spec.support_carrier_ref).declaration
    _is_set_declaration(support_decl) || throw(ArgumentError("support is not an admitted carrier"))
    A_sym = formal_symbol(support_decl)
    A_kind = element_kind(support_decl)

    # Re-verify all 4 equivalence/compatibility evidence statements in `theory` (defense in depth)
    _verify_evidence_statement(theory, spec.refl_evidence_ref,
        _quotient_reflexivity_formula(A_sym, A_kind, spec.relation_schema), "equivalence reflexivity")
    _verify_evidence_statement(theory, spec.sym_evidence_ref,
        _quotient_symmetry_formula(A_sym, A_kind, spec.relation_schema), "equivalence symmetry")
    _verify_evidence_statement(theory, spec.trans_evidence_ref,
        _quotient_transitivity_formula(A_sym, A_kind, spec.relation_schema), "equivalence transitivity")
    _verify_evidence_statement(theory, spec.eq_compat_evidence_ref,
        _quotient_eq_compat_formula(A_sym, A_kind, spec.relation_schema), "setoid equality compatibility")

    # ST3-B: Form parameterized equivalence class family [a]_E = {x ∈ A : E(x, a)}
    class_family = _build_parameterized_separation_family(
        theory, support_decl, support_decl,
        (a, x, _ctx) -> _instantiate_binary_relation(spec.relation_schema, x, a);
        equality_interpretation=spec.equality_interpretation,
        respectfulness_basis=:admitted_relation_and_extensionality)

    assumptions = AdmissionAssumptionRef[]
    for ref in spec.dependency_refs
        append!(assumptions, _collect_entry_assumptions(theory, ref))
    end
    canon_assumps = Tuple(sort!(unique!(assumptions);
        by=a -> (a.entry_digest.hex, a.label, a.digest.hex)))

    qual = _QualifiedFamilyRecord(
        :quotient_equivalence_classes,
        spec.support_carrier_ref,
        A_sym,
        spec.element_kind,
        spec.equality_interpretation,
        :parameterized_separation_functional_replacement_extensionality,
        spec.dependency_refs,
        canon_assumps,
        nothing,
        false)

    param = _quotient_carrier_param_artifact(theory, spec, cap; issuer_refs=spec.dependency_refs)
    orig_desc = _CarrierOriginDescriptor(
        theory.digest, theory.profile.digest, cap.issuer_spec,
        spec.element_kind, cap.equality_interpretation, param, declaration_key;
        provenance=_FOUNDATION_CONSTRUCTED_CARRIER)
    receipt = _verify_carrier_origin(issuer_registry, orig_desc)
    origin_id = _structural_origin_id(orig_desc)

    fc_digest = _hash_fields(_FOUNDATION_CONSTRUCTION_DOMAIN,
        cap.digest.hex, theory.digest.hex, origin_id.hex, receipt.digest.hex,
        spec.digest.hex,
        string(qual.family_class), string(qual.respectfulness_basis),
        _refs_digest("SetSemantics/FoundationPremiseRefs/v1", qual.premise_refs).hex)
    basis_digest = _foundation_existence_basis_digest(
        origin_id, theory.profile.digest, theory.digest,
        cap.capability_id, cap.digest, cap.construction_kind, cap.contract_mode,
        cap.axiom_rules, cap.equality_interpretation,
        qual.premise_refs, qual.premise_assumptions, fc_digest)
    basis = _FoundationDerivedExistenceBasis(
        origin_id, theory.profile.digest, theory.digest,
        cap.capability_id, cap.digest, cap.construction_kind, cap.contract_mode,
        cap.axiom_rules, cap.equality_interpretation,
        qual.premise_refs, qual.premise_assumptions, fc_digest,
        basis_digest, _EXISTENCE_BASIS_SEAL)

    # ST3-C: Admit constructed carrier Q = A / E
    cand_Q = _constructed_carrier_candidate(theory, orig_desc, display_name)
    obs_Q = if obligations_fn === nothing
        Tuple(assume_obligation(theory, cand_Q, label)
            for (label, _) in required_obligations(theory, cand_Q))
    else
        obligations_fn(theory, cand_Q)
    end
    t1, q_carrier = _admit_constructed_carrier(
        theory, orig_desc, receipt, basis, obs_Q, issuer_registry;
        display_name=String(display_name), cap_registry=cap_registry)

    Q_sym = formal_symbol(q_carrier)
    Q_kind = element_kind(q_carrier)

    # ST3-D: Admit canonical projection q : A → Q (MapDeclaration, total & respectful)
    proj_cand = map_candidate(t1, String(proj_key), String(proj_name),
        support_decl, support_decl, q_carrier)
    proj_obls = Tuple(assume_obligation(t1, proj_cand, lbl)
                      for (lbl, _) in required_obligations(t1, proj_cand))
    t2, proj_map = admit_mathematical(t1, proj_cand, proj_obls)
    proj_resp_ref = only(filter(r -> r.label == "map.respectfulness",
        admission_assumption_refs(t2, proj_map)))
    q_sym = formal_symbol(proj_map)

    # Foundation-certified defining extension axioms (explicitly NOT KernelChecked)
    surj_f = _quotient_surjectivity_formula(A_sym, A_kind, Q_sym, Q_kind, q_sym)
    t3, surj_ax = declare_axiom(
        t2, "$(declaration_key)_surjective", "$(display_name) Surjectivity", surj_f)

    kfwd_f = _quotient_kernel_fwd_formula(A_sym, A_kind, Q_sym, q_sym, spec.relation_schema)
    t4, kfwd_ax = declare_axiom(
        t3, "$(declaration_key)_kernel_fwd", "$(display_name) Kernel Forward", kfwd_f)

    kbwd_f = _quotient_kernel_bwd_formula(A_sym, A_kind, Q_sym, q_sym, spec.relation_schema)
    t5, kbwd_ax = declare_axiom(
        t4, "$(declaration_key)_kernel_bwd", "$(display_name) Kernel Backward", kbwd_f)

    cert_digest = _hash_fields("SetSemantics/QuotientCarrierCert/v1",
        cap.capability_id, spec.digest.hex,
        origin_id.hex,
        q_carrier.semantic_id, q_carrier.digest.hex,
        proj_map.semantic_id, proj_map.digest.hex,
        surj_ax.semantic_id, kfwd_ax.semantic_id, kbwd_ax.semantic_id,
        class_family.digest.hex)

    cert = _QuotientCarrierCertificate(
        cap, spec, orig_desc,
        declaration_ref(q_carrier), declaration_ref(proj_map),
        declaration_ref(surj_ax), declaration_ref(kfwd_ax), declaration_ref(kbwd_ax),
        class_family.digest, cert_digest)

    return (
        theory = t5,
        carrier = q_carrier,
        proj_map = proj_map,
        proj_resp_ref = proj_resp_ref,
        surjectivity_axiom = surj_ax,
        kernel_fwd_axiom = kfwd_ax,
        kernel_bwd_axiom = kbwd_ax,
        class_family = class_family,
        certificate = cert,
        spec = spec,
    )
end
