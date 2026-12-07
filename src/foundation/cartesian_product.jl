# JMC-ST1 Research Candidate: Constructed Cartesian Products (Setoid Product)
# Internal only (not exported; no public API, proof kernel, binder, or formal
# TheoryBundle wire schema change).
#
# Mathematical contract:
# Given two admitted carriers A, B :: AbstractCarrierDeclaration (primitive
# `SetDeclaration` or any foundation-constructed carrier such as ST0 separation
# or ST1 product), the reviewed foundation capability `settheory.cartesian_product.v1`
# (axiom_rules = (:Pairing, :ExactUnion, :BoundedSeparation, :Extensionality),
# intuitionistic CZF/IZF-compatible, NO Choice, NO LEM) constructs:
#   1. Constructed carrier P = A × B (`_ConstructedCarrierDeclaration <: AbstractCarrierDeclaration`)
#      with `_FoundationDerivedExistenceBasis` (:CartesianProduct, :EXACT_PRODUCT).
#   2. Canonical total respectful projection maps:
#      π₁ : P → A,   π₂ : P → B  (`MapDeclaration`).
#   3. Foundation-certified defining extension axioms (explicitly NOT KernelChecked):
#      - Pair existence: ∀a∈A, ∀b∈B, ∃p∈P, π₁(p) =_A a ∧ π₂(p) =_B b
#      - Pair uniqueness (setoid product equality):
#        ∀p∈P, ∀q∈P, (π₁(p) =_A π₁(q) ∧ π₂(p) =_B π₂(q)) ⇒ p =_P q
#      (Forward direction p =_P q ⇒ π₁(p) =_A π₁(q) ∧ π₂(p) =_B π₂(q) follows
#       from π₁, π₂ map.respectfulness.)
#   4. Empty-carrier safe: neither A nor B is assumed nonempty.

const _CARTESIAN_PROD_SPEC_DOMAIN = "SetSemantics/SetTheory/CartesianProductSpec/v1"
const _CARTESIAN_PROD_PARAM_SCHEMA = "SetSemanticsCartesianProductParam"
const _CARTESIAN_PROD_PARAM_VERSION = 0x01
const _FOUNDATION_PROVIDER_SCHEMA_CART_PROD = "cartesian_product"

# ---------------------------------------------------------------------------
# ST1-A/B: Product Formulas & Specification
# ---------------------------------------------------------------------------

"""Build the pair-existence formula for `(P = A × B, π₁ : P → A, π₂ : P → B)`:
    ∀a∈A, ∀b∈B, ∃p∈P, π₁(p) =_A a ∧ π₂(p) =_B b
"""
function _cartesian_product_pair_exists_formula(
        A_sym::FormalTerm, A_kind::FormalKind,
        B_sym::FormalTerm, B_kind::FormalKind,
        P_sym::FormalTerm, P_kind::FormalKind,
        pi1_sym::FormalTerm, pi2_sym::FormalTerm)
    return forall_in(A_sym; name=:a, kind=A_kind) do a, ctx_a
        forall_in(B_sym; name=:b, kind=B_kind, context=ctx_a) do b, ctx_ab
            exists_in(P_sym; name=:p, kind=P_kind, context=ctx_ab) do p, ctx_abp
                and_formula(
                    element_equality_formula(A_sym, apply_term(pi1_sym, p; context=ctx_abp), a;
                        formation_context=ctx_abp),
                    element_equality_formula(B_sym, apply_term(pi2_sym, p; context=ctx_abp), b;
                        formation_context=ctx_abp))
            end
        end
    end
end

"""Build the pair-uniqueness (setoid product equality) formula for `(P = A × B, π₁, π₂)`:
    ∀p∈P, ∀q∈P, (π₁(p) =_A π₁(q) ∧ π₂(p) =_B π₂(q)) ⇒ p =_P q
"""
function _cartesian_product_pair_unique_formula(
        A_sym::FormalTerm, B_sym::FormalTerm,
        P_sym::FormalTerm, P_kind::FormalKind,
        pi1_sym::FormalTerm, pi2_sym::FormalTerm)
    return forall_in(P_sym; name=:p, kind=P_kind) do p, ctx_p
        forall_in(P_sym; name=:q, kind=P_kind, context=ctx_p) do q, ctx_pq
            implies_formula(
                and_formula(
                    element_equality_formula(A_sym,
                        apply_term(pi1_sym, p; context=ctx_pq),
                        apply_term(pi1_sym, q; context=ctx_pq);
                        formation_context=ctx_pq),
                    element_equality_formula(B_sym,
                        apply_term(pi2_sym, p; context=ctx_pq),
                        apply_term(pi2_sym, q; context=ctx_pq);
                        formation_context=ctx_pq)),
                element_equality_formula(P_sym, p, q; formation_context=ctx_pq))
        end
    end
end

"""Validated specification for Cartesian product `P = A × B`."""
struct _CartesianProductSpec
    parent_digest::SemanticDigest
    foundation_digest::SemanticDigest
    left_carrier_ref::DeclarationRef
    right_carrier_ref::DeclarationRef
    element_kind::FormalKind
    equality_interpretation::_RIFEqualityInterpretationID
    dependency_refs::Tuple{Vararg{DeclarationRef}}
    digest::SemanticDigest

    function _CartesianProductSpec(
            parent_digest::SemanticDigest,
            foundation_digest::SemanticDigest,
            left_carrier_ref::DeclarationRef,
            right_carrier_ref::DeclarationRef,
            element_kind::FormalKind,
            equality_interpretation::_RIFEqualityInterpretationID,
            dependency_refs::Tuple{Vararg{DeclarationRef}})
        _require_term_kind(element_kind)
        canon_deps = _canonical_refs((left_carrier_ref, right_carrier_ref, dependency_refs...))
        d = _hash_fields(_CARTESIAN_PROD_SPEC_DOMAIN,
            parent_digest.hex,
            foundation_digest.hex,
            left_carrier_ref.semantic_id, left_carrier_ref.digest.hex,
            right_carrier_ref.semantic_id, right_carrier_ref.digest.hex,
            string(element_kind),
            equality_interpretation.id,
            _refs_digest("SetSemantics/CartProdDeps/v1", canon_deps).hex)
        return new(parent_digest, foundation_digest, left_carrier_ref, right_carrier_ref,
            element_kind, equality_interpretation, canon_deps, d)
    end
end

Base.:(==)(a::_CartesianProductSpec, b::_CartesianProductSpec) =
    a.parent_digest == b.parent_digest &&
    a.foundation_digest == b.foundation_digest &&
    a.left_carrier_ref == b.left_carrier_ref &&
    a.right_carrier_ref == b.right_carrier_ref &&
    a.element_kind === b.element_kind &&
    a.equality_interpretation == b.equality_interpretation &&
    a.dependency_refs == b.dependency_refs &&
    a.digest == b.digest

"""Build a `_CartesianProductSpec` for `A × B` in `theory`."""
function _build_cartesian_product_spec(
        theory::TheorySnapshot,
        left_decl::AbstractCarrierDeclaration,
        right_decl::AbstractCarrierDeclaration;
        element_kind::FormalKind=ObjectKind,
        equality_interpretation::_RIFEqualityInterpretationID=_EQ_FOUNDATION_EXTENSIONAL)
    verify_carrier_in_theory(theory, left_decl)
    verify_carrier_in_theory(theory, right_decl)
    left_ref = declaration_ref(left_decl)
    right_ref = declaration_ref(right_decl)
    return _CartesianProductSpec(
        theory.digest, theory.profile.digest,
        left_ref, right_ref, element_kind, equality_interpretation,
        _canonical_refs((left_ref, right_ref)))
end

# ---------------------------------------------------------------------------
# Canonical Parameter Encoding, Verifier & ST1 Provider Registration
# ---------------------------------------------------------------------------

function _encode_cartesian_product_spec(spec::_CartesianProductSpec)
    io = IOBuffer()
    _wstr(io, _CARTESIAN_PROD_PARAM_SCHEMA)
    _wbyte(io, _CARTESIAN_PROD_PARAM_VERSION)
    _wstr(io, spec.left_carrier_ref.semantic_id)
    _wstr(io, spec.left_carrier_ref.digest.hex)
    _wstr(io, spec.right_carrier_ref.semantic_id)
    _wstr(io, spec.right_carrier_ref.digest.hex)
    _wkind(io, spec.element_kind)
    _wstr(io, spec.equality_interpretation.id)
    return take!(io)
end

function _cartesian_product_param_artifact(
        theory::TheorySnapshot,
        spec::_CartesianProductSpec,
        cap::_FoundationCapabilitySpec;
        issuer_refs::Tuple{Vararg{DeclarationRef}}=())
    spec.foundation_digest == theory.profile.digest || throw(ArgumentError(
        "cartesian product spec foundation digest mismatch"))
    spec.parent_digest == theory.digest || throw(ArgumentError(
        "cartesian product spec parent theory digest mismatch"))
    payload = _encode_cartesian_product_spec(spec)
    return _OriginParameterArtifact(cap.issuer_spec.schema, cap.issuer_spec.version,
        payload, spec.dependency_refs, _canonical_refs(issuer_refs))
end

"""Reviewed deterministic verifier for Cartesian product parameter payloads."""
function _cartesian_product_payload_verifier(descriptor::_CarrierOriginDescriptor)
    payload = _parameter_payload(descriptor.parameter)
    limits = ReplayLimits()
    reader = _reader(payload, limits)
    schema = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    schema == _CARTESIAN_PROD_PARAM_SCHEMA || return (ok=false, extracted_refs=())
    ver = try _rbyte(reader) catch; return (ok=false, extracted_refs=()) end
    ver == _CARTESIAN_PROD_PARAM_VERSION || return (ok=false, extracted_refs=())
    left_id = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    left_hex = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    right_id = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    right_hex = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    el_kind = try _rkind(reader) catch; return (ok=false, extracted_refs=()) end
    eq_id = try _rstr(reader) catch; return (ok=false, extracted_refs=()) end
    reader.position == length(reader.bytes) + 1 || return (ok=false, extracted_refs=())

    el_kind === descriptor.element_kind || return (ok=false, extracted_refs=())
    eq_id == descriptor.equality_interpretation.id || return (ok=false, extracted_refs=())

    core_id_map = Dict(ref.semantic_id => ref for ref in descriptor.parameter.core_refs)
    haskey(core_id_map, left_id) && core_id_map[left_id].digest.hex == left_hex ||
        return (ok=false, extracted_refs=())
    haskey(core_id_map, right_id) && core_id_map[right_id].digest.hex == right_hex ||
        return (ok=false, extracted_refs=())
    extracted = _canonical_refs((core_id_map[left_id], core_id_map[right_id]))
    return (ok=true, extracted_refs=extracted)
end

"""Extend the ST0 foundation provider bundle with the ST1 research candidate
capability `settheory.cartesian_product.v1`."""
function _st1_set_theory_provider(foundation_digest::SemanticDigest=_SEMANTIC_SET_CORE_DIGEST)
    base = _st0_set_theory_provider(foundation_digest)
    trust_digest = _hash_fields("SetSemantics/SetTheory/TrustProfile/v1",
        foundation_digest.hex, "ConstructiveSetTheory.CartesianProduct.v1")
    spec_cp = _OriginIssuerSpec(foundation_digest, _FOUNDATION_PROVIDER_ISSUER_ID,
        _FOUNDATION_PROVIDER_SCHEMA_CART_PROD, 1)
    cap_cp = _FoundationCapabilitySpec(
        foundation_digest,
        "ConstructiveSetTheory.CartesianProduct.v1",
        "settheory.cartesian_product.v1",
        1,
        :CartesianProduct,
        :EXACT_PRODUCT,
        (:Pairing, :ExactUnion, :BoundedSeparation, :Extensionality),
        _EQ_FOUNDATION_EXTENSIONAL,
        spec_cp,
        trust_digest)
    cap_reg = _FoundationCapabilityRegistry((base.capabilities.specs..., cap_cp))
    issuer_reg = _ClosedIssuerRegistry((
        base.issuers.entries...,
        _RegisteredIssuerEntry(cap_cp.issuer_spec, cap_cp.capability_id, "2.0.0",
            trust_digest, _cartesian_product_payload_verifier),
    ))
    return (capabilities=cap_reg, issuers=issuer_reg)
end

# ---------------------------------------------------------------------------
# ST1-A/B: Admission of Constructed Product Carrier P = A × B & Projections
# ---------------------------------------------------------------------------

"""Certify and admit the Cartesian product carrier `P = A × B` together with
canonical total respectful projections `π₁ : P → A`, `π₂ : P → B` and
foundation-certified defining extension axioms (`pair_exists`, `pair_unique`)."""
function _admit_cartesian_product(
        theory::TheorySnapshot,
        spec::_CartesianProductSpec,
        cap_registry::_FoundationCapabilityRegistry,
        issuer_registry::_ClosedIssuerRegistry,
        capability_id::AbstractString,
        declaration_key::AbstractString;
        display_name::AbstractString=declaration_key,
        proj1_key::AbstractString="$(declaration_key)_proj1",
        proj1_name::AbstractString="$(display_name)_Proj1",
        proj2_key::AbstractString="$(declaration_key)_proj2",
        proj2_name::AbstractString="$(display_name)_Proj2",
        obligations_fn=nothing)
    cap = _lookup_foundation_capability(cap_registry, capability_id, theory.profile.digest)
    cap === nothing && throw(ArgumentError(
        "foundation capability $capability_id is not enabled for this foundation"))
    cap.active || throw(ArgumentError(
        "foundation capability $capability_id is inactive or revoked"))
    cap.construction_kind === :CartesianProduct || throw(ArgumentError(
        "capability $capability_id has construction_kind=$(cap.construction_kind), not :CartesianProduct"))
    cap.contract_mode === :EXACT_PRODUCT || throw(ArgumentError(
        "cartesian product requires :EXACT_PRODUCT contract mode"))
    for req in (:Pairing, :ExactUnion, :BoundedSeparation, :Extensionality)
        req in cap.axiom_rules || throw(ArgumentError(
            "cartesian product requires axiom rule $req"))
    end
    spec.equality_interpretation == cap.equality_interpretation || throw(ArgumentError(
        "cartesian product spec equality interpretation does not match capability"))

    issuer_entry = _lookup_issuer_entry(issuer_registry, cap.issuer_spec)
    issuer_entry === nothing && throw(ArgumentError(
        "capability issuer spec is not registered in issuer registry"))
    issuer_entry.active || throw(ArgumentError(
        "capability issuer entry is inactive or revoked"))
    issuer_entry.capability_id == cap.capability_id || throw(ArgumentError(
        "issuer registry capability_id mismatch"))
    issuer_entry.trust_profile_digest == cap.trust_profile_digest || throw(ArgumentError(
        "issuer registry trust_profile_digest mismatch"))
    issuer_entry.verifier === _cartesian_product_payload_verifier || throw(ArgumentError(
        "issuer registry verifier does not match cartesian product verifier"))

    spec.foundation_digest == theory.profile.digest || throw(ArgumentError(
        "cartesian product spec foundation digest mismatch"))
    spec.parent_digest == theory.digest || throw(ArgumentError(
        "cartesian product spec parent theory digest mismatch"))

    left_decl = _entry_for(theory, spec.left_carrier_ref).declaration
    right_decl = _entry_for(theory, spec.right_carrier_ref).declaration
    _is_set_declaration(left_decl) || throw(ArgumentError("left factor is not an admitted carrier"))
    _is_set_declaration(right_decl) || throw(ArgumentError("right factor is not an admitted carrier"))

    A_sym = formal_symbol(left_decl)
    B_sym = formal_symbol(right_decl)
    A_kind = element_kind(left_decl)
    B_kind = element_kind(right_decl)

    assumptions = AdmissionAssumptionRef[]
    for ref in spec.dependency_refs
        append!(assumptions, _collect_entry_assumptions(theory, ref))
    end
    canon_assumps = Tuple(sort!(unique!(assumptions);
        by=a -> (a.entry_digest.hex, a.label, a.digest.hex)))

    qual = _QualifiedFamilyRecord(
        :cartesian_product_setoid,
        spec.left_carrier_ref,
        A_sym,
        spec.element_kind,
        spec.equality_interpretation,
        :kuratowski_pairing_union_bounded_separation_extensionality,
        spec.dependency_refs,
        canon_assumps,
        nothing,
        false)

    param = _cartesian_product_param_artifact(theory, spec, cap;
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

    # 1. Admit constructed carrier P = A × B
    cand_P = _constructed_carrier_candidate(theory, orig_desc, display_name)
    obs_P = if obligations_fn === nothing
        Tuple(assume_obligation(theory, cand_P, label)
            for (label, _) in required_obligations(theory, cand_P))
    else
        obligations_fn(theory, cand_P)
    end
    t1, decl_P = _admit_constructed_carrier(
        theory, orig_desc, receipt, basis, obs_P, issuer_registry;
        display_name=display_name, cap_registry=cap_registry)
    P_sym = formal_symbol(decl_P)

    # 2. Admit canonical projections π₁ : P → A and π₂ : P → B
    cand_pi1 = map_candidate(t1, proj1_key, proj1_name, decl_P, decl_P, left_decl)
    obs_pi1 = Tuple(assume_obligation(t1, cand_pi1, first(o))
        for o in required_obligations(t1, cand_pi1))
    t2a, pi1_decl = admit_mathematical(t1, cand_pi1, obs_pi1)
    pi1_sym = formal_symbol(pi1_decl)
    pi1_resp_ref = only(filter(r -> r.label == "map.respectfulness",
        admission_assumption_refs(t2a, pi1_decl)))

    cand_pi2 = map_candidate(t2a, proj2_key, proj2_name, decl_P, decl_P, right_decl)
    obs_pi2 = Tuple(assume_obligation(t2a, cand_pi2, first(o))
        for o in required_obligations(t2a, cand_pi2))
    t2, pi2_decl = admit_mathematical(t2a, cand_pi2, obs_pi2)
    pi2_sym = formal_symbol(pi2_decl)
    pi2_resp_ref = only(filter(r -> r.label == "map.respectfulness",
        admission_assumption_refs(t2, pi2_decl)))

    # 3. Admit foundation-certified defining extension axioms
    pe_f = _cartesian_product_pair_exists_formula(
        A_sym, A_kind, B_sym, B_kind, P_sym, spec.element_kind, pi1_sym, pi2_sym)
    pu_f = _cartesian_product_pair_unique_formula(
        A_sym, B_sym, P_sym, spec.element_kind, pi1_sym, pi2_sym)

    t3a, pe_ax = declare_axiom(t2, "$(declaration_key)_pair_exists",
        "$(display_name)_PairExists", pe_f)
    t3, pu_ax = declare_axiom(t3a, "$(declaration_key)_pair_unique",
        "$(display_name)_PairUnique", pu_f)

    ext_provenance = (
        authority_class = :FOUNDATION_CERTIFIED_DEFINING_EXTENSION,
        certificate_digest = cert.digest,
        spec_digest = spec.digest,
        carrier_ref = declaration_ref(decl_P),
        left_carrier_ref = spec.left_carrier_ref,
        right_carrier_ref = spec.right_carrier_ref,
        proj1_map_ref = declaration_ref(pi1_decl),
        proj2_map_ref = declaration_ref(pi2_decl),
        pair_exists_axiom_ref = declaration_ref(pe_ax),
        pair_unique_axiom_ref = declaration_ref(pu_ax),
        contract_mode = cap.contract_mode,
        axiom_rules = cap.axiom_rules,
        conservative_extension_basis = :ST1_CARTESIAN_PRODUCT_SETOID,
    )

    return (
        theory = t3,
        carrier_theory = t1,
        carrier = decl_P,
        left_carrier = left_decl,
        right_carrier = right_decl,
        proj1 = pi1_decl,
        proj2 = pi2_decl,
        proj1_resp_ref = pi1_resp_ref,
        proj2_resp_ref = pi2_resp_ref,
        pair_exists_axiom = pe_ax,
        pair_unique_axiom = pu_ax,
        spec = spec,
        certificate = cert,
        defining_extension_provenance = ext_provenance,
    )
end

# ---------------------------------------------------------------------------
# Internal ProofCertificate Builder for ST1 KernelChecked Theorems
# ---------------------------------------------------------------------------

mutable struct _ST1CertBuilder
    nodes::Vector{Any}
end
_ST1CertBuilder() = _ST1CertBuilder(Any[])
function _st1_add!(b::_ST1CertBuilder, node)
    push!(b.nodes, node)
    return length(b.nodes)
end
_st1_hyp!(b, i) = _st1_add!(b, HypothesisNode(i))
_st1_and_i!(b, l, r) = _st1_add!(b, AndIntroNode(l, r))
_st1_and_l!(b, n) = _st1_add!(b, AndElimLeftNode(n))
_st1_and_r!(b, n) = _st1_add!(b, AndElimRightNode(n))
_st1_imp_i!(b, ant, body) = _st1_add!(b, ImplicationIntroNode(ant, body))
_st1_imp_e!(b, imp, ant) = _st1_add!(b, ImplicationElimNode(imp, ant))
_st1_fa_i!(b, f, ev, body) = _st1_add!(b, ForAllIntroNode(f, ev, body))
_st1_fa_e!(b, fa, w) = _st1_add!(b, ForAllElimNode(fa, w))
_st1_ex_i!(b, f, w, body) = _st1_add!(b, ExistsIntroNode(f, w, body))
_st1_ex_e!(b, ex, ev, br) = _st1_add!(b, ExistsElimNode(ex, ev, br))
_st1_finish(b::_ST1CertBuilder, root::Int) = ProofCertificate(Tuple(b.nodes), root)

# ---------------------------------------------------------------------------
# ST1-C: Universal Property — Relational Pairing ⟨f, g⟩ (KernelChecked)
# ---------------------------------------------------------------------------

"""Prove the universal property of `P = A × B` for total respectful maps
`f : X → A` and `g : X → B` via the functional pairing relation
`M(x, p) := π₁(p) =_A f(x) ∧ π₂(p) =_B g(x)`.

Returns `(theory, totality_theorem, functionality_theorem)` — both `KernelChecked`
without introducing unjustified representative choice."""
function _prove_product_relational_pairing(
        theory::TheorySnapshot,
        prod_res,
        X_decl::AbstractCarrierDeclaration,
        f_map::MapDeclaration,
        g_map::MapDeclaration;
        key_prefix::AbstractString="st1.pairing")
    verify_carrier_in_theory(theory, X_decl)
    verify_carrier_in_theory(theory, prod_res.carrier)
    verify_carrier_in_theory(theory, prod_res.left_carrier)
    verify_carrier_in_theory(theory, prod_res.right_carrier)

    X_sym = formal_symbol(X_decl)
    A_sym = formal_symbol(prod_res.left_carrier)
    B_sym = formal_symbol(prod_res.right_carrier)
    P_sym = formal_symbol(prod_res.carrier)
    X_kind = element_kind(X_decl)
    P_kind = element_kind(prod_res.carrier)
    f_sym = formal_symbol(f_map)
    g_sym = formal_symbol(g_map)
    pi1_sym = formal_symbol(prod_res.proj1)
    pi2_sym = formal_symbol(prod_res.proj2)

    # 1. Totality: ∀x∈X, ∃p∈P, π₁(p) =_A f(x) ∧ π₂(p) =_B g(x)
    tot_target = forall_in(X_sym; name=:x, kind=X_kind) do x, ctx_x
        exists_in(P_sym; name=:p, kind=P_kind, context=ctx_x) do p, ctx_xp
            and_formula(
                element_equality_formula(A_sym,
                    apply_term(pi1_sym, p; context=ctx_xp),
                    apply_term(f_sym, x; context=ctx_xp); formation_context=ctx_xp),
                element_equality_formula(B_sym,
                    apply_term(pi2_sym, p; context=ctx_xp),
                    apply_term(g_sym, x; context=ctx_xp); formation_context=ctx_xp))
        end
    end

    pe_prem = TopLevelAxiomPremise(declaration_ref(prod_res.pair_exists_axiom))
    b_tot = _ST1CertBuilder()
    x = ParameterTerm("st1_rp_x", X_kind)
    ctx_x_tot = FormationContext(membership_formula(x, X_sym))
    fx = apply_term(f_sym, x; context=ctx_x_tot)
    gx = apply_term(g_sym, x; context=ctx_x_tot)
    # Context inside ∀x∈X: prem 1 = pair_exists, hyp 2 = x∈X
    h_pe_fx = _st1_fa_e!(b_tot, _st1_hyp!(b_tot, 1), fx)
    h_pe_fxgx = _st1_fa_e!(b_tot, h_pe_fx, gx)
    root_tot = _st1_fa_i!(b_tot, tot_target, x, h_pe_fxgx)
    t1, tot_thm = declare_theorem(theory, "$(key_prefix)_totality",
        "$(key_prefix)_Totality", tot_target,
        checked_proof(theory, tot_target, (pe_prem,), _st1_finish(b_tot, root_tot)))

    # 2. Functionality (uniqueness):
    func_target = forall_in(X_sym; name=:x, kind=X_kind) do x, ctx_x
        forall_in(P_sym; name=:p, kind=P_kind, context=ctx_x) do p, ctx_xp
            forall_in(P_sym; name=:q, kind=P_kind, context=ctx_xp) do q, ctx_xpq
                mp = and_formula(
                    element_equality_formula(A_sym,
                        apply_term(pi1_sym, p; context=ctx_xpq),
                        apply_term(f_sym, x; context=ctx_xpq); formation_context=ctx_xpq),
                    element_equality_formula(B_sym,
                        apply_term(pi2_sym, p; context=ctx_xpq),
                        apply_term(g_sym, x; context=ctx_xpq); formation_context=ctx_xpq))
                mq = and_formula(
                    element_equality_formula(A_sym,
                        apply_term(pi1_sym, q; context=ctx_xpq),
                        apply_term(f_sym, x; context=ctx_xpq); formation_context=ctx_xpq),
                    element_equality_formula(B_sym,
                        apply_term(pi2_sym, q; context=ctx_xpq),
                        apply_term(g_sym, x; context=ctx_xpq); formation_context=ctx_xpq))
                implies_formula(and_formula(mp, mq),
                    element_equality_formula(P_sym, p, q; formation_context=ctx_xpq))
            end
        end
    end

    A_assumps = admission_assumption_refs(t1, prod_res.left_carrier)
    B_assumps = admission_assumption_refs(t1, prod_res.right_carrier)
    A_sym_ref = only(filter(r -> r.label == "setoid.symmetry", A_assumps))
    A_trans_ref = only(filter(r -> r.label == "setoid.transitivity", A_assumps))
    B_sym_ref = only(filter(r -> r.label == "setoid.symmetry", B_assumps))
    B_trans_ref = only(filter(r -> r.label == "setoid.transitivity", B_assumps))

    pu_prem = TopLevelAxiomPremise(declaration_ref(prod_res.pair_unique_axiom))
    func_prems = (
        pu_prem,
        AdmissionAssumptionPremise(A_sym_ref),
        AdmissionAssumptionPremise(A_trans_ref),
        AdmissionAssumptionPremise(B_sym_ref),
        AdmissionAssumptionPremise(B_trans_ref),
    )

    b_fn = _ST1CertBuilder()
    xv = ParameterTerm("st1_fn_x", X_kind)
    pv = ParameterTerm("st1_fn_p", P_kind)
    qv = ParameterTerm("st1_fn_q", P_kind)
    ctx_xpq = FormationContext(membership_formula(xv, X_sym),
        membership_formula(pv, P_sym), membership_formula(qv, P_sym))
    fxv = apply_term(f_sym, xv; context=ctx_xpq)
    gxv = apply_term(g_sym, xv; context=ctx_xpq)
    p1 = apply_term(pi1_sym, pv; context=ctx_xpq)
    p2 = apply_term(pi2_sym, pv; context=ctx_xpq)
    q1 = apply_term(pi1_sym, qv; context=ctx_xpq)
    q2 = apply_term(pi2_sym, qv; context=ctx_xpq)
    ant_f = and_formula(
        and_formula(element_equality_formula(A_sym, p1, fxv; formation_context=ctx_xpq),
                    element_equality_formula(B_sym, p2, gxv; formation_context=ctx_xpq)),
        and_formula(element_equality_formula(A_sym, q1, fxv; formation_context=ctx_xpq),
                    element_equality_formula(B_sym, q2, gxv; formation_context=ctx_xpq)))
    # prems 1..5, x∈X=6, p∈P=7, q∈P=8, ant_f=9
    h_ant = _st1_hyp!(b_fn, 9)
    h_mp = _st1_and_l!(b_fn, h_ant); h_mq = _st1_and_r!(b_fn, h_ant)
    h_p1 = _st1_and_l!(b_fn, h_mp);  h_p2 = _st1_and_r!(b_fn, h_mp)
    h_q1 = _st1_and_l!(b_fn, h_mq);  h_q2 = _st1_and_r!(b_fn, h_mq)

    h_fx_q1 = _st1_imp_e!(b_fn, _st1_fa_e!(b_fn, _st1_fa_e!(b_fn, _st1_hyp!(b_fn, 2), q1), fxv), h_q1)
    h_p1_q1 = _st1_imp_e!(b_fn, _st1_fa_e!(b_fn, _st1_fa_e!(b_fn, _st1_fa_e!(b_fn, _st1_hyp!(b_fn, 3), p1), fxv), q1),
        _st1_and_i!(b_fn, h_p1, h_fx_q1))
    h_gx_q2 = _st1_imp_e!(b_fn, _st1_fa_e!(b_fn, _st1_fa_e!(b_fn, _st1_hyp!(b_fn, 4), q2), gxv), h_q2)
    h_p2_q2 = _st1_imp_e!(b_fn, _st1_fa_e!(b_fn, _st1_fa_e!(b_fn, _st1_fa_e!(b_fn, _st1_hyp!(b_fn, 5), p2), gxv), q2),
        _st1_and_i!(b_fn, h_p2, h_gx_q2))
    h_pq = _st1_imp_e!(b_fn, _st1_fa_e!(b_fn, _st1_fa_e!(b_fn, _st1_hyp!(b_fn, 1), pv), qv),
        _st1_and_i!(b_fn, h_p1_q1, h_p2_q2))

    imp_n = _st1_imp_i!(b_fn, ant_f, h_pq)
    ctx_xp = FormationContext(membership_formula(xv, X_sym), membership_formula(pv, P_sym))
    f_q = forall_in(P_sym; name=:q, kind=P_kind, context=ctx_xp) do q_, ctx_
        mp_ = and_formula(
            element_equality_formula(A_sym, apply_term(pi1_sym, pv; context=ctx_), apply_term(f_sym, xv; context=ctx_); formation_context=ctx_),
            element_equality_formula(B_sym, apply_term(pi2_sym, pv; context=ctx_), apply_term(g_sym, xv; context=ctx_); formation_context=ctx_))
        mq_ = and_formula(
            element_equality_formula(A_sym, apply_term(pi1_sym, q_; context=ctx_), apply_term(f_sym, xv; context=ctx_); formation_context=ctx_),
            element_equality_formula(B_sym, apply_term(pi2_sym, q_; context=ctx_), apply_term(g_sym, xv; context=ctx_); formation_context=ctx_))
        implies_formula(and_formula(mp_, mq_), element_equality_formula(P_sym, pv, q_; formation_context=ctx_))
    end
    ctx_x = FormationContext(membership_formula(xv, X_sym))
    f_p = forall_in(P_sym; name=:p, kind=P_kind, context=ctx_x) do p_, ctx_p_
        forall_in(P_sym; name=:q, kind=P_kind, context=ctx_p_) do q_, ctx_
            mp_ = and_formula(
                element_equality_formula(A_sym, apply_term(pi1_sym, p_; context=ctx_), apply_term(f_sym, xv; context=ctx_); formation_context=ctx_),
                element_equality_formula(B_sym, apply_term(pi2_sym, p_; context=ctx_), apply_term(g_sym, xv; context=ctx_); formation_context=ctx_))
            mq_ = and_formula(
                element_equality_formula(A_sym, apply_term(pi1_sym, q_; context=ctx_), apply_term(f_sym, xv; context=ctx_); formation_context=ctx_),
                element_equality_formula(B_sym, apply_term(pi2_sym, q_; context=ctx_), apply_term(g_sym, xv; context=ctx_); formation_context=ctx_))
            implies_formula(and_formula(mp_, mq_), element_equality_formula(P_sym, p_, q_; formation_context=ctx_))
        end
    end
    root_fn = _st1_fa_i!(b_fn, func_target, xv, _st1_fa_i!(b_fn, f_p, pv, _st1_fa_i!(b_fn, f_q, qv, imp_n)))
    t2, func_thm = declare_theorem(t1, "$(key_prefix)_functionality",
        "$(key_prefix)_Functionality", func_target,
        checked_proof(t1, func_target, func_prems, _st1_finish(b_fn, root_fn)))

    return (theory=t2, totality_theorem=tot_thm, functionality_theorem=func_thm)
end

# ---------------------------------------------------------------------------
# ST1-B (Empty Carrier Contract): Nonempty(A × B) ⇔ Nonempty(A) ∧ Nonempty(B)
# ---------------------------------------------------------------------------

"""Prove as a `KernelChecked` theorem that `A × B` is nonempty if and only if
both `A` and `B` are nonempty:
    (∃p∈P, p =_P p) ⇔ ((∃a∈A, a =_A a) ∧ (∃b∈B, b =_B b))
without assuming A or B is nonempty."""
function _prove_product_nonempty_iff(
        theory::TheorySnapshot,
        prod_res;
        key::AbstractString="st1.prod_nonempty_iff",
        name::AbstractString="Product Nonempty Iff")
    A_sym = formal_symbol(prod_res.left_carrier)
    B_sym = formal_symbol(prod_res.right_carrier)
    P_sym = formal_symbol(prod_res.carrier)
    A_kind = element_kind(prod_res.left_carrier)
    B_kind = element_kind(prod_res.right_carrier)
    P_kind = element_kind(prod_res.carrier)
    pi1_sym = formal_symbol(prod_res.proj1)
    pi2_sym = formal_symbol(prod_res.proj2)

    ne_P = exists_in(P_sym; name=:p, kind=P_kind) do p, ctx
        element_equality_formula(P_sym, p, p; formation_context=ctx)
    end
    ne_A = exists_in(A_sym; name=:a, kind=A_kind) do a, ctx
        element_equality_formula(A_sym, a, a; formation_context=ctx)
    end
    ne_B = exists_in(B_sym; name=:b, kind=B_kind) do b, ctx
        element_equality_formula(B_sym, b, b; formation_context=ctx)
    end
    target = iff_formula(ne_P, and_formula(ne_A, ne_B))

    A_refl = only(filter(r -> r.label == "setoid.reflexivity",
        admission_assumption_refs(theory, prod_res.left_carrier)))
    B_refl = only(filter(r -> r.label == "setoid.reflexivity",
        admission_assumption_refs(theory, prod_res.right_carrier)))
    P_refl = only(filter(r -> r.label == "setoid.reflexivity",
        admission_assumption_refs(theory, prod_res.carrier)))

    prems = (
        TopLevelAxiomPremise(declaration_ref(prod_res.pair_exists_axiom)),
        AdmissionAssumptionPremise(A_refl),
        AdmissionAssumptionPremise(B_refl),
        AdmissionAssumptionPremise(P_refl),
    )

    b = _ST1CertBuilder()
    # Forward: ne_P ⇒ ne_A ∧ ne_B (hyp 5 = ne_P)
    p_wit = ParameterTerm("st1_ne_p", P_kind)
    ctx_pw = FormationContext(membership_formula(p_wit, P_sym))
    p1 = apply_term(pi1_sym, p_wit; context=ctx_pw)
    p2 = apply_term(pi2_sym, p_wit; context=ctx_pw)
    h_neA_fwd = _st1_ex_i!(b, ne_A, p1, _st1_fa_e!(b, _st1_hyp!(b, 2), p1))
    h_neB_fwd = _st1_ex_i!(b, ne_B, p2, _st1_fa_e!(b, _st1_hyp!(b, 3), p2))
    fwd = _st1_imp_i!(b, ne_P, _st1_ex_e!(b, _st1_hyp!(b, 5), p_wit, _st1_and_i!(b, h_neA_fwd, h_neB_fwd)))

    # Backward: (ne_A ∧ ne_B) ⇒ ne_P (hyp 5 = ne_A ∧ ne_B)
    a_wit = ParameterTerm("st1_ne_a", A_kind)
    b_wit = ParameterTerm("st1_ne_b", B_kind)
    p_ex = ParameterTerm("st1_ne_pex", P_kind)
    h_ex_p = _st1_fa_e!(b, _st1_fa_e!(b, _st1_hyp!(b, 1), a_wit), b_wit)
    h_neP_bwd = _st1_ex_e!(b, h_ex_p, p_ex, _st1_ex_i!(b, ne_P, p_ex, _st1_fa_e!(b, _st1_hyp!(b, 4), p_ex)))
    h_b_elim = _st1_ex_e!(b, _st1_and_r!(b, _st1_hyp!(b, 5)), b_wit, h_neP_bwd)
    bwd = _st1_imp_i!(b, and_formula(ne_A, ne_B),
        _st1_ex_e!(b, _st1_and_l!(b, _st1_hyp!(b, 5)), a_wit, h_b_elim))

    root = _st1_and_i!(b, fwd, bwd)
    return declare_theorem(theory, key, name, target,
        checked_proof(theory, target, prems, _st1_finish(b, root)))
end
