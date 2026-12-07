# JMC-ST2 Research Candidate: Functional-Relation Map Formation
# Internal only (not exported; no public API, proof kernel, binder, or formal
# TheoryBundle wire schema change).
#
# Mathematical contract (`settheory.functional_relation_map.v1`):
# Given:
#   - Admitted carriers A, B :: AbstractCarrierDeclaration
#   - Strict equality requirement on B:
#     `carrier_equality_interpretation(B)` MUST be a certified strict/extensional
#     equality (`"eq.foundation.extensional.v1"` or `"eq.strict.set.v1"`).
#     Non-trivial setoids (`"eq.setoid.declared.v1"`, etc.) are REJECTED for
#     automatic representative-valued `MapDeclaration` formation (no unauthorized Choice).
#   - A portable closed binary relation schema `R_schema`:
#     `∀x∈A, ∀y∈B, R(x, y)`
#   - Admitted/proven evidence in `theory`:
#     1. Totality:            ∀x∈A, ∃y∈B, R(x, y)
#     2. Strict functionality: ∀x∈A, ∀y∈B, ∀z∈B, (R(x, y) ∧ R(x, z)) ⇒ y =_B z  (where =_B is strict)
#     3. Input compatibility: ∀x∈A, ∀x'∈A, ∀y∈B, ∀y'∈B, (x =_A x' ∧ R(x, y) ∧ R(x', y')) ⇒ y =_B y'
#     4. Graph compatibility: ∀p∈P, ∀q∈P, (R(π₁(p), π₂(p)) ∧ p =_P q) ⇒ R(π₁(q), π₂(q))
#        (or derived from relation respectfulness on A × B)
#
# Construction (reusing ST1 Cartesian Product + ST0 Bounded Separation):
#   1. Forms `P = A × B` with projections `π₁ : P → A`, `π₂ : P → B` via `settheory.cartesian_product.v1`.
#   2. Forms function graph `Γ_f = {p ∈ P : R(π₁(p), π₂(p))}` with inclusion `ι_Γ : Γ_f → P`
#      via `settheory.bounded_separation.v1`.
#   3. Forms `f : A → B` (`MapDeclaration`, total & respectful) via `settheory.functional_relation_map.v1`
#      (axiom_rules = (:Pairing, :ExactUnion, :BoundedSeparation, :Extensionality, :UniqueChoice);
#      explicitly Unique Choice, NOT general Axiom of Choice, NOT LEM).
#   4. Admits foundation-certified defining extension axioms (explicitly NOT KernelChecked):
#      - Realization:         ∀x∈A, R(x, f(x))
#      - Graph correspondence: ∀x∈A, ∀y∈B, R(x, y) ⇔ y =_B f(x)

const _FUNC_REL_MAP_SPEC_DOMAIN = "SetSemantics/SetTheory/FunctionalRelationMapSpec/v1"
const _FUNC_REL_MAP_PARAM_SCHEMA = "SetSemanticsFunctionalRelationMapParam"
const _FUNC_REL_MAP_PARAM_VERSION = 0x01
const _FOUNDATION_PROVIDER_SCHEMA_FUNC_REL_MAP = "functional_relation_map"

const _EQ_STRICT_SET = _RIFEqualityInterpretationID("eq.strict.set.v1")

"""Return `true` iff `eq_id` certifies strict/extensional element equality
(as opposed to a general non-trivial setoid equivalence)."""
function _is_strict_equality_interpretation(eq_id::AbstractString)
    return eq_id == _EQ_FOUNDATION_EXTENSIONAL.id || eq_id == _EQ_STRICT_SET.id
end

# ---------------------------------------------------------------------------
# Relation Schema Helpers
# ---------------------------------------------------------------------------

"""Verify that `rel_schema` is a portable closed binary relation schema
`∀x∈A, ∀y∈B, R(x, y)` over `A_sym` and `B_sym`."""
function _verify_binary_relation_schema(
        rel_schema::FormalFormula,
        A_sym::FormalTerm, A_kind::FormalKind,
        B_sym::FormalTerm, B_kind::FormalKind)
    is_portable(rel_schema) || throw(ArgumentError("relation schema must be portable"))
    is_closed(rel_schema) || throw(ArgumentError("relation schema must be closed"))
    rel_schema isa ForAllInFormula || throw(ArgumentError(
        "relation schema must have outer ForAllInFormula binder for domain A"))
    _ir_equal(rel_schema.domain, A_sym) || throw(ArgumentError(
        "relation schema outer binder domain does not match A"))
    rel_schema.binder_kind === A_kind || throw(ArgumentError(
        "relation schema outer binder kind does not match A"))
    inner = rel_schema.body
    inner isa ForAllInFormula || throw(ArgumentError(
        "relation schema must have second ForAllInFormula binder for codomain B"))
    _ir_equal(inner.domain, B_sym) || throw(ArgumentError(
        "relation schema second binder domain does not match B"))
    inner.binder_kind === B_kind || throw(ArgumentError(
        "relation schema second binder kind does not match B"))
    return inner.body
end

function _st2_subst_term(t::FormalTerm, env::Vector{FormalTerm}, depth::Int)
    if t isa BoundVariableTerm
        idx = t.index
        m = length(env)
        if idx >= depth && idx < depth + m
            return env[m - (idx - depth)]
        end
        return t
    elseif t isa MapApplicationTerm
        return apply_term(_st2_subst_term(t.map, env, depth),
                          _st2_subst_term(t.argument, env, depth))
    elseif t isa PairTerm
        return pair_term(_st2_subst_term(t.left, env, depth),
                         _st2_subst_term(t.right, env, depth))
    elseif t isa DeclaredConstantTerm || t isa FormalMapSymbol || t isa FormalRelationSymbol ||
           t isa ParameterTerm || t isa _SurfaceVariableTerm
        return t
    end
    throw(ArgumentError("Unsupported FormalTerm in _st2_subst_term: $(typeof(t))"))
end

function _st2_subst_formula(f::FormalFormula, env::Vector{FormalTerm}, depth::Int)
    if f isa ElementEqualityFormula
        return element_equality_formula(
            _st2_subst_term(f.context, env, depth),
            _st2_subst_term(f.left, env, depth),
            _st2_subst_term(f.right, env, depth))
    elseif f isa MembershipFormula
        return membership_formula(
            _st2_subst_term(f.element, env, depth),
            _st2_subst_term(f.set, env, depth))
    elseif f isa RelationFormula
        return relation_formula(
            _st2_subst_term(f.relation, env, depth),
            _st2_subst_term(f.left, env, depth),
            _st2_subst_term(f.right, env, depth))
    elseif f isa AndFormula
        return and_formula(_st2_subst_formula(f.left, env, depth),
                           _st2_subst_formula(f.right, env, depth))
    elseif f isa OrFormula
        return or_formula(_st2_subst_formula(f.left, env, depth),
                          _st2_subst_formula(f.right, env, depth))
    elseif f isa ImpliesFormula
        return implies_formula(_st2_subst_formula(f.antecedent, env, depth),
                               _st2_subst_formula(f.consequent, env, depth))
    elseif f isa ExistsInFormula
        dom = _st2_subst_term(f.domain, env, depth)
        return exists_in(dom; kind=f.binder_kind) do v
            _st2_subst_formula(f.body, vcat(env, FormalTerm[v]), depth)
        end
    elseif f isa ForAllInFormula
        dom = _st2_subst_term(f.domain, env, depth)
        return forall_in(dom; kind=f.binder_kind) do v
            _st2_subst_formula(f.body, vcat(env, FormalTerm[v]), depth)
        end
    elseif f isa BottomFormula
        return f
    end
    throw(ArgumentError("Unsupported FormalFormula in _st2_subst_formula: $(typeof(f))"))
end

"""Instantiate `R(x_term, y_term)` from a closed binary relation schema `∀x∈A, ∀y∈B, R(x, y)`."""
function _instantiate_binary_relation(
        rel_schema::FormalFormula, x_term::FormalTerm, y_term::FormalTerm)
    body = rel_schema.body.body
    return _st2_subst_formula(body, FormalTerm[x_term, y_term], 0)
end

# ---------------------------------------------------------------------------
# ST2-A/B/C Contract Formulas
# ---------------------------------------------------------------------------

"""Totality: `∀x∈A, ∃y∈B, R(x, y)`."""
function _func_rel_totality_formula(
        A_sym::FormalTerm, A_kind::FormalKind,
        B_sym::FormalTerm, B_kind::FormalKind,
        rel_schema::FormalFormula)
    return forall_in(A_sym; name=:x, kind=A_kind) do x, ctx_x
        exists_in(B_sym; name=:y, kind=B_kind, context=ctx_x) do y, ctx_xy
            _instantiate_binary_relation(rel_schema, x, y)
        end
    end
end

"""Functionality: `∀x∈A, ∀y∈B, ∀z∈B, (R(x, y) ∧ R(x, z)) ⇒ y =_B z`."""
function _func_rel_functionality_formula(
        A_sym::FormalTerm, A_kind::FormalKind,
        B_sym::FormalTerm, B_kind::FormalKind,
        rel_schema::FormalFormula)
    return forall_in(A_sym; name=:x, kind=A_kind) do x, ctx_x
        forall_in(B_sym; name=:y, kind=B_kind, context=ctx_x) do y, ctx_xy
            forall_in(B_sym; name=:z, kind=B_kind, context=ctx_xy) do z, ctx_xyz
                implies_formula(
                    and_formula(
                        _instantiate_binary_relation(rel_schema, x, y),
                        _instantiate_binary_relation(rel_schema, x, z)),
                    element_equality_formula(B_sym, y, z; formation_context=ctx_xyz))
            end
        end
    end
end

"""Input compatibility (respectfulness):
`∀x∈A, ∀x'∈A, ∀y∈B, ∀y'∈B, (x =_A x' ∧ (R(x, y) ∧ R(x', y'))) ⇒ y =_B y'`."""
function _func_rel_respectfulness_formula(
        A_sym::FormalTerm, A_kind::FormalKind,
        B_sym::FormalTerm, B_kind::FormalKind,
        rel_schema::FormalFormula)
    return forall_in(A_sym; name=:x, kind=A_kind) do x, ctx_x
        forall_in(A_sym; name=:xp, kind=A_kind, context=ctx_x) do xp, ctx_xx
            forall_in(B_sym; name=:y, kind=B_kind, context=ctx_xx) do y, ctx_xxy
                forall_in(B_sym; name=:yp, kind=B_kind, context=ctx_xxy) do yp, ctx_all
                    implies_formula(
                        and_formula(
                            element_equality_formula(A_sym, x, xp; formation_context=ctx_all),
                            and_formula(
                                _instantiate_binary_relation(rel_schema, x, y),
                                _instantiate_binary_relation(rel_schema, xp, yp))),
                        element_equality_formula(B_sym, y, yp; formation_context=ctx_all))
                end
            end
        end
    end
end

"""Realization axiom for `f : A → B`: `∀x∈A, R(x, f(x))`."""
function _func_rel_realization_formula(
        A_sym::FormalTerm, A_kind::FormalKind,
        f_sym::FormalTerm, rel_schema::FormalFormula)
    return forall_in(A_sym; name=:x, kind=A_kind) do x, ctx_x
        fx = apply_term(f_sym, x; context=ctx_x)
        _instantiate_binary_relation(rel_schema, x, fx)
    end
end

"""Graph correspondence axiom for `f : A → B`: `∀x∈A, ∀y∈B, R(x, y) ⇔ y =_B f(x)`."""
function _func_rel_graph_correspondence_formula(
        A_sym::FormalTerm, A_kind::FormalKind,
        B_sym::FormalTerm, B_kind::FormalKind,
        f_sym::FormalTerm, rel_schema::FormalFormula)
    return forall_in(A_sym; name=:x, kind=A_kind) do x, ctx_x
        forall_in(B_sym; name=:y, kind=B_kind, context=ctx_x) do y, ctx_xy
            fx = apply_term(f_sym, x; context=ctx_xy)
            iff_formula(
                _instantiate_binary_relation(rel_schema, x, y),
                element_equality_formula(B_sym, y, fx; formation_context=ctx_xy))
        end
    end
end

"""Build the bounded-separation predicate `P_Γ(p) := R(π₁(p), π₂(p))` with `BV0 = p`."""
function _func_rel_graph_predicate(
        P_sym::FormalTerm, P_kind::FormalKind,
        pi1_sym::FormalTerm, pi2_sym::FormalTerm,
        rel_schema::FormalFormula)
    f = forall_in(P_sym; name=:p, kind=P_kind) do p, ctx_p
        p1 = apply_term(pi1_sym, p; context=ctx_p)
        p2 = apply_term(pi2_sym, p; context=ctx_p)
        _instantiate_binary_relation(rel_schema, p1, p2)
    end
    return f.body
end

# ---------------------------------------------------------------------------
# Specification & Provenance Registry (In-Memory Basis Index keyed by Digest)
# ---------------------------------------------------------------------------

struct _FunctionalRelationMapSpec
    parent_digest::SemanticDigest
    foundation_digest::SemanticDigest
    domain_carrier_ref::DeclarationRef
    codomain_carrier_ref::DeclarationRef
    relation_schema::FormalFormula
    totality_evidence_ref::DeclarationRef
    functionality_evidence_ref::DeclarationRef
    respectfulness_evidence_ref::DeclarationRef
    dependency_refs::Tuple{Vararg{DeclarationRef}}
    digest::SemanticDigest

    function _FunctionalRelationMapSpec(
            parent_digest::SemanticDigest,
            foundation_digest::SemanticDigest,
            domain_carrier_ref::DeclarationRef,
            codomain_carrier_ref::DeclarationRef,
            relation_schema::FormalFormula,
            totality_evidence_ref::DeclarationRef,
            functionality_evidence_ref::DeclarationRef,
            respectfulness_evidence_ref::DeclarationRef,
            dependency_refs::Tuple{Vararg{DeclarationRef}})
        canon_deps = _canonical_refs((
            domain_carrier_ref, codomain_carrier_ref,
            totality_evidence_ref, functionality_evidence_ref,
            respectfulness_evidence_ref, dependency_refs...))
        d = _hash_fields(_FUNC_REL_MAP_SPEC_DOMAIN,
            parent_digest.hex,
            foundation_digest.hex,
            domain_carrier_ref.semantic_id, domain_carrier_ref.digest.hex,
            codomain_carrier_ref.semantic_id, codomain_carrier_ref.digest.hex,
            semantic_digest(relation_schema).hex,
            totality_evidence_ref.semantic_id, totality_evidence_ref.digest.hex,
            functionality_evidence_ref.semantic_id, functionality_evidence_ref.digest.hex,
            respectfulness_evidence_ref.semantic_id, respectfulness_evidence_ref.digest.hex,
            _refs_digest("SetSemantics/FuncRelMapDeps/v1", canon_deps).hex)
        return new(parent_digest, foundation_digest,
            domain_carrier_ref, codomain_carrier_ref, relation_schema,
            totality_evidence_ref, functionality_evidence_ref,
            respectfulness_evidence_ref, canon_deps, d)
    end
end

struct _FunctionalRelationMapCertificate
    capability::_FoundationCapabilitySpec
    spec::_FunctionalRelationMapSpec
    map_ref::DeclarationRef
    product_carrier_ref::DeclarationRef
    graph_carrier_ref::DeclarationRef
    realization_axiom_ref::DeclarationRef
    correspondence_axiom_ref::DeclarationRef
    digest::SemanticDigest
end

# Thread-safe provenance side-table mapping `(theory_foundation_hex, map_semantic_id, map_digest_hex)`
# to its foundation-derived basis metadata for `map_interface.jl` queries.
const _FUNCTIONAL_MAP_BASIS_TABLE = Dict{Tuple{String,String,String},NamedTuple}()

function _register_functional_relation_map_basis!(
        theory::TheorySnapshot, map_decl::MapDeclaration, cert::_FunctionalRelationMapCertificate)
    key = (theory.profile.digest.hex, map_decl.semantic_id, map_decl.digest.hex)
    _FUNCTIONAL_MAP_BASIS_TABLE[key] = (
        kind = :foundation_derived,
        capability_id = cert.capability.capability_id,
        construction_kind = :FunctionalRelationMap,
        contract_mode = :STRICT_UNIQUE_EXISTENCE,
        axiom_rules = cert.capability.axiom_rules,
        graph_carrier_ref = cert.graph_carrier_ref,
        product_carrier_ref = cert.product_carrier_ref,
        has_representative_realization = true,
        has_computable_realization = false,
    )
    return nothing
end

function _has_functional_relation_map_basis(theory::TheorySnapshot, map_decl::MapDeclaration)
    key = (theory.profile.digest.hex, map_decl.semantic_id, map_decl.digest.hex)
    return haskey(_FUNCTIONAL_MAP_BASIS_TABLE, key)
end

function _lookup_functional_relation_map_basis(theory::TheorySnapshot, map_decl::MapDeclaration)
    key = (theory.profile.digest.hex, map_decl.semantic_id, map_decl.digest.hex)
    return get(_FUNCTIONAL_MAP_BASIS_TABLE, key, nothing)
end

# ---------------------------------------------------------------------------
# ST2 Provider Registration
# ---------------------------------------------------------------------------

function _st2_set_theory_provider()
    st1 = _st1_set_theory_provider()
    f_digest = _SEMANTIC_SET_CORE_DIGEST

    issuer_spec = _OriginIssuerSpec(
        f_digest,
        "settheory.functional_relation_map.v1",
        _FUNC_REL_MAP_PARAM_SCHEMA,
        Int(_FUNC_REL_MAP_PARAM_VERSION))
    trust_digest = _hash_fields("SetSemantics/ST2TrustDigest/v1",
        f_digest.hex, "settheory.functional_relation_map.v1", _FUNC_REL_MAP_PARAM_SCHEMA)

    cap_st2 = _FoundationCapabilitySpec(
        f_digest,
        "SemanticSetCore",
        "settheory.functional_relation_map.v1",
        1,
        :FunctionalRelationMap,
        :STRICT_UNIQUE_EXISTENCE,
        (:Pairing, :ExactUnion, :BoundedSeparation, :Extensionality, :UniqueChoice),
        _EQ_FOUNDATION_EXTENSIONAL,
        issuer_spec,
        trust_digest)

    caps = _FoundationCapabilityRegistry((st1.capabilities.specs..., cap_st2))
    return (capabilities=caps, issuers=st1.issuers)
end

# ---------------------------------------------------------------------------
# Spec Builder & Admission Pipeline
# ---------------------------------------------------------------------------

function _verify_evidence_statement(
        theory::TheorySnapshot, ref::DeclarationRef, expected::FormalFormula, label::AbstractString)
    decl = lookup(theory, ref)
    stmt = if decl isa Theorem
        statement(decl)
    elseif decl isa Axiom
        statement(decl)
    else
        throw(ArgumentError("$label evidence $(ref.semantic_id) must be an admitted Theorem or Axiom"))
    end
    _ir_equal(stmt, expected) || throw(ArgumentError(
        "$label evidence statement does not match required formula"))
    return decl
end

function _build_functional_relation_map_spec(
        theory::TheorySnapshot,
        domain_decl::AbstractCarrierDeclaration,
        codomain_decl::AbstractCarrierDeclaration,
        relation_schema::FormalFormula,
        totality_ref::DeclarationRef,
        functionality_ref::DeclarationRef,
        respectfulness_ref::DeclarationRef)
    verify_carrier_in_theory(theory, domain_decl)
    verify_carrier_in_theory(theory, codomain_decl)

    # ST2-A CRITICAL GUARD: Strict equality required on codomain B!
    cod_eq = carrier_equality_interpretation(codomain_decl)
    _is_strict_equality_interpretation(cod_eq) || throw(ArgumentError(
        "ST2-A strictness violation: codomain $(semantic_id(codomain_decl)) has equality " *
        "interpretation '$cod_eq' (non-trivial setoid). Automatic representative-valued " *
        "MapDeclaration formation requires strict equality ('eq.foundation.extensional.v1' " *
        "or 'eq.strict.set.v1'); use RelationalOperation or quotient-valued map instead."))

    A_sym = formal_symbol(domain_decl)
    B_sym = formal_symbol(codomain_decl)
    A_kind = element_kind(domain_decl)
    B_kind = element_kind(codomain_decl)

    _verify_binary_relation_schema(relation_schema, A_sym, A_kind, B_sym, B_kind)

    expected_tot = _func_rel_totality_formula(A_sym, A_kind, B_sym, B_kind, relation_schema)
    expected_fn  = _func_rel_functionality_formula(A_sym, A_kind, B_sym, B_kind, relation_schema)
    expected_rsp = _func_rel_respectfulness_formula(A_sym, A_kind, B_sym, B_kind, relation_schema)

    _verify_evidence_statement(theory, totality_ref, expected_tot, "totality")
    _verify_evidence_statement(theory, functionality_ref, expected_fn, "strict functionality")
    _verify_evidence_statement(theory, respectfulness_ref, expected_rsp, "input respectfulness")

    dom_ref = declaration_ref(domain_decl)
    cod_ref = declaration_ref(codomain_decl)
    return _FunctionalRelationMapSpec(
        theory.digest, theory.profile.digest,
        dom_ref, cod_ref, relation_schema,
        totality_ref, functionality_ref, respectfulness_ref,
        (dom_ref, cod_ref, totality_ref, functionality_ref, respectfulness_ref))
end

"""Admit a foundation-constructed functional-relation map `f : A → B` into `theory`:
1. Verifies capability `settheory.functional_relation_map.v1` and spec.
2. Constructs `P = A × B` via ST1 (`settheory.cartesian_product.v1`).
3. Forms function graph `Γ_f = {p ∈ P : R(π₁(p), π₂(p))}` via ST0 (`settheory.bounded_separation.v1`).
4. Admits `f : A → B` (`MapDeclaration`) with foundation-certified defining extension axioms:
   - `∀x∈A, R(x, f(x))`
   - `∀x∈A, ∀y∈B, R(x, y) ⇔ y =_B f(x)`
"""
function _admit_functional_relation_map(
        theory::TheorySnapshot,
        spec::_FunctionalRelationMapSpec,
        cap_registry::_FoundationCapabilityRegistry,
        issuer_registry::_ClosedIssuerRegistry,
        cap_id::AbstractString,
        map_key::AbstractString;
        display_name::AbstractString=String(map_key),
        product_key::AbstractString="$(map_key)_prod",
        product_name::AbstractString="$(display_name)_Prod",
        graph_key::AbstractString="$(map_key)_graph",
        graph_name::AbstractString="$(display_name)_Graph")
    spec.parent_digest == theory.digest || throw(ArgumentError(
        "FunctionalRelationMapSpec parent_digest does not match TheorySnapshot"))
    spec.foundation_digest == theory.profile.digest || throw(ArgumentError(
        "FunctionalRelationMapSpec foundation_digest does not match TheorySnapshot"))

    cap = _lookup_foundation_capability(cap_registry, cap_id, theory.profile.digest)
    cap === nothing && throw(ArgumentError(
        "foundation capability $cap_id is not enabled for this foundation"))
    cap.active || throw(ArgumentError(
        "foundation capability $cap_id is inactive or revoked"))
    cap.construction_kind === :FunctionalRelationMap || throw(ArgumentError(
        "capability $(cap.capability_id) is not a functional_relation_map capability"))

    domain_decl = lookup(theory, spec.domain_carrier_ref)
    codomain_decl = lookup(theory, spec.codomain_carrier_ref)
    domain_decl isa AbstractCarrierDeclaration || throw(ArgumentError("domain is not a carrier"))
    codomain_decl isa AbstractCarrierDeclaration || throw(ArgumentError("codomain is not a carrier"))

    # Re-verify strictness on codomain (defense in depth)
    cod_eq = carrier_equality_interpretation(codomain_decl)
    _is_strict_equality_interpretation(cod_eq) || throw(ArgumentError(
        "codomain $(semantic_id(codomain_decl)) lacks strict equality interpretation"))

    A_sym = formal_symbol(domain_decl)
    B_sym = formal_symbol(codomain_decl)
    A_kind = element_kind(domain_decl)
    B_kind = element_kind(codomain_decl)

    # Re-verify all three evidence statements in `theory`
    _verify_evidence_statement(theory, spec.totality_evidence_ref,
        _func_rel_totality_formula(A_sym, A_kind, B_sym, B_kind, spec.relation_schema), "totality")
    _verify_evidence_statement(theory, spec.functionality_evidence_ref,
        _func_rel_functionality_formula(A_sym, A_kind, B_sym, B_kind, spec.relation_schema), "strict functionality")
    _verify_evidence_statement(theory, spec.respectfulness_evidence_ref,
        _func_rel_respectfulness_formula(A_sym, A_kind, B_sym, B_kind, spec.relation_schema), "input respectfulness")

    # Step 1: Construct P = A × B via ST1
    prod_spec = _build_cartesian_product_spec(theory, domain_decl, codomain_decl)
    prod_res = _admit_cartesian_product(
        theory, prod_spec, cap_registry, issuer_registry,
        "settheory.cartesian_product.v1", product_key;
        display_name=product_name,
        proj1_key="$(product_key)_p1", proj1_name="$(product_name)_P1",
        proj2_key="$(product_key)_p2", proj2_name="$(product_name)_P2")
    t1 = prod_res.theory

    # Step 2: Construct Γ_f = {p ∈ P : R(π₁(p), π₂(p))} via ST0 Bounded Separation
    P_decl = prod_res.carrier
    P_sym = formal_symbol(P_decl)
    P_kind = element_kind(P_decl)
    pi1_sym = formal_symbol(prod_res.proj1)
    pi2_sym = formal_symbol(prod_res.proj2)

    graph_pred = _func_rel_graph_predicate(P_sym, P_kind, pi1_sym, pi2_sym, spec.relation_schema)
    graph_compat_formula = _bounded_separation_compatibility_formula(P_sym, P_kind, graph_pred)
    t2, graph_compat_ax = declare_axiom(
        t1, "$(graph_key)_compat", "$(graph_name) Graph Compatibility", graph_compat_formula)

    sep_spec = _build_bounded_separation_spec(
        t2, P_decl,
        (p, ctx_p) -> _instantiate_binary_relation(
            spec.relation_schema,
            apply_term(pi1_sym, p; context=ctx_p),
            apply_term(pi2_sym, p; context=ctx_p)),
        graph_compat_ax)
    graph_res = _admit_bounded_separation(
        t2, sep_spec, cap_registry, issuer_registry,
        "settheory.bounded_separation.v1", graph_key;
        display_name=graph_name,
        inclusion_key="$(graph_key)_incl", inclusion_name="$(graph_name)_Incl")
    t3 = graph_res.theory

    # Step 3: Admit f : A → B (MapDeclaration, total & respectful)
    map_cand = map_candidate(t3, String(map_key), String(display_name),
        domain_decl, domain_decl, codomain_decl)
    map_obls = Tuple(assume_obligation(t3, map_cand, lbl) for (lbl, _) in required_obligations(t3, map_cand))
    t4, map_decl = admit_mathematical(t3, map_cand, map_obls)
    map_resp_ref = only(filter(r -> r.label == "map.respectfulness",
        admission_assumption_refs(t4, map_decl)))
    f_sym = formal_symbol(map_decl)

    # Step 4: Admit foundation-certified defining extension axioms (NOT KernelChecked)
    real_formula = _func_rel_realization_formula(A_sym, A_kind, f_sym, spec.relation_schema)
    t5, real_ax = declare_axiom(
        t4, "$(map_key)_realizes_relation", "$(display_name) Realizes Relation", real_formula)

    corr_formula = _func_rel_graph_correspondence_formula(
        A_sym, A_kind, B_sym, B_kind, f_sym, spec.relation_schema)
    t6, corr_ax = declare_axiom(
        t5, "$(map_key)_graph_correspondence", "$(display_name) Graph Correspondence", corr_formula)

    cert_digest = _hash_fields("SetSemantics/FunctionalRelationMapCert/v1",
        cap.capability_id, spec.digest.hex,
        map_decl.semantic_id, map_decl.digest.hex,
        prod_res.carrier.semantic_id, graph_res.carrier.semantic_id,
        real_ax.semantic_id, corr_ax.semantic_id)

    cert = _FunctionalRelationMapCertificate(
        cap, spec, declaration_ref(map_decl),
        declaration_ref(prod_res.carrier), declaration_ref(graph_res.carrier),
        declaration_ref(real_ax), declaration_ref(corr_ax), cert_digest)

    _register_functional_relation_map_basis!(t6, map_decl, cert)

    return (
        theory = t6,
        map_decl = map_decl,
        map_resp_ref = map_resp_ref,
        product_result = prod_res,
        graph_result = graph_res,
        realization_axiom = real_ax,
        correspondence_axiom = corr_ax,
        certificate = cert,
        spec = spec,
    )
end
