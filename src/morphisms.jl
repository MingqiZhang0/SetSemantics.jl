# Stage ALG5 & ALG-G2: Group Homomorphisms, Identity Homomorphism, Composition & Isomorphism.
#
# - `GroupHomomorphism` distinguishes an ordinary total map `f : S_G → S_H` from a validated
#   homomorphism with verified multiplication-preservation evidence (`Axiom` or `Theorem`).
# - `identity_map_formula` expresses `∀x∈S, id(x) =_S x` (explicit identity-map contract).
# - `map_composition_formula` expresses `∀x∈S_G, h(x) =_K g(f(x))` (explicit composition contract).
# - `GroupIsomorphism` is constructive: it requires explicit bidirectional homomorphisms
#   `f : G → H` and `g : H → G` together with verified roundtrip laws `g∘f = id_G` and `f∘g = id_H`.

struct GroupHomomorphism
    domain_group::Group
    codomain_group::Group
    map_decl::MapDeclaration
    map_sym::FormalTerm
    map_resp_ref::Any
    preserves_multiplication::AlgebraicEvidence

    function GroupHomomorphism(::_AlgebraToken, domain_group::Group, codomain_group::Group,
            map_decl::MapDeclaration, map_sym::FormalTerm, map_resp_ref,
            preserves_multiplication::AlgebraicEvidence)
        return new(domain_group, codomain_group, map_decl, map_sym, map_resp_ref, preserves_multiplication)
    end
end

function group_homomorphism(theory::TheorySnapshot, G::Group, H::Group,
        f_decl::MapDeclaration, f_resp_ref, mult_pres_ev::AlgebraicEvidence)
    _verify_group_in_theory(theory, G, "Homomorphism domain group")
    _verify_group_in_theory(theory, H, "Homomorphism codomain group")
    SG = algebra_carrier(G).decl
    SH = algebra_carrier(H).decl
    _verify_total_map_in_theory(theory, f_decl, f_resp_ref, SG, SH, "Homomorphism map")
    f_sym = formal_symbol(f_decl)
    expected = multiplication_preservation_formula(operation(G), operation(H), f_sym)
    _verify_evidence(theory, mult_pres_ev, expected, "multiplication preservation")
    return GroupHomomorphism(_AlgebraToken(), G, H, f_decl, f_sym, f_resp_ref, mult_pres_ev)
end

function _verify_group_homomorphism_in_theory(theory::TheorySnapshot, hom::GroupHomomorphism, label::String="GroupHomomorphism")
    _verify_group_in_theory(theory, hom.domain_group, "$(label) domain")
    _verify_group_in_theory(theory, hom.codomain_group, "$(label) codomain")
    _verify_total_map_in_theory(theory, hom.map_decl, hom.map_resp_ref,
        algebra_carrier(hom.domain_group).decl, algebra_carrier(hom.codomain_group).decl, "$(label) map")
    _verify_evidence(theory, hom.preserves_multiplication,
        multiplication_preservation_formula(operation(hom.domain_group), operation(hom.codomain_group), hom.map_sym),
        "$(label) multiplication preservation")
    return hom
end

"""
    declare_group_homomorphism(theory, G::Group, H::Group, prefix::String, name::String)
        -> (TheorySnapshot, GroupHomomorphism)

Admit a total map `f : S_G → S_H` and declare its multiplication-preservation axiom.
"""
function declare_group_homomorphism(theory::TheorySnapshot, G::Group, H::Group,
        prefix::String, name::String)
    t1, f_decl, f_sym, f_resp = _admit_total_map(theory, "$(prefix).f", "$(name) map", algebra_carrier(G).decl, algebra_carrier(H).decl)
    mp_f = multiplication_preservation_formula(operation(G), operation(H), f_sym)
    t2, mp_ax = declare_axiom(t1, "$(prefix).preserves_mul", "$(name) multiplication preservation", mp_f)
    return t2, group_homomorphism(t2, G, H, f_decl, f_resp, mp_ax)
end

"""
    identity_map_formula(S_sym::FormalTerm, id_sym::FormalTerm)

Formula: `∀x∈S, id(x) =_S x`.
"""
function identity_map_formula(S_sym::FormalTerm, id_sym::FormalTerm)
    return forall_in(S_sym, x -> element_equality_formula(S_sym, apply_term(id_sym, x), x))
end

"""
    map_composition_formula(SG_sym::FormalTerm, SK_sym::FormalTerm,
        f_sym::FormalTerm, g_sym::FormalTerm, h_sym::FormalTerm)

Formula: `∀x∈S_G, h(x) =_K g(f(x))`.
"""
function map_composition_formula(SG_sym::FormalTerm, SK_sym::FormalTerm,
        f_sym::FormalTerm, g_sym::FormalTerm, h_sym::FormalTerm)
    return forall_in(SG_sym, x ->
        element_equality_formula(SK_sym, apply_term(h_sym, x), apply_term(g_sym, apply_term(f_sym, x)))
    )
end

"""
    roundtrip_identity_formula(S_sym::FormalTerm, f_sym::FormalTerm, g_sym::FormalTerm)

Formula: `∀x∈S, g(f(x)) =_S x`.
"""
function roundtrip_identity_formula(S_sym::FormalTerm, f_sym::FormalTerm, g_sym::FormalTerm)
    return forall_in(S_sym, x ->
        element_equality_formula(S_sym, apply_term(g_sym, apply_term(f_sym, x)), x)
    )
end

struct GroupIsomorphism
    forward::GroupHomomorphism
    backward::GroupHomomorphism
    left_roundtrip::AlgebraicEvidence   # ∀x∈G, g(f(x)) =_G x
    right_roundtrip::AlgebraicEvidence  # ∀y∈H, f(g(y)) =_H y

    function GroupIsomorphism(::_AlgebraToken, forward::GroupHomomorphism,
            backward::GroupHomomorphism, left_roundtrip::AlgebraicEvidence,
            right_roundtrip::AlgebraicEvidence)
        return new(forward, backward, left_roundtrip, right_roundtrip)
    end
end

"""
    group_isomorphism(theory::TheorySnapshot, fwd::GroupHomomorphism, bwd::GroupHomomorphism,
        left_rt::AlgebraicEvidence, right_rt::AlgebraicEvidence) -> GroupIsomorphism

Construct a qualified constructive `GroupIsomorphism` from bidirectional homomorphisms
`fwd : G → H` and `bwd : H → G` and verified roundtrip evidence `bwd ∘ fwd = id_G`, `fwd ∘ bwd = id_H`.
"""
function group_isomorphism(theory::TheorySnapshot, fwd::GroupHomomorphism, bwd::GroupHomomorphism,
        left_rt::AlgebraicEvidence, right_rt::AlgebraicEvidence)
    _verify_group_homomorphism_in_theory(theory, fwd, "Isomorphism forward")
    _verify_group_homomorphism_in_theory(theory, bwd, "Isomorphism backward")
    structure_identity(fwd.domain_group) == structure_identity(bwd.codomain_group) ||
        throw(ArgumentError("Isomorphism domain/codomain mismatch: fwd.domain_group != bwd.codomain_group"))
    structure_identity(fwd.codomain_group) == structure_identity(bwd.domain_group) ||
        throw(ArgumentError("Isomorphism codomain/domain mismatch: fwd.codomain_group != bwd.domain_group"))
    SG = algebra_carrier(fwd.domain_group).symbol
    SH = algebra_carrier(fwd.codomain_group).symbol
    _verify_evidence(theory, left_rt, roundtrip_identity_formula(SG, fwd.map_sym, bwd.map_sym), "isomorphism left roundtrip")
    _verify_evidence(theory, right_rt, roundtrip_identity_formula(SH, bwd.map_sym, fwd.map_sym), "isomorphism right roundtrip")
    return GroupIsomorphism(_AlgebraToken(), fwd, bwd, left_rt, right_rt)
end
