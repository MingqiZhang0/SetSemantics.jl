# Stage ALG5: Group Homomorphisms.
#
# Distinguishes an ordinary total map `f : S_G → S_H` from a validated `GroupHomomorphism`,
# which requires explicit multiplication-preservation evidence (`Axiom` or `Theorem`).

struct GroupHomomorphism
    domain_group::Group
    codomain_group::Group
    map_decl::MapDeclaration
    map_sym::FormalTerm
    map_resp_ref::Any
    preserves_multiplication::AlgebraicEvidence
end

function group_homomorphism(theory::TheorySnapshot, G::Group, H::Group,
        f_decl::MapDeclaration, f_resp_ref, mult_pres_ev::AlgebraicEvidence)
    SG = algebra_carrier(G).decl
    SH = algebra_carrier(H).decl
    f_decl.source_ref == declaration_ref(SG) &&
        f_decl.domain_ref == declaration_ref(SG) &&
        f_decl.target_ref == declaration_ref(SH) ||
        throw(ArgumentError("Homomorphism map endpoints must match domain/codomain group carriers"))
    f_sym = formal_symbol(f_decl)
    expected = multiplication_preservation_formula(operation(G), operation(H), f_sym)
    _verify_evidence(theory, mult_pres_ev, expected, "multiplication preservation")
    return GroupHomomorphism(G, H, f_decl, f_sym, f_resp_ref, mult_pres_ev)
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
