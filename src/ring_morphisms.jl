# Stage P2A-RM: Ring Homomorphisms & Unital Ring Homomorphisms.
#
# - `RingHomomorphism`: a map `f : R → S` that is an additive `GroupHomomorphism` and preserves
#   ring multiplication. Automatically inherits `f(0_R) = 0_S` and `f(-a) = -f(a)` via
#   `prove_homomorphism_preserves_identity(theory, rh.additive_hom)` and
#   `prove_homomorphism_preserves_inverse(theory, rh.additive_hom)`.
# - `UnitalRingHomomorphism`: explicitly requires multiplicative identity preservation
#   `∀x∈R, ∀y∈S, f(1_R(x)) =_S 1_S(y)`.

struct RingHomomorphism
    domain_ring::Ring
    codomain_ring::Ring
    additive_hom::GroupHomomorphism
    preserves_multiplication::AlgebraicEvidence

    function RingHomomorphism(::_AlgebraToken, domain_ring::Ring, codomain_ring::Ring,
            additive_hom::GroupHomomorphism, preserves_multiplication::AlgebraicEvidence)
        return new(domain_ring, codomain_ring, additive_hom, preserves_multiplication)
    end
end

function ring_homomorphism(theory::TheorySnapshot, R::Ring, S::Ring,
        add_hom::GroupHomomorphism, mul_pres_ev::AlgebraicEvidence)
    _verify_ring_in_theory(theory, R, "RingHomomorphism domain")
    _verify_ring_in_theory(theory, S, "RingHomomorphism codomain")
    _verify_group_homomorphism_in_theory(theory, add_hom, "RingHomomorphism additive")
    structure_identity(add_hom.domain_group) == structure_identity(forget_to_group(R.additive)) ||
        throw(ArgumentError("RingHomomorphism additive domain group does not match R.additive"))
    structure_identity(add_hom.codomain_group) == structure_identity(forget_to_group(S.additive)) ||
        throw(ArgumentError("RingHomomorphism additive codomain group does not match S.additive"))
    expected = multiplication_preservation_formula(multiplicative_operation(R), multiplicative_operation(S), add_hom.map_sym)
    _verify_evidence(theory, mul_pres_ev, expected, "RingHomomorphism multiplication preservation")
    return RingHomomorphism(_AlgebraToken(), R, S, add_hom, mul_pres_ev)
end

function declare_ring_homomorphism(theory::TheorySnapshot, R::Ring, S::Ring,
        prefix::String, name::String)
    _verify_ring_in_theory(theory, R, "declare_ring_homomorphism domain")
    _verify_ring_in_theory(theory, S, "declare_ring_homomorphism codomain")
    t1, add_hom = declare_group_homomorphism(theory, forget_to_group(R.additive), forget_to_group(S.additive),
        "$(prefix).add", "$(name) additive")
    mp_f = multiplication_preservation_formula(multiplicative_operation(R), multiplicative_operation(S), add_hom.map_sym)
    t2, mp_ax = declare_axiom(t1, "$(prefix).preserves_mul", "$(name) multiplication preservation", mp_f)
    return t2, ring_homomorphism(t2, R, S, add_hom, mp_ax)
end

"""
    unital_one_preservation_formula(R::UnitalRing, S::UnitalRing, f_sym::FormalTerm)

Formula: `∀x∈R, ∀y∈S, f(1_R(x)) =_S 1_S(y)`.
"""
function unital_one_preservation_formula(R::UnitalRing, S::UnitalRing, f_sym::FormalTerm)
    SR = algebra_carrier(R).symbol; SS = algebra_carrier(S).symbol
    oR = one_sym(R); oS = one_sym(S)
    return forall_in(SR, x ->
        forall_in(SS, y ->
            element_equality_formula(SS, apply_term(f_sym, apply_term(oR, x)), apply_term(oS, y))
        )
    )
end

struct UnitalRingHomomorphism
    domain_ring::UnitalRing
    codomain_ring::UnitalRing
    ring_hom::RingHomomorphism
    preserves_one::AlgebraicEvidence

    function UnitalRingHomomorphism(::_AlgebraToken, domain_ring::UnitalRing, codomain_ring::UnitalRing,
            ring_hom::RingHomomorphism, preserves_one::AlgebraicEvidence)
        return new(domain_ring, codomain_ring, ring_hom, preserves_one)
    end
end

function _verify_ring_homomorphism_in_theory(theory::TheorySnapshot, rh::RingHomomorphism, label::String="RingHomomorphism")
    _verify_ring_in_theory(theory, rh.domain_ring, "$(label) domain")
    _verify_ring_in_theory(theory, rh.codomain_ring, "$(label) codomain")
    _verify_group_homomorphism_in_theory(theory, rh.additive_hom, "$(label) additive")
    expected = multiplication_preservation_formula(
        multiplicative_operation(rh.domain_ring),
        multiplicative_operation(rh.codomain_ring),
        rh.additive_hom.map_sym)
    _verify_evidence(theory, rh.preserves_multiplication, expected, "$(label) multiplication preservation")
    return rh
end

function unital_ring_homomorphism(theory::TheorySnapshot, R::UnitalRing, S::UnitalRing,
        rh::RingHomomorphism, one_pres_ev::AlgebraicEvidence)
    _verify_unital_ring_in_theory(theory, R, "UnitalRingHomomorphism domain")
    _verify_unital_ring_in_theory(theory, S, "UnitalRingHomomorphism codomain")
    _verify_ring_homomorphism_in_theory(theory, rh, "UnitalRingHomomorphism ring homomorphism")
    structure_identity(rh.domain_ring) == structure_identity(R.ring) ||
        throw(ArgumentError("UnitalRingHomomorphism domain ring mismatch"))
    structure_identity(rh.codomain_ring) == structure_identity(S.ring) ||
        throw(ArgumentError("UnitalRingHomomorphism codomain ring mismatch"))
    _verify_evidence(theory, one_pres_ev, unital_one_preservation_formula(R, S, rh.additive_hom.map_sym),
        "UnitalRingHomomorphism multiplicative identity preservation")
    return UnitalRingHomomorphism(_AlgebraToken(), R, S, rh, one_pres_ev)
end
