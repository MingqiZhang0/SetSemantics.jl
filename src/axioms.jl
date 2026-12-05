# Mathematical axiom formula generators for Algebra.jl.
# Every axiom corresponds to a genuine FormalFormula over the carrier and binary operation.

"""
    associativity_formula(op::BinaryOperation)

Associativity over the product presentation `(P, p1, p2, mu)`:
`∀p,q,r,s∈P, ((p2(p) =_S p1(q) ∧ p1(r) =_S mu(p)) ∧ (p2(r) =_S p2(q) ∧ (p1(s) =_S p1(p) ∧ p2(s) =_S mu(q)))) ⇒ mu(r) =_S mu(s)`.
This states `(a · b) · c =_S a · (b · c)` for all `a, b, c ∈ S`.
"""
function associativity_formula(op::BinaryOperation)
    S = op.carrier.symbol
    P = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym
    p2 = op.presentation.proj2_sym
    mu = op.op_sym
    return forall_in(P, p ->
        forall_in(P, q ->
            forall_in(P, r ->
                forall_in(P, s ->
                    implies_formula(
                        and_formula(
                            and_formula(
                                element_equality_formula(S, apply_term(p2, p), apply_term(p1, q)),
                                element_equality_formula(S, apply_term(p1, r), apply_term(mu, p))
                            ),
                            and_formula(
                                element_equality_formula(S, apply_term(p2, r), apply_term(p2, q)),
                                and_formula(
                                    element_equality_formula(S, apply_term(p1, s), apply_term(p1, p)),
                                    element_equality_formula(S, apply_term(p2, s), apply_term(mu, q))
                                )
                            )
                        ),
                        element_equality_formula(S, apply_term(mu, r), apply_term(mu, s))
                    )
                )
            )
        )
    )
end

"""
    left_identity_formula(op::BinaryOperation, e::FormalTerm; formation_context=nothing)

Left identity law for `e ∈ S`: `∀p∈P, p1(p) =_S e ⇒ mu(p) =_S p2(p)`.
"""
function left_identity_formula(op::BinaryOperation, e::FormalTerm; formation_context=nothing)
    S = op.carrier.symbol
    P = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym
    p2 = op.presentation.proj2_sym
    mu = op.op_sym
    if formation_context === nothing
        return forall_in(P, p ->
            implies_formula(
                element_equality_formula(S, apply_term(p1, p), e),
                element_equality_formula(S, apply_term(mu, p), apply_term(p2, p))
            )
        )
    else
        return forall_in(P, p ->
            implies_formula(
                element_equality_formula(S, apply_term(p1, p), e; formation_context=formation_context),
                element_equality_formula(S, apply_term(mu, p), apply_term(p2, p); formation_context=formation_context)
            );
            context=formation_context
        )
    end
end

"""
    right_identity_formula(op::BinaryOperation, e::FormalTerm; formation_context=nothing)

Right identity law for `e ∈ S`: `∀p∈P, p2(p) =_S e ⇒ mu(p) =_S p1(p)`.
"""
function right_identity_formula(op::BinaryOperation, e::FormalTerm; formation_context=nothing)
    S = op.carrier.symbol
    P = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym
    p2 = op.presentation.proj2_sym
    mu = op.op_sym
    if formation_context === nothing
        return forall_in(P, p ->
            implies_formula(
                element_equality_formula(S, apply_term(p2, p), e),
                element_equality_formula(S, apply_term(mu, p), apply_term(p1, p))
            )
        )
    else
        return forall_in(P, p ->
            implies_formula(
                element_equality_formula(S, apply_term(p2, p), e; formation_context=formation_context),
                element_equality_formula(S, apply_term(mu, p), apply_term(p1, p); formation_context=formation_context)
            );
            context=formation_context
        )
    end
end

"""
    left_inverse_formula(op::BinaryOperation, e::FormalTerm, inv_sym::FormalTerm)

Left inverse law for explicit inverse map `inv : S → S` and identity `e ∈ S`:
`∀p∈P, p1(p) =_S inv(p2(p)) ⇒ mu(p) =_S e`.
"""
function constant_map_formula(S_sym::FormalTerm, e_map_sym::FormalTerm)
    return forall_in(S_sym, x ->
        forall_in(S_sym, y ->
            element_equality_formula(S_sym, apply_term(e_map_sym, x), apply_term(e_map_sym, y))
        )
    )
end

function monoid_left_identity_formula(op::BinaryOperation, e_map_sym::FormalTerm)
    S = op.carrier.symbol
    P = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym
    p2 = op.presentation.proj2_sym
    mu = op.op_sym
    return forall_in(P, p ->
        implies_formula(
            element_equality_formula(S, apply_term(p1, p), apply_term(e_map_sym, apply_term(p2, p))),
            element_equality_formula(S, apply_term(mu, p), apply_term(p2, p))
        )
    )
end

function monoid_right_identity_formula(op::BinaryOperation, e_map_sym::FormalTerm)
    S = op.carrier.symbol
    P = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym
    p2 = op.presentation.proj2_sym
    mu = op.op_sym
    return forall_in(P, p ->
        implies_formula(
            element_equality_formula(S, apply_term(p2, p), apply_term(e_map_sym, apply_term(p1, p))),
            element_equality_formula(S, apply_term(mu, p), apply_term(p1, p))
        )
    )
end

"""
    left_inverse_formula(op::BinaryOperation, e_map_sym::FormalTerm, inv_sym::FormalTerm)

Left inverse law for explicit inverse map `inv : S → S` and constant identity map `e : S → S`:
`∀p∈P, p1(p) =_S inv(p2(p)) ⇒ mu(p) =_S e(p2(p))`.
"""
function left_inverse_formula(op::BinaryOperation, e_map_sym::FormalTerm, inv_sym::FormalTerm)
    S = op.carrier.symbol
    P = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym
    p2 = op.presentation.proj2_sym
    mu = op.op_sym
    return forall_in(P, p ->
        implies_formula(
            element_equality_formula(S, apply_term(p1, p), apply_term(inv_sym, apply_term(p2, p))),
            element_equality_formula(S, apply_term(mu, p), apply_term(e_map_sym, apply_term(p2, p)))
        )
    )
end

"""
    right_inverse_formula(op::BinaryOperation, e_map_sym::FormalTerm, inv_sym::FormalTerm)

Right inverse law for explicit inverse map `inv : S → S` and constant identity map `e : S → S`:
`∀p∈P, p2(p) =_S inv(p1(p)) ⇒ mu(p) =_S e(p1(p))`.
"""
function right_inverse_formula(op::BinaryOperation, e_map_sym::FormalTerm, inv_sym::FormalTerm)
    S = op.carrier.symbol
    P = op.presentation.product_carrier.symbol
    p1 = op.presentation.proj1_sym
    p2 = op.presentation.proj2_sym
    mu = op.op_sym
    return forall_in(P, p ->
        implies_formula(
            element_equality_formula(S, apply_term(p2, p), apply_term(inv_sym, apply_term(p1, p))),
            element_equality_formula(S, apply_term(mu, p), apply_term(e_map_sym, apply_term(p1, p)))
        )
    )
end

"""
    multiplication_preservation_formula(opG::BinaryOperation, opH::BinaryOperation, f_sym::FormalTerm)

Group/Magma homomorphism multiplication preservation:
`∀pG∈P_G, ∀pH∈P_H, (pH1(pH) =_H f(pG1(pG)) ∧ pH2(pH) =_H f(pG2(pG))) ⇒ f(mu_G(pG)) =_H mu_H(pH)`.
"""
function multiplication_preservation_formula(opG::BinaryOperation, opH::BinaryOperation, f_sym::FormalTerm)
    SH = opH.carrier.symbol
    PG = opG.presentation.product_carrier.symbol
    PH = opH.presentation.product_carrier.symbol
    pG1 = opG.presentation.proj1_sym
    pG2 = opG.presentation.proj2_sym
    muG = opG.op_sym
    pH1 = opH.presentation.proj1_sym
    pH2 = opH.presentation.proj2_sym
    muH = opH.op_sym
    return forall_in(PG, pG ->
        forall_in(PH, pH ->
            implies_formula(
                and_formula(
                    element_equality_formula(SH, apply_term(pH1, pH), apply_term(f_sym, apply_term(pG1, pG))),
                    element_equality_formula(SH, apply_term(pH2, pH), apply_term(f_sym, apply_term(pG2, pG)))
                ),
                element_equality_formula(SH, apply_term(f_sym, apply_term(muG, pG)), apply_term(muH, pH))
            )
        )
    )
end
