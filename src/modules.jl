# Stages P2A-M & P2A-L: LeftSemimodule, LeftModule, RightModule, Bimodule, VectorSpace,
# ModuleHomomorphism & LinearMap.
#
# All scalar actions use genuine multi-sorted `HeterogeneousBinaryOperation`s:
#   - Left action:  λ : R × M → M  (distinct setoid equalities =_R and =_M)
#   - Right action: ρ : M × R → M  (distinct from left action; non-commutative rings supported)
#
# In `LeftModule` (over a `UnitalRing`), `0_R·m = 0_M` and `r·0_M = 0_M` are NOT axioms;
# they are proved as KernelChecked theorems MT1/MT2 in `src/theorems/module_theorems.jl`.

# ---------------------------------------------------------------------------
# Heterogeneous Scalar Action Formulas (Left)
# ---------------------------------------------------------------------------

"""
    left_action_vector_add_formula(add_M::BinaryOperation, act::HeterogeneousBinaryOperation)

Formula: `r · (m + n) =_M (r · m) + (r · n)`.
"""
function left_action_vector_add_formula(add_M::BinaryOperation, act::HeterogeneousBinaryOperation)
    R = act.presentation.left_carrier.symbol
    M = act.presentation.right_carrier.symbol
    act.output_carrier.decl == add_M.carrier.decl ||
        throw(ArgumentError("left_action_vector_add_formula: action output carrier must match add_M carrier"))
    Padd = add_M.presentation.product_carrier.symbol
    a1 = add_M.presentation.proj1_sym; a2 = add_M.presentation.proj2_sym; add = add_M.op_sym
    Pact = act.presentation.product_carrier.symbol
    c1 = act.presentation.proj1_sym; c2 = act.presentation.proj2_sym; smul = act.op_sym
    return forall_in(Padd, s ->
        forall_in(Pact, m1 ->
            forall_in(Pact, m2 ->
                forall_in(Pact, m3 ->
                    forall_in(Padd, s2 ->
                        implies_formula(
                            and_formula(
                                and_formula(
                                    element_equality_formula(M, apply_term(c2, m1), apply_term(add, s)),
                                    and_formula(
                                        element_equality_formula(R, apply_term(c1, m2), apply_term(c1, m1)),
                                        element_equality_formula(M, apply_term(c2, m2), apply_term(a1, s))
                                    )
                                ),
                                and_formula(
                                    and_formula(
                                        element_equality_formula(R, apply_term(c1, m3), apply_term(c1, m1)),
                                        element_equality_formula(M, apply_term(c2, m3), apply_term(a2, s))
                                    ),
                                    and_formula(
                                        element_equality_formula(M, apply_term(a1, s2), apply_term(smul, m2)),
                                        element_equality_formula(M, apply_term(a2, s2), apply_term(smul, m3))
                                    )
                                )
                            ),
                            element_equality_formula(M, apply_term(smul, m1), apply_term(add, s2))
                        )
                    )
                )
            )
        )
    )
end

"""
    left_action_scalar_add_formula(add_R::BinaryOperation, add_M::BinaryOperation, act::HeterogeneousBinaryOperation)

Formula: `(r + s) · m =_M (r · m) + (s · m)`.
"""
function left_action_scalar_add_formula(add_R::BinaryOperation, add_M::BinaryOperation, act::HeterogeneousBinaryOperation)
    R = act.presentation.left_carrier.symbol
    M = act.presentation.right_carrier.symbol
    add_R.carrier.decl == act.presentation.left_carrier.decl ||
        throw(ArgumentError("left_action_scalar_add_formula: add_R carrier must match action left carrier"))
    add_M.carrier.decl == act.output_carrier.decl ||
        throw(ArgumentError("left_action_scalar_add_formula: add_M carrier must match action output carrier"))
    PR = add_R.presentation.product_carrier.symbol
    r1 = add_R.presentation.proj1_sym; r2 = add_R.presentation.proj2_sym; addR = add_R.op_sym
    PM = add_M.presentation.product_carrier.symbol
    a1 = add_M.presentation.proj1_sym; a2 = add_M.presentation.proj2_sym; addM = add_M.op_sym
    Pact = act.presentation.product_carrier.symbol
    c1 = act.presentation.proj1_sym; c2 = act.presentation.proj2_sym; smul = act.op_sym
    return forall_in(PR, s ->
        forall_in(Pact, m1 ->
            forall_in(Pact, m2 ->
                forall_in(Pact, m3 ->
                    forall_in(PM, s2 ->
                        implies_formula(
                            and_formula(
                                and_formula(
                                    element_equality_formula(R, apply_term(c1, m1), apply_term(addR, s)),
                                    and_formula(
                                        element_equality_formula(R, apply_term(c1, m2), apply_term(r1, s)),
                                        element_equality_formula(M, apply_term(c2, m2), apply_term(c2, m1))
                                    )
                                ),
                                and_formula(
                                    and_formula(
                                        element_equality_formula(R, apply_term(c1, m3), apply_term(r2, s)),
                                        element_equality_formula(M, apply_term(c2, m3), apply_term(c2, m1))
                                    ),
                                    and_formula(
                                        element_equality_formula(M, apply_term(a1, s2), apply_term(smul, m2)),
                                        element_equality_formula(M, apply_term(a2, s2), apply_term(smul, m3))
                                    )
                                )
                            ),
                            element_equality_formula(M, apply_term(smul, m1), apply_term(addM, s2))
                        )
                    )
                )
            )
        )
    )
end

"""
    left_action_assoc_formula(mul_R::BinaryOperation, act::HeterogeneousBinaryOperation)

Formula: `(r · s) · m =_M r · (s · m)`.
"""
function left_action_assoc_formula(mul_R::BinaryOperation, act::HeterogeneousBinaryOperation)
    R = act.presentation.left_carrier.symbol
    M = act.presentation.right_carrier.symbol
    PR = mul_R.presentation.product_carrier.symbol
    r1 = mul_R.presentation.proj1_sym; r2 = mul_R.presentation.proj2_sym; mulR = mul_R.op_sym
    Pact = act.presentation.product_carrier.symbol
    c1 = act.presentation.proj1_sym; c2 = act.presentation.proj2_sym; smul = act.op_sym
    return forall_in(PR, p ->
        forall_in(Pact, q ->
            forall_in(Pact, u ->
                forall_in(Pact, v ->
                    implies_formula(
                        and_formula(
                            and_formula(
                                element_equality_formula(R, apply_term(r2, p), apply_term(c1, q)),
                                element_equality_formula(R, apply_term(c1, u), apply_term(mulR, p))
                            ),
                            and_formula(
                                element_equality_formula(M, apply_term(c2, u), apply_term(c2, q)),
                                and_formula(
                                    element_equality_formula(R, apply_term(c1, v), apply_term(r1, p)),
                                    element_equality_formula(M, apply_term(c2, v), apply_term(smul, q))
                                )
                            )
                        ),
                        element_equality_formula(M, apply_term(smul, u), apply_term(smul, v))
                    )
                )
            )
        )
    )
end

"""
    left_action_unit_formula(one_R_sym::FormalTerm, act::HeterogeneousBinaryOperation)

Formula: `∀p∈P_{R×M}, ∀r∈R, p1(p) =_R 1_R(r) ⇒ smul(p) =_M p2(p)`.
"""
function left_action_unit_formula(one_R_sym::FormalTerm, act::HeterogeneousBinaryOperation)
    R = act.presentation.left_carrier.symbol
    M = act.presentation.right_carrier.symbol
    Pact = act.presentation.product_carrier.symbol
    c1 = act.presentation.proj1_sym; c2 = act.presentation.proj2_sym; smul = act.op_sym
    return forall_in(Pact, p ->
        forall_in(R, r ->
            implies_formula(
                element_equality_formula(R, apply_term(c1, p), apply_term(one_R_sym, r)),
                element_equality_formula(M, apply_term(smul, p), apply_term(c2, p))
            )
        )
    )
end

"""
    left_action_zero_scalar_formula(zero_R_sym::FormalTerm, zero_M_sym::FormalTerm, act::HeterogeneousBinaryOperation)

Formula: `∀p∈P_{R×M}, ∀r∈R, p1(p) =_R 0_R(r) ⇒ smul(p) =_M 0_M(p2(p))` (i.e., `0_R · m =_M 0_M`).
"""
function left_action_zero_scalar_formula(zero_R_sym::FormalTerm, zero_M_sym::FormalTerm, act::HeterogeneousBinaryOperation)
    R = act.presentation.left_carrier.symbol
    M = act.presentation.right_carrier.symbol
    Pact = act.presentation.product_carrier.symbol
    c1 = act.presentation.proj1_sym; c2 = act.presentation.proj2_sym; smul = act.op_sym
    return forall_in(Pact, p ->
        forall_in(R, r ->
            implies_formula(
                element_equality_formula(R, apply_term(c1, p), apply_term(zero_R_sym, r)),
                element_equality_formula(M, apply_term(smul, p), apply_term(zero_M_sym, apply_term(c2, p)))
            )
        )
    )
end

"""
    left_action_zero_vector_formula(zero_M_sym::FormalTerm, act::HeterogeneousBinaryOperation)

Formula: `∀p∈P_{R×M}, p2(p) =_M 0_M(p2(p)) ⇒ smul(p) =_M 0_M(p2(p))` (i.e., `r · 0_M =_M 0_M`).
"""
function left_action_zero_vector_formula(zero_M_sym::FormalTerm, act::HeterogeneousBinaryOperation)
    M = act.presentation.right_carrier.symbol
    Pact = act.presentation.product_carrier.symbol
    c2 = act.presentation.proj2_sym; smul = act.op_sym
    return forall_in(Pact, p ->
        implies_formula(
            element_equality_formula(M, apply_term(c2, p), apply_term(zero_M_sym, apply_term(c2, p))),
            element_equality_formula(M, apply_term(smul, p), apply_term(zero_M_sym, apply_term(c2, p)))
        )
    )
end

# ---------------------------------------------------------------------------
# Heterogeneous Scalar Action Formulas (Right: M × R → M) & Bimodule
# ---------------------------------------------------------------------------

function right_action_vector_add_formula(add_M::BinaryOperation, act::HeterogeneousBinaryOperation)
    M = act.presentation.left_carrier.symbol
    R = act.presentation.right_carrier.symbol
    Padd = add_M.presentation.product_carrier.symbol
    a1 = add_M.presentation.proj1_sym; a2 = add_M.presentation.proj2_sym; add = add_M.op_sym
    Pact = act.presentation.product_carrier.symbol
    c1 = act.presentation.proj1_sym; c2 = act.presentation.proj2_sym; smul = act.op_sym
    return forall_in(Padd, s ->
        forall_in(Pact, m1 ->
            forall_in(Pact, m2 ->
                forall_in(Pact, m3 ->
                    forall_in(Padd, s2 ->
                        implies_formula(
                            and_formula(
                                and_formula(
                                    element_equality_formula(M, apply_term(c1, m1), apply_term(add, s)),
                                    and_formula(
                                        element_equality_formula(M, apply_term(c1, m2), apply_term(a1, s)),
                                        element_equality_formula(R, apply_term(c2, m2), apply_term(c2, m1))
                                    )
                                ),
                                and_formula(
                                    and_formula(
                                        element_equality_formula(M, apply_term(c1, m3), apply_term(a2, s)),
                                        element_equality_formula(R, apply_term(c2, m3), apply_term(c2, m1))
                                    ),
                                    and_formula(
                                        element_equality_formula(M, apply_term(a1, s2), apply_term(smul, m2)),
                                        element_equality_formula(M, apply_term(a2, s2), apply_term(smul, m3))
                                    )
                                )
                            ),
                            element_equality_formula(M, apply_term(smul, m1), apply_term(add, s2))
                        )
                    )
                )
            )
        )
    )
end

function right_action_scalar_add_formula(add_R::BinaryOperation, add_M::BinaryOperation, act::HeterogeneousBinaryOperation)
    M = act.presentation.left_carrier.symbol
    R = act.presentation.right_carrier.symbol
    PR = add_R.presentation.product_carrier.symbol
    r1 = add_R.presentation.proj1_sym; r2 = add_R.presentation.proj2_sym; addR = add_R.op_sym
    PM = add_M.presentation.product_carrier.symbol
    a1 = add_M.presentation.proj1_sym; a2 = add_M.presentation.proj2_sym; addM = add_M.op_sym
    Pact = act.presentation.product_carrier.symbol
    c1 = act.presentation.proj1_sym; c2 = act.presentation.proj2_sym; smul = act.op_sym
    return forall_in(PR, s ->
        forall_in(Pact, m1 ->
            forall_in(Pact, m2 ->
                forall_in(Pact, m3 ->
                    forall_in(PM, s2 ->
                        implies_formula(
                            and_formula(
                                and_formula(
                                    element_equality_formula(R, apply_term(c2, m1), apply_term(addR, s)),
                                    and_formula(
                                        element_equality_formula(M, apply_term(c1, m2), apply_term(c1, m1)),
                                        element_equality_formula(R, apply_term(c2, m2), apply_term(r1, s))
                                    )
                                ),
                                and_formula(
                                    and_formula(
                                        element_equality_formula(M, apply_term(c1, m3), apply_term(c1, m1)),
                                        element_equality_formula(R, apply_term(c2, m3), apply_term(r2, s))
                                    ),
                                    and_formula(
                                        element_equality_formula(M, apply_term(a1, s2), apply_term(smul, m2)),
                                        element_equality_formula(M, apply_term(a2, s2), apply_term(smul, m3))
                                    )
                                )
                            ),
                            element_equality_formula(M, apply_term(smul, m1), apply_term(addM, s2))
                        )
                    )
                )
            )
        )
    )
end

function right_action_assoc_formula(mul_R::BinaryOperation, act::HeterogeneousBinaryOperation)
    M = act.presentation.left_carrier.symbol
    R = act.presentation.right_carrier.symbol
    PR = mul_R.presentation.product_carrier.symbol
    r1 = mul_R.presentation.proj1_sym; r2 = mul_R.presentation.proj2_sym; mulR = mul_R.op_sym
    Pact = act.presentation.product_carrier.symbol
    c1 = act.presentation.proj1_sym; c2 = act.presentation.proj2_sym; smul = act.op_sym
    # (m · r) · s =_M m · (r · s)
    return forall_in(Pact, p ->
        forall_in(PR, q ->
            forall_in(Pact, u ->
                forall_in(Pact, v ->
                    implies_formula(
                        and_formula(
                            and_formula(
                                element_equality_formula(R, apply_term(c2, p), apply_term(r1, q)),
                                element_equality_formula(M, apply_term(c1, u), apply_term(smul, p))
                            ),
                            and_formula(
                                element_equality_formula(R, apply_term(c2, u), apply_term(r2, q)),
                                and_formula(
                                    element_equality_formula(M, apply_term(c1, v), apply_term(c1, p)),
                                    element_equality_formula(R, apply_term(c2, v), apply_term(mulR, q))
                                )
                            )
                        ),
                        element_equality_formula(M, apply_term(smul, u), apply_term(smul, v))
                    )
                )
            )
        )
    )
end

function right_action_unit_formula(one_R_sym::FormalTerm, act::HeterogeneousBinaryOperation)
    M = act.presentation.left_carrier.symbol
    R = act.presentation.right_carrier.symbol
    Pact = act.presentation.product_carrier.symbol
    c1 = act.presentation.proj1_sym; c2 = act.presentation.proj2_sym; smul = act.op_sym
    return forall_in(Pact, p ->
        forall_in(R, r ->
            implies_formula(
                element_equality_formula(R, apply_term(c2, p), apply_term(one_R_sym, r)),
                element_equality_formula(M, apply_term(smul, p), apply_term(c1, p))
            )
        )
    )
end

function bimodule_compatibility_formula(lact::HeterogeneousBinaryOperation, ract::HeterogeneousBinaryOperation)
    R = lact.presentation.left_carrier.symbol
    M = lact.presentation.right_carrier.symbol
    S = ract.presentation.right_carrier.symbol
    PL = lact.presentation.product_carrier.symbol
    l1 = lact.presentation.proj1_sym; l2 = lact.presentation.proj2_sym; lmul = lact.op_sym
    PR = ract.presentation.product_carrier.symbol
    r1 = ract.presentation.proj1_sym; r2 = ract.presentation.proj2_sym; rmul = ract.op_sym
    # (r · m) · s =_M r · (m · s)
    return forall_in(PL, p ->
        forall_in(PR, q ->
            forall_in(PR, u ->
                forall_in(PL, v ->
                    implies_formula(
                        and_formula(
                            and_formula(
                                element_equality_formula(M, apply_term(l2, p), apply_term(r1, q)),
                                element_equality_formula(M, apply_term(r1, u), apply_term(lmul, p))
                            ),
                            and_formula(
                                element_equality_formula(S, apply_term(r2, u), apply_term(r2, q)),
                                and_formula(
                                    element_equality_formula(R, apply_term(l1, v), apply_term(l1, p)),
                                    element_equality_formula(M, apply_term(l2, v), apply_term(rmul, q))
                                )
                            )
                        ),
                        element_equality_formula(M, apply_term(rmul, u), apply_term(lmul, v))
                    )
                )
            )
        )
    )
end

# ---------------------------------------------------------------------------
# Qualified Structures: LeftSemimodule, LeftModule, RightModule, Bimodule, VectorSpace
# ---------------------------------------------------------------------------

struct LeftSemimodule
    scalar_semiring::Semiring
    additive::CommutativeMonoid
    action::HeterogeneousBinaryOperation
    vector_add::AlgebraicEvidence
    scalar_add::AlgebraicEvidence
    action_assoc::AlgebraicEvidence
    action_unit::AlgebraicEvidence
    zero_scalar::AlgebraicEvidence
    zero_vector::AlgebraicEvidence

    function LeftSemimodule(::_AlgebraToken, scalar_semiring::Semiring, additive::CommutativeMonoid,
            action::HeterogeneousBinaryOperation, vector_add::AlgebraicEvidence,
            scalar_add::AlgebraicEvidence, action_assoc::AlgebraicEvidence,
            action_unit::AlgebraicEvidence, zero_scalar::AlgebraicEvidence, zero_vector::AlgebraicEvidence)
        return new(scalar_semiring, additive, action, vector_add, scalar_add,
            action_assoc, action_unit, zero_scalar, zero_vector)
    end
end

function left_semimodule(theory::TheorySnapshot, R::Semiring, M::CommutativeMonoid,
        act::HeterogeneousBinaryOperation, vadd::AlgebraicEvidence, sadd::AlgebraicEvidence,
        aassoc::AlgebraicEvidence, aunit::AlgebraicEvidence, zscal::AlgebraicEvidence, zvec::AlgebraicEvidence)
    _verify_semiring_in_theory(theory, R, "LeftSemimodule scalar semiring")
    _verify_commutative_monoid_in_theory(theory, M, "LeftSemimodule additive")
    _verify_het_binary_op_in_theory(theory, act, "LeftSemimodule action")
    act.presentation.left_carrier.decl == algebra_carrier(R).decl ||
        throw(ArgumentError("LeftSemimodule action left carrier must match R"))
    act.presentation.right_carrier.decl == algebra_carrier(M).decl && act.output_carrier.decl == algebra_carrier(M).decl ||
        throw(ArgumentError("LeftSemimodule action right/output carrier must match M"))
    _verify_evidence(theory, vadd, left_action_vector_add_formula(operation(M), act), "LeftSemimodule vector add")
    _verify_evidence(theory, sadd, left_action_scalar_add_formula(additive_operation(R), operation(M), act), "LeftSemimodule scalar add")
    _verify_evidence(theory, aassoc, left_action_assoc_formula(multiplicative_operation(R), act), "LeftSemimodule action assoc")
    _verify_evidence(theory, aunit, left_action_unit_formula(one_sym(R), act), "LeftSemimodule action unit")
    _verify_evidence(theory, zscal, left_action_zero_scalar_formula(zero_sym(R), M.monoid.identity_sym, act), "LeftSemimodule zero scalar")
    _verify_evidence(theory, zvec, left_action_zero_vector_formula(M.monoid.identity_sym, act), "LeftSemimodule zero vector")
    return LeftSemimodule(_AlgebraToken(), R, M, act, vadd, sadd, aassoc, aunit, zscal, zvec)
end

struct LeftModule
    scalar_ring::UnitalRing
    additive::AbelianGroup
    action::HeterogeneousBinaryOperation
    vector_add::AlgebraicEvidence
    scalar_add::AlgebraicEvidence
    action_assoc::AlgebraicEvidence
    action_unit::AlgebraicEvidence

    function LeftModule(::_AlgebraToken, scalar_ring::UnitalRing, additive::AbelianGroup,
            action::HeterogeneousBinaryOperation, vector_add::AlgebraicEvidence,
            scalar_add::AlgebraicEvidence, action_assoc::AlgebraicEvidence,
            action_unit::AlgebraicEvidence)
        return new(scalar_ring, additive, action, vector_add, scalar_add, action_assoc, action_unit)
    end
end

function left_module(theory::TheorySnapshot, R::UnitalRing, M::AbelianGroup,
        act::HeterogeneousBinaryOperation, vadd::AlgebraicEvidence, sadd::AlgebraicEvidence,
        aassoc::AlgebraicEvidence, aunit::AlgebraicEvidence)
    _verify_unital_ring_in_theory(theory, R, "LeftModule scalar ring")
    _verify_abelian_group_in_theory(theory, M, "LeftModule additive")
    _verify_het_binary_op_in_theory(theory, act, "LeftModule action")
    act.presentation.left_carrier.decl == algebra_carrier(R).decl ||
        throw(ArgumentError("LeftModule action left carrier must match R"))
    act.presentation.right_carrier.decl == algebra_carrier(M).decl && act.output_carrier.decl == algebra_carrier(M).decl ||
        throw(ArgumentError("LeftModule action right/output carrier must match M"))
    _verify_evidence(theory, vadd, left_action_vector_add_formula(operation(M), act), "LeftModule vector add")
    _verify_evidence(theory, sadd, left_action_scalar_add_formula(additive_operation(R), operation(M), act), "LeftModule scalar add")
    _verify_evidence(theory, aassoc, left_action_assoc_formula(multiplicative_operation(R), act), "LeftModule action assoc")
    _verify_evidence(theory, aunit, left_action_unit_formula(one_sym(R), act), "LeftModule action unit")
    return LeftModule(_AlgebraToken(), R, M, act, vadd, sadd, aassoc, aunit)
end

function declare_left_module(theory::TheorySnapshot, R::UnitalRing, M::AbelianGroup,
        act::HeterogeneousBinaryOperation, prefix::String, name::String)
    _verify_unital_ring_in_theory(theory, R, "declare_left_module scalar ring")
    _verify_abelian_group_in_theory(theory, M, "declare_left_module additive")
    _verify_het_binary_op_in_theory(theory, act, "declare_left_module action")
    t1, vadd = declare_axiom(theory, "$(prefix).vadd", "$(name) vector additivity", left_action_vector_add_formula(operation(M), act))
    t2, sadd = declare_axiom(t1, "$(prefix).sadd", "$(name) scalar additivity", left_action_scalar_add_formula(additive_operation(R), operation(M), act))
    t3, aassoc = declare_axiom(t2, "$(prefix).assoc", "$(name) action associativity", left_action_assoc_formula(multiplicative_operation(R), act))
    t4, aunit = declare_axiom(t3, "$(prefix).unit", "$(name) unit action", left_action_unit_formula(one_sym(R), act))
    return t4, left_module(t4, R, M, act, vadd, sadd, aassoc, aunit)
end

struct RightModule
    scalar_ring::UnitalRing
    additive::AbelianGroup
    action::HeterogeneousBinaryOperation
    vector_add::AlgebraicEvidence
    scalar_add::AlgebraicEvidence
    action_assoc::AlgebraicEvidence
    action_unit::AlgebraicEvidence

    function RightModule(::_AlgebraToken, scalar_ring::UnitalRing, additive::AbelianGroup,
            action::HeterogeneousBinaryOperation, vector_add::AlgebraicEvidence,
            scalar_add::AlgebraicEvidence, action_assoc::AlgebraicEvidence,
            action_unit::AlgebraicEvidence)
        return new(scalar_ring, additive, action, vector_add, scalar_add, action_assoc, action_unit)
    end
end

function right_module(theory::TheorySnapshot, R::UnitalRing, M::AbelianGroup,
        act::HeterogeneousBinaryOperation, vadd::AlgebraicEvidence, sadd::AlgebraicEvidence,
        aassoc::AlgebraicEvidence, aunit::AlgebraicEvidence)
    _verify_unital_ring_in_theory(theory, R, "RightModule scalar ring")
    _verify_abelian_group_in_theory(theory, M, "RightModule additive")
    _verify_het_binary_op_in_theory(theory, act, "RightModule action")
    act.presentation.left_carrier.decl == algebra_carrier(M).decl && act.output_carrier.decl == algebra_carrier(M).decl ||
        throw(ArgumentError("RightModule action left/output carrier must match M"))
    act.presentation.right_carrier.decl == algebra_carrier(R).decl ||
        throw(ArgumentError("RightModule action right carrier must match R"))
    _verify_evidence(theory, vadd, right_action_vector_add_formula(operation(M), act), "RightModule vector add")
    _verify_evidence(theory, sadd, right_action_scalar_add_formula(additive_operation(R), operation(M), act), "RightModule scalar add")
    _verify_evidence(theory, aassoc, right_action_assoc_formula(multiplicative_operation(R), act), "RightModule action assoc")
    _verify_evidence(theory, aunit, right_action_unit_formula(one_sym(R), act), "RightModule action unit")
    return RightModule(_AlgebraToken(), R, M, act, vadd, sadd, aassoc, aunit)
end

function declare_right_module(theory::TheorySnapshot, R::UnitalRing, M::AbelianGroup,
        act::HeterogeneousBinaryOperation, prefix::String, name::String)
    _verify_unital_ring_in_theory(theory, R, "declare_right_module scalar ring")
    _verify_abelian_group_in_theory(theory, M, "declare_right_module additive")
    _verify_het_binary_op_in_theory(theory, act, "declare_right_module action")
    t1, vadd = declare_axiom(theory, "$(prefix).vadd", "$(name) right vector additivity", right_action_vector_add_formula(operation(M), act))
    t2, sadd = declare_axiom(t1, "$(prefix).sadd", "$(name) right scalar additivity", right_action_scalar_add_formula(additive_operation(R), operation(M), act))
    t3, aassoc = declare_axiom(t2, "$(prefix).assoc", "$(name) right action associativity", right_action_assoc_formula(multiplicative_operation(R), act))
    t4, aunit = declare_axiom(t3, "$(prefix).unit", "$(name) right unit action", right_action_unit_formula(one_sym(R), act))
    return t4, right_module(t4, R, M, act, vadd, sadd, aassoc, aunit)
end

struct Bimodule
    left::LeftModule
    right::RightModule
    compatibility::AlgebraicEvidence

    function Bimodule(::_AlgebraToken, left::LeftModule, right::RightModule, compatibility::AlgebraicEvidence)
        return new(left, right, compatibility)
    end
end

function bimodule(theory::TheorySnapshot, lm::LeftModule, rm::RightModule, compat::AlgebraicEvidence)
    _verify_left_module_in_theory(theory, lm, "Bimodule left")
    _verify_right_module_in_theory(theory, rm, "Bimodule right")
    structure_identity(lm.additive) == structure_identity(rm.additive) ||
        throw(ArgumentError("Bimodule left and right modules must share the same additive AbelianGroup"))
    _verify_evidence(theory, compat, bimodule_compatibility_formula(lm.action, rm.action), "Bimodule compatibility")
    return Bimodule(_AlgebraToken(), lm, rm, compat)
end

struct VectorSpace
    field::Field
    left_module::LeftModule

    function VectorSpace(::_AlgebraToken, field::Field, left_module::LeftModule)
        return new(field, left_module)
    end
end

function vector_space(theory::TheorySnapshot, F::Field, M::LeftModule)
    _verify_field_in_theory(theory, F, "VectorSpace field")
    _verify_left_module_in_theory(theory, M, "VectorSpace left module")
    structure_identity(M.scalar_ring) == structure_identity(forget_to_unital_ring(F)) ||
        throw(ArgumentError("VectorSpace LeftModule scalar ring does not match Field's UnitalRing"))
    return VectorSpace(_AlgebraToken(), F, M)
end

# ---------------------------------------------------------------------------
# Stage P2A-L: ModuleHomomorphism & LinearMap
# ---------------------------------------------------------------------------

"""
    scalar_preservation_formula(actM, actN, f_sym)

Formula: `∀pM∈P_{R×M}, ∀pN∈P_{R×N}, (pN1(pN) =_R pM1(pM) ∧ pN2(pN) =_N f(pM2(pM))) ⇒ f(actM(pM)) =_N actN(pN)`.
"""
function scalar_preservation_formula(actM::HeterogeneousBinaryOperation, actN::HeterogeneousBinaryOperation, f_sym::FormalTerm)
    R = actM.presentation.left_carrier.symbol
    N = actN.output_carrier.symbol
    PM = actM.presentation.product_carrier.symbol
    PN = actN.presentation.product_carrier.symbol
    m1 = actM.presentation.proj1_sym; m2 = actM.presentation.proj2_sym; smulM = actM.op_sym
    n1 = actN.presentation.proj1_sym; n2 = actN.presentation.proj2_sym; smulN = actN.op_sym
    return forall_in(PM, pM ->
        forall_in(PN, pN ->
            implies_formula(
                and_formula(
                    element_equality_formula(R, apply_term(n1, pN), apply_term(m1, pM)),
                    element_equality_formula(N, apply_term(n2, pN), apply_term(f_sym, apply_term(m2, pM)))
                ),
                element_equality_formula(N, apply_term(f_sym, apply_term(smulM, pM)), apply_term(smulN, pN))
            )
        )
    )
end

struct ModuleHomomorphism
    domain_module::LeftModule
    codomain_module::LeftModule
    additive_hom::GroupHomomorphism
    preserves_scalar::AlgebraicEvidence

    function ModuleHomomorphism(::_AlgebraToken, domain_module::LeftModule, codomain_module::LeftModule,
            additive_hom::GroupHomomorphism, preserves_scalar::AlgebraicEvidence)
        return new(domain_module, codomain_module, additive_hom, preserves_scalar)
    end
end

function module_homomorphism(theory::TheorySnapshot, M::LeftModule, N::LeftModule,
        add_hom::GroupHomomorphism, scal_pres::AlgebraicEvidence)
    _verify_left_module_in_theory(theory, M, "ModuleHomomorphism domain")
    _verify_left_module_in_theory(theory, N, "ModuleHomomorphism codomain")
    structure_identity(M.scalar_ring) == structure_identity(N.scalar_ring) ||
        throw(ArgumentError("ModuleHomomorphism requires both modules to share the exact same scalar ring"))
    _verify_group_homomorphism_in_theory(theory, add_hom, "ModuleHomomorphism additive")
    structure_identity(add_hom.domain_group) == structure_identity(forget_to_group(M.additive)) ||
        throw(ArgumentError("ModuleHomomorphism additive domain mismatch"))
    structure_identity(add_hom.codomain_group) == structure_identity(forget_to_group(N.additive)) ||
        throw(ArgumentError("ModuleHomomorphism additive codomain mismatch"))
    _verify_evidence(theory, scal_pres, scalar_preservation_formula(M.action, N.action, add_hom.map_sym),
        "ModuleHomomorphism scalar preservation")
    return ModuleHomomorphism(_AlgebraToken(), M, N, add_hom, scal_pres)
end

struct LinearMap
    domain_space::VectorSpace
    codomain_space::VectorSpace
    module_hom::ModuleHomomorphism

    function LinearMap(::_AlgebraToken, domain_space::VectorSpace, codomain_space::VectorSpace,
            module_hom::ModuleHomomorphism)
        return new(domain_space, codomain_space, module_hom)
    end
end

function _verify_module_homomorphism_in_theory(theory::TheorySnapshot, mh::ModuleHomomorphism, label::String="ModuleHomomorphism")
    _verify_left_module_in_theory(theory, mh.domain_module, "$(label) domain")
    _verify_left_module_in_theory(theory, mh.codomain_module, "$(label) codomain")
    _verify_group_homomorphism_in_theory(theory, mh.additive_hom, "$(label) additive")
    _verify_evidence(theory, mh.preserves_scalar,
        scalar_preservation_formula(mh.domain_module.action, mh.codomain_module.action, mh.additive_hom.map_sym),
        "$(label) scalar preservation")
    return mh
end

function linear_map(theory::TheorySnapshot, V::VectorSpace, W::VectorSpace, mh::ModuleHomomorphism)
    _verify_field_in_theory(theory, V.field, "LinearMap domain field")
    _verify_field_in_theory(theory, W.field, "LinearMap codomain field")
    _verify_module_homomorphism_in_theory(theory, mh, "LinearMap module homomorphism")
    structure_identity(V.field) == structure_identity(W.field) ||
        throw(ArgumentError("LinearMap requires both VectorSpaces to share the exact same Field"))
    structure_identity(mh.domain_module) == structure_identity(V.left_module) ||
        throw(ArgumentError("LinearMap domain module mismatch"))
    structure_identity(mh.codomain_module) == structure_identity(W.left_module) ||
        throw(ArgumentError("LinearMap codomain module mismatch"))
    return LinearMap(_AlgebraToken(), V, W, mh)
end

# ---------------------------------------------------------------------------
# Validators, Accessors & Structure Identity
# ---------------------------------------------------------------------------

function _verify_left_module_in_theory(theory::TheorySnapshot, lm::LeftModule, label::String="LeftModule")
    _verify_unital_ring_in_theory(theory, lm.scalar_ring, "$(label) scalar ring")
    _verify_abelian_group_in_theory(theory, lm.additive, "$(label) additive")
    _verify_het_binary_op_in_theory(theory, lm.action, "$(label) action")
    _verify_evidence(theory, lm.vector_add, left_action_vector_add_formula(operation(lm.additive), lm.action), "$(label) vector add")
    _verify_evidence(theory, lm.scalar_add, left_action_scalar_add_formula(additive_operation(lm.scalar_ring), operation(lm.additive), lm.action), "$(label) scalar add")
    _verify_evidence(theory, lm.action_assoc, left_action_assoc_formula(multiplicative_operation(lm.scalar_ring), lm.action), "$(label) action assoc")
    _verify_evidence(theory, lm.action_unit, left_action_unit_formula(one_sym(lm.scalar_ring), lm.action), "$(label) action unit")
    return lm
end

function _verify_right_module_in_theory(theory::TheorySnapshot, rm::RightModule, label::String="RightModule")
    _verify_unital_ring_in_theory(theory, rm.scalar_ring, "$(label) scalar ring")
    _verify_abelian_group_in_theory(theory, rm.additive, "$(label) additive")
    _verify_het_binary_op_in_theory(theory, rm.action, "$(label) action")
    _verify_evidence(theory, rm.vector_add, right_action_vector_add_formula(operation(rm.additive), rm.action), "$(label) vector add")
    _verify_evidence(theory, rm.scalar_add, right_action_scalar_add_formula(additive_operation(rm.scalar_ring), operation(rm.additive), rm.action), "$(label) scalar add")
    _verify_evidence(theory, rm.action_assoc, right_action_assoc_formula(multiplicative_operation(rm.scalar_ring), rm.action), "$(label) action assoc")
    _verify_evidence(theory, rm.action_unit, right_action_unit_formula(one_sym(rm.scalar_ring), rm.action), "$(label) action unit")
    return rm
end

algebra_carrier(m::LeftSemimodule) = algebra_carrier(m.additive)
algebra_carrier(m::LeftModule) = algebra_carrier(m.additive)
algebra_carrier(m::RightModule) = algebra_carrier(m.additive)
algebra_carrier(b::Bimodule) = algebra_carrier(b.left)
algebra_carrier(v::VectorSpace) = algebra_carrier(v.left_module)

function structure_identity(m::LeftModule)
    return (kind = :LeftModule,
            scalar_ring = structure_identity(m.scalar_ring),
            additive = structure_identity(m.additive),
            action = declaration_ref(m.action.op_map),
            vector_add = declaration_ref(m.vector_add),
            scalar_add = declaration_ref(m.scalar_add),
            action_assoc = declaration_ref(m.action_assoc),
            action_unit = declaration_ref(m.action_unit))
end

function structure_identity(m::RightModule)
    return (kind = :RightModule,
            scalar_ring = structure_identity(m.scalar_ring),
            additive = structure_identity(m.additive),
            action = declaration_ref(m.action.op_map),
            vector_add = declaration_ref(m.vector_add),
            scalar_add = declaration_ref(m.scalar_add),
            action_assoc = declaration_ref(m.action_assoc),
            action_unit = declaration_ref(m.action_unit))
end

function structure_identity(v::VectorSpace)
    return (kind = :VectorSpace,
            field = structure_identity(v.field),
            left_module = structure_identity(v.left_module))
end
