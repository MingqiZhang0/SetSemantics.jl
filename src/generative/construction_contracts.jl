# GEN0-E: Universal Algebraic Construction Contracts.
#
# Automatically generates SetSemantics `FormalFormula` obligations for any multi-sorted
# `GenerativeTheorySpec`:
# 1. Substructure closure obligations for every operation ω : S1 × ... × Sn → T
# 2. Homomorphism preservation obligations for every operation pair (ω_A, ω_B)
# 3. Congruence compatibility obligations for equivalence relations ~_S
# 4. Explicit HSP property inheritance classification (Birkhoff boundary).

"""
    substructure_closure_obligations(spec::GenerativeTheorySpec,
        sub_inclusions::Dict{String, Tuple{AlgebraicCarrier, FormalTerm}}) -> Vector{NamedTuple}

For every operation `ω : S_1 × ... × S_n → T` in `spec.operations`, generate the
SetSemantics `FormalFormula` expressing closure of the candidate sub-carriers
`(H_S, ι_S : H_S → S)` under `ω`.
"""
function substructure_closure_obligations(spec::GenerativeTheorySpec,
        sub_inclusions::AbstractDict{String, <:Tuple{AlgebraicCarrier, FormalTerm}})
    obligations = NamedTuple[]
    for op in spec.operations
        sig = operation_signature(op)
        T_car = output_sort(sig)
        T_key = T_car.decl.semantic_key
        haskey(sub_inclusions, T_key) ||
            throw(ArgumentError("Missing substructure inclusion for output carrier '$(T_key)'"))
        H_T, iota_T = sub_inclusions[T_key]

        f = if op isa NullaryOperation
            T_sing = op.singleton.carrier.symbol
            forall_in(T_sing, tw ->
                exists_in(H_T.symbol, h ->
                    element_equality_formula(T_car.symbol, apply_term(iota_T, h), apply_term(op.op_sym, tw))
                )
            )
        elseif op isa UnaryOperation
            A_car = op.source_carrier
            H_A, iota_A = sub_inclusions[A_car.decl.semantic_key]
            forall_in(H_A.symbol, h1 ->
                exists_in(H_T.symbol, h_out ->
                    element_equality_formula(T_car.symbol,
                        apply_term(iota_T, h_out),
                        apply_term(op.op_sym, apply_term(iota_A, h1)))
                )
            )
        elseif op isa BinaryOperation || op isa HeterogeneousBinaryOperation
            A_car = op isa BinaryOperation ? op.carrier : op.presentation.left_carrier
            B_car = op isa BinaryOperation ? op.carrier : op.presentation.right_carrier
            H_A, iota_A = sub_inclusions[A_car.decl.semantic_key]
            H_B, iota_B = sub_inclusions[B_car.decl.semantic_key]
            P_sym = op.presentation.product_carrier.symbol
            p1_s = op.presentation.proj1_sym; p2_s = op.presentation.proj2_sym
            forall_in(H_A.symbol, h1 ->
                forall_in(H_B.symbol, h2 ->
                    forall_in(P_sym, p ->
                        implies_formula(
                            and_formula(
                                element_equality_formula(A_car.symbol, apply_term(p1_s, p), apply_term(iota_A, h1)),
                                element_equality_formula(B_car.symbol, apply_term(p2_s, p), apply_term(iota_B, h2))
                            ),
                            exists_in(H_T.symbol, h_out ->
                                element_equality_formula(T_car.symbol, apply_term(iota_T, h_out), apply_term(op.op_sym, p))
                            )
                        )
                    )
                )
            )
        else
            error("Unsupported operation arity in substructure_closure_obligations: $(typeof(op))")
        end
        push!(obligations, (operation_key=operation_key(op), arity=arity(sig), formula=f))
    end
    return obligations
end

"""
    homomorphism_preservation_obligations(src_spec, tgt_spec,
        carrier_maps::Dict{String, FormalTerm},
        op_pairs::Vector{Pair{UniversalOperation, UniversalOperation}}) -> Vector{NamedTuple}

For every operation pair `(ω_A, ω_B)`, automatically generate the exact SetSemantics
`FormalFormula` for `f_T(ω_A(x_1,...,x_n)) =_{T_B} ω_B(f_{S_1}(x_1),...,f_{S_n}(x_n))`.
"""
function homomorphism_preservation_obligations(src_spec::GenerativeTheorySpec,
        tgt_spec::GenerativeTheorySpec,
        carrier_maps::AbstractDict{String, <:FormalTerm},
        op_pairs::AbstractVector{<:Pair{<:UniversalOperation, <:UniversalOperation}})
    obligations = NamedTuple[]
    for (opA, opB) in op_pairs
        sigA = operation_signature(opA); sigB = operation_signature(opB)
        arity(sigA) == arity(sigB) || throw(ArgumentError("Arity mismatch in homomorphism_preservation_obligations"))
        TA = output_sort(sigA); TB = output_sort(sigB)
        fT = carrier_maps[TA.decl.semantic_key]

        f = if opA isa NullaryOperation && opB isa NullaryOperation
            forall_in(opA.singleton.carrier.symbol, tA ->
                forall_in(opB.singleton.carrier.symbol, tB ->
                    element_equality_formula(TB.symbol,
                        apply_term(fT, apply_term(opA.op_sym, tA)),
                        apply_term(opB.op_sym, tB))
                )
            )
        elseif opA isa UnaryOperation && opB isa UnaryOperation
            SA = opA.source_carrier
            fS = carrier_maps[SA.decl.semantic_key]
            forall_in(SA.symbol, x ->
                element_equality_formula(TB.symbol,
                    apply_term(fT, apply_term(opA.op_sym, x)),
                    apply_term(opB.op_sym, apply_term(fS, x)))
            )
        elseif (opA isa BinaryOperation || opA isa HeterogeneousBinaryOperation) &&
               (opB isa BinaryOperation || opB isa HeterogeneousBinaryOperation)
            A1 = opA isa BinaryOperation ? opA.carrier : opA.presentation.left_carrier
            A2 = opA isa BinaryOperation ? opA.carrier : opA.presentation.right_carrier
            B1 = opB isa BinaryOperation ? opB.carrier : opB.presentation.left_carrier
            B2 = opB isa BinaryOperation ? opB.carrier : opB.presentation.right_carrier
            f1 = carrier_maps[A1.decl.semantic_key]; f2 = carrier_maps[A2.decl.semantic_key]
            PA = opA.presentation.product_carrier.symbol; PB = opB.presentation.product_carrier.symbol
            p1A = opA.presentation.proj1_sym; p2A = opA.presentation.proj2_sym
            p1B = opB.presentation.proj1_sym; p2B = opB.presentation.proj2_sym
            forall_in(PA, p ->
                forall_in(PB, q ->
                    implies_formula(
                        and_formula(
                            element_equality_formula(B1.symbol, apply_term(p1B, q), apply_term(f1, apply_term(p1A, p))),
                            element_equality_formula(B2.symbol, apply_term(p2B, q), apply_term(f2, apply_term(p2A, p)))
                        ),
                        element_equality_formula(TB.symbol, apply_term(fT, apply_term(opA.op_sym, p)), apply_term(opB.op_sym, q))
                    )
                )
            )
        else
            error("Unsupported operation pair in homomorphism_preservation_obligations: $(typeof(opA)), $(typeof(opB))")
        end
        push!(obligations, (source_op=operation_key(opA), target_op=operation_key(opB), arity=arity(sigA), formula=f))
    end
    return obligations
end

"""
    congruence_compatibility_obligations(spec::GenerativeTheorySpec,
        rel_predicates::Dict{String, Function}) -> Vector{NamedTuple}

For each operation `ω : S_1 × ... × S_n → T` in `spec.operations`, generate the
congruence compatibility obligation:
`x_1 ~_{S_1} y_1 ∧ ... ∧ x_n ~_{S_n} y_n ⇒ ω(x_1,...,x_n) ~_T ω(y_1,...,y_n)`.
Note: this generates the mathematical congruence condition only; it does NOT claim
that a quotient carrier or quotient algebra has been constructed.
"""
function congruence_compatibility_obligations(spec::GenerativeTheorySpec,
        rel_predicates::AbstractDict{String, <:Function})
    obligations = NamedTuple[]
    for op in spec.operations
        sig = operation_signature(op)
        T_car = output_sort(sig)
        rel_T = rel_predicates[T_car.decl.semantic_key]
        f = if op isa NullaryOperation
            T_sing = op.singleton.carrier.symbol
            forall_in(T_sing, t1 ->
                forall_in(T_sing, t2 ->
                    rel_T(apply_term(op.op_sym, t1), apply_term(op.op_sym, t2))
                )
            )
        elseif op isa UnaryOperation
            A_car = op.source_carrier
            rel_A = rel_predicates[A_car.decl.semantic_key]
            forall_in(A_car.symbol, x ->
                forall_in(A_car.symbol, y ->
                    implies_formula(rel_A(x, y), rel_T(apply_term(op.op_sym, x), apply_term(op.op_sym, y)))
                )
            )
        elseif op isa BinaryOperation || op isa HeterogeneousBinaryOperation
            A_car = op isa BinaryOperation ? op.carrier : op.presentation.left_carrier
            B_car = op isa BinaryOperation ? op.carrier : op.presentation.right_carrier
            rel_A = rel_predicates[A_car.decl.semantic_key]
            rel_B = rel_predicates[B_car.decl.semantic_key]
            P_sym = op.presentation.product_carrier.symbol
            p1_s = op.presentation.proj1_sym; p2_s = op.presentation.proj2_sym
            forall_in(P_sym, p ->
                forall_in(P_sym, q ->
                    implies_formula(
                        and_formula(
                            rel_A(apply_term(p1_s, p), apply_term(p1_s, q)),
                            rel_B(apply_term(p2_s, p), apply_term(p2_s, q))
                        ),
                        rel_T(apply_term(op.op_sym, p), apply_term(op.op_sym, q))
                    )
                )
            )
        else
            error("Unsupported operation in congruence_compatibility_obligations: $(typeof(op))")
        end
        push!(obligations, (operation_key=operation_key(op), arity=arity(sig), formula=f))
    end
    return obligations
end

"""
    property_inheritance_classification(formula_kind::Symbol) -> NamedTuple

Explicit Birkhoff HSP inheritance boundary classification.
Pure equational identities (`:equational_identity`) are preserved under subalgebras (S),
direct products (P), and homomorphic images / quotients (H).
Conditional equations (`:conditional_equation`) are preserved under S and P, but NOT in general under H.
Existential / nontriviality / no-zero-divisors (`:nontriviality`, `:no_zero_divisors`, `:general_first_order`)
are NOT automatically preserved across all constructions.
"""
function property_inheritance_classification(formula_kind::Symbol)
    if formula_kind === :equational_identity
        return (kind=formula_kind, subalgebra=true, direct_product=true, quotient_homomorphic_image=true)
    elseif formula_kind === :conditional_equation
        return (kind=formula_kind, subalgebra=true, direct_product=true, quotient_homomorphic_image=false)
    elseif formula_kind === :no_zero_divisors
        return (kind=formula_kind, subalgebra=true, direct_product=false, quotient_homomorphic_image=false)
    elseif formula_kind === :nontriviality
        return (kind=formula_kind, subalgebra=false, direct_product=true, quotient_homomorphic_image=false)
    elseif formula_kind === :general_first_order
        return (kind=formula_kind, subalgebra=false, direct_product=false, quotient_homomorphic_image=false)
    else
        throw(ArgumentError("Unknown formula_kind: :$(formula_kind)"))
    end
end
