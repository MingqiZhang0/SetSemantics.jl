# Stages ALG-U0, ALG-U1, ALG-U2: Universal Algebraic Operations, Multi-Sorted Signatures,
# Heterogeneous Products, Ternary Operations, and Nullary Operations via Singleton Setoids.
#
# Every operation has explicit input/output `AlgebraicCarrier` sorts and verified setoid
# respectfulness in a `TheorySnapshot`.

struct OperationSignature
    input_sorts::Tuple{Vararg{AlgebraicCarrier}}
    output_sort::AlgebraicCarrier
    totality::Symbol  # :total or :partial

    function OperationSignature(input_sorts::Tuple{Vararg{AlgebraicCarrier}},
            output_sort::AlgebraicCarrier; totality::Symbol=:total)
        (totality === :total || totality === :partial) ||
            throw(ArgumentError("totality must be :total or :partial, got :$(totality)"))
        return new(input_sorts, output_sort, totality)
    end
end

arity(sig::OperationSignature) = length(sig.input_sorts)
input_sorts(sig::OperationSignature) = sig.input_sorts
output_sort(sig::OperationSignature) = sig.output_sort

# Lift existing BinaryOperation into the unified OperationSignature contract
operation_signature(op::BinaryOperation) = OperationSignature((op.carrier, op.carrier), op.carrier; totality=:total)
arity(op::BinaryOperation) = 2

# ---------------------------------------------------------------------------
# ALG-U2: Singleton Setoid Carrier & Nullary Operation (e : 1 → S)
# ---------------------------------------------------------------------------

struct SingletonCarrier
    carrier::AlgebraicCarrier
    nonempty::AlgebraicEvidence   # ∃t∈T, t =_T t
    unique::AlgebraicEvidence     # ∀t1,t2∈T, t1 =_T t2

    function SingletonCarrier(::_AlgebraToken, carrier::AlgebraicCarrier,
            nonempty::AlgebraicEvidence, unique::AlgebraicEvidence)
        return new(carrier, nonempty, unique)
    end
end

function singleton_carrier(theory::TheorySnapshot, carrier::AlgebraicCarrier,
        nonempty_ev::AlgebraicEvidence, unique_ev::AlgebraicEvidence)
    _verify_carrier_in_theory(theory, carrier, "SingletonCarrier")
    _verify_evidence(theory, nonempty_ev, carrier_nonempty_formula(carrier.symbol), "SingletonCarrier nonemptiness")
    _verify_evidence(theory, unique_ev, singleton_uniqueness_formula(carrier.symbol), "SingletonCarrier uniqueness")
    return SingletonCarrier(_AlgebraToken(), carrier, nonempty_ev, unique_ev)
end

function declare_singleton_carrier(theory::TheorySnapshot, prefix::String, name::String)
    t1, T = algebraic_carrier(theory, "$(prefix).T", "$(name) singleton carrier")
    t2, ne_ax = declare_axiom(t1, "$(prefix).nonempty", "$(name) singleton nonemptiness", carrier_nonempty_formula(T.symbol))
    t3, un_ax = declare_axiom(t2, "$(prefix).unique", "$(name) singleton uniqueness", singleton_uniqueness_formula(T.symbol))
    return t3, singleton_carrier(t3, T, ne_ax, un_ax)
end

struct NullaryOperation
    signature::OperationSignature
    singleton::SingletonCarrier
    carrier::AlgebraicCarrier
    op_map::MapDeclaration
    op_sym::FormalTerm
    op_resp_ref::Any

    function NullaryOperation(::_AlgebraToken, signature::OperationSignature,
            singleton::SingletonCarrier, carrier::AlgebraicCarrier,
            op_map::MapDeclaration, op_sym::FormalTerm, op_resp_ref)
        return new(signature, singleton, carrier, op_map, op_sym, op_resp_ref)
    end
end

operation_signature(op::NullaryOperation) = op.signature
operation_key(op::NullaryOperation) = op.op_map.semantic_key
arity(::NullaryOperation) = 0

function nullary_operation(theory::TheorySnapshot, singleton::SingletonCarrier,
        target::AlgebraicCarrier, op_map::MapDeclaration, op_resp_ref)
    _verify_carrier_in_theory(theory, singleton.carrier, "NullaryOperation singleton")
    _verify_carrier_in_theory(theory, target, "NullaryOperation target")
    _verify_evidence(theory, singleton.nonempty, carrier_nonempty_formula(singleton.carrier.symbol), "NullaryOperation singleton nonemptiness")
    _verify_evidence(theory, singleton.unique, singleton_uniqueness_formula(singleton.carrier.symbol), "NullaryOperation singleton uniqueness")
    _verify_total_map_in_theory(theory, op_map, op_resp_ref, singleton.carrier.decl, target.decl, "NullaryOperation map")
    sig = OperationSignature((), target; totality=:total)
    return NullaryOperation(_AlgebraToken(), sig, singleton, target, op_map, formal_symbol(op_map), op_resp_ref)
end

function declare_nullary_operation(theory::TheorySnapshot, singleton::SingletonCarrier,
        target::AlgebraicCarrier, prefix::String, name::String)
    _verify_carrier_in_theory(theory, singleton.carrier, "declare_nullary_operation singleton")
    _verify_carrier_in_theory(theory, target, "declare_nullary_operation target")
    t1, op_map, _, op_resp = _admit_total_map(theory, "$(prefix).const", "$(name) nullary operation",
        singleton.carrier.decl, target.decl)
    return t1, nullary_operation(t1, singleton, target, op_map, op_resp)
end

# ---------------------------------------------------------------------------
# ALG-U0: Unary Operation (ω : A → B)
# ---------------------------------------------------------------------------

struct UnaryOperation
    signature::OperationSignature
    source_carrier::AlgebraicCarrier
    target_carrier::AlgebraicCarrier
    op_map::MapDeclaration
    op_sym::FormalTerm
    op_resp_ref::Any

    function UnaryOperation(::_AlgebraToken, signature::OperationSignature,
            source_carrier::AlgebraicCarrier, target_carrier::AlgebraicCarrier,
            op_map::MapDeclaration, op_sym::FormalTerm, op_resp_ref)
        return new(signature, source_carrier, target_carrier, op_map, op_sym, op_resp_ref)
    end
end

operation_signature(op::UnaryOperation) = op.signature
operation_key(op::UnaryOperation) = op.op_map.semantic_key
arity(::UnaryOperation) = 1

function qualify_unary_operation(theory::TheorySnapshot, src::AlgebraicCarrier,
        tgt::AlgebraicCarrier, op_map::MapDeclaration, op_resp_ref)
    _verify_carrier_in_theory(theory, src, "UnaryOperation source")
    _verify_carrier_in_theory(theory, tgt, "UnaryOperation target")
    _verify_total_map_in_theory(theory, op_map, op_resp_ref, src.decl, tgt.decl, "UnaryOperation map")
    sig = OperationSignature((src,), tgt; totality=:total)
    return UnaryOperation(_AlgebraToken(), sig, src, tgt, op_map, formal_symbol(op_map), op_resp_ref)
end

function unary_operation(theory::TheorySnapshot, src::AlgebraicCarrier, tgt::AlgebraicCarrier,
        prefix::String, name::String)
    _verify_carrier_in_theory(theory, src, "unary_operation source")
    _verify_carrier_in_theory(theory, tgt, "unary_operation target")
    t1, op_map, _, op_resp = _admit_total_map(theory, "$(prefix).u", "$(name) unary operation", src.decl, tgt.decl)
    return t1, qualify_unary_operation(t1, src, tgt, op_map, op_resp)
end

# ---------------------------------------------------------------------------
# ALG-U1: Heterogeneous Binary Product Presentation & Operation (ω : A × B → C)
# ---------------------------------------------------------------------------

"""
    het_product_existence_formula(A_sym, B_sym, P_sym, p1_sym, p2_sym)

Formula: `∀a∈A, ∀b∈B, ∃p∈P, p1(p) =_A a ∧ p2(p) =_B b`.
Preserves distinct setoid equalities `=_A` and `=_B`.
"""
function het_product_existence_formula(A_sym::FormalTerm, B_sym::FormalTerm,
        P_sym::FormalTerm, p1_sym::FormalTerm, p2_sym::FormalTerm)
    return forall_in(A_sym, a ->
        forall_in(B_sym, b ->
            exists_in(P_sym, p ->
                and_formula(
                    element_equality_formula(A_sym, apply_term(p1_sym, p), a),
                    element_equality_formula(B_sym, apply_term(p2_sym, p), b)
                )
            )
        )
    )
end

"""
    het_product_uniqueness_formula(A_sym, B_sym, P_sym, p1_sym, p2_sym)

Formula: `∀p∈P, ∀q∈P, (p1(p) =_A p1(q) ∧ p2(p) =_B p2(q)) ⇒ p =_P q`.
"""
function het_product_uniqueness_formula(A_sym::FormalTerm, B_sym::FormalTerm,
        P_sym::FormalTerm, p1_sym::FormalTerm, p2_sym::FormalTerm)
    return forall_in(P_sym, p ->
        forall_in(P_sym, q ->
            implies_formula(
                and_formula(
                    element_equality_formula(A_sym, apply_term(p1_sym, p), apply_term(p1_sym, q)),
                    element_equality_formula(B_sym, apply_term(p2_sym, p), apply_term(p2_sym, q))
                ),
                element_equality_formula(P_sym, p, q)
            )
        )
    )
end

struct HeterogeneousProductPresentation
    left_carrier::AlgebraicCarrier
    right_carrier::AlgebraicCarrier
    product_carrier::AlgebraicCarrier
    proj1::MapDeclaration
    proj2::MapDeclaration
    proj1_sym::FormalTerm
    proj2_sym::FormalTerm
    proj1_resp_ref::Any
    proj2_resp_ref::Any
    pair_exists::Axiom
    pair_unique::Axiom

    function HeterogeneousProductPresentation(::_AlgebraToken,
            left_carrier::AlgebraicCarrier, right_carrier::AlgebraicCarrier,
            product_carrier::AlgebraicCarrier, proj1::MapDeclaration, proj2::MapDeclaration,
            proj1_sym::FormalTerm, proj2_sym::FormalTerm, proj1_resp_ref, proj2_resp_ref,
            pair_exists::Axiom, pair_unique::Axiom)
        return new(left_carrier, right_carrier, product_carrier, proj1, proj2,
            proj1_sym, proj2_sym, proj1_resp_ref, proj2_resp_ref, pair_exists, pair_unique)
    end
end

struct HeterogeneousBinaryOperation
    signature::OperationSignature
    presentation::HeterogeneousProductPresentation
    output_carrier::AlgebraicCarrier
    op_map::MapDeclaration
    op_sym::FormalTerm
    op_resp_ref::Any

    function HeterogeneousBinaryOperation(::_AlgebraToken, signature::OperationSignature,
            presentation::HeterogeneousProductPresentation, output_carrier::AlgebraicCarrier,
            op_map::MapDeclaration, op_sym::FormalTerm, op_resp_ref)
        return new(signature, presentation, output_carrier, op_map, op_sym, op_resp_ref)
    end
end

operation_signature(op::HeterogeneousBinaryOperation) = op.signature
operation_key(op::HeterogeneousBinaryOperation) = op.op_map.semantic_key
arity(::HeterogeneousBinaryOperation) = 2

"""
    heterogeneous_binary_operation(theory, A, B, C, prefix, name)
        -> (TheorySnapshot, HeterogeneousBinaryOperation)

Admit a multi-sorted total binary operation `ω : A × B → C` (e.g., group action `G × X → X`
or module scalar multiplication `R × M → M`) via an explicit heterogeneous product presentation.
"""
function heterogeneous_binary_operation(theory::TheorySnapshot,
        left_carrier::AlgebraicCarrier, right_carrier::AlgebraicCarrier,
        output_carrier::AlgebraicCarrier, prefix::String, name::String)
    _verify_carrier_in_theory(theory, left_carrier, "heterogeneous_binary_operation left carrier")
    _verify_carrier_in_theory(theory, right_carrier, "heterogeneous_binary_operation right carrier")
    _verify_carrier_in_theory(theory, output_carrier, "heterogeneous_binary_operation output carrier")
    t1, P_car = _admit_set_with_setoid(theory, "$(prefix).P", "$(name) heterogeneous product P")
    t2, p1, p1_sym, p1_resp = _admit_total_map(t1, "$(prefix).p1", "$(name) first projection p1", P_car.decl, left_carrier.decl)
    t3, p2, p2_sym, p2_resp = _admit_total_map(t2, "$(prefix).p2", "$(name) second projection p2", P_car.decl, right_carrier.decl)
    t4, mu, mu_sym, mu_resp = _admit_total_map(t3, "$(prefix).mu", "$(name) operation map", P_car.decl, output_carrier.decl)
    ex_f = het_product_existence_formula(left_carrier.symbol, right_carrier.symbol, P_car.symbol, p1_sym, p2_sym)
    t5, pair_ex = declare_axiom(t4, "$(prefix).pair_exists", "$(name) heterogeneous product existence", ex_f)
    un_f = het_product_uniqueness_formula(left_carrier.symbol, right_carrier.symbol, P_car.symbol, p1_sym, p2_sym)
    t6, pair_un = declare_axiom(t5, "$(prefix).pair_unique", "$(name) heterogeneous product uniqueness", un_f)
    pres = HeterogeneousProductPresentation(_AlgebraToken(), left_carrier, right_carrier, P_car,
        p1, p2, p1_sym, p2_sym, p1_resp, p2_resp, pair_ex, pair_un)
    sig = OperationSignature((left_carrier, right_carrier), output_carrier; totality=:total)
    op = HeterogeneousBinaryOperation(_AlgebraToken(), sig, pres, output_carrier, mu, mu_sym, mu_resp)
    return t6, op
end

# ---------------------------------------------------------------------------
# ALG-U1: Direct Ternary Product Presentation & Operation (ω : A × B × C → D)
# ---------------------------------------------------------------------------

function ternary_product_existence_formula(A::FormalTerm, B::FormalTerm, C::FormalTerm,
        P::FormalTerm, p1::FormalTerm, p2::FormalTerm, p3::FormalTerm)
    return forall_in(A, a ->
        forall_in(B, b ->
            forall_in(C, c ->
                exists_in(P, p ->
                    and_formula(
                        element_equality_formula(A, apply_term(p1, p), a),
                        and_formula(
                            element_equality_formula(B, apply_term(p2, p), b),
                            element_equality_formula(C, apply_term(p3, p), c)
                        )
                    )
                )
            )
        )
    )
end

function ternary_product_uniqueness_formula(A::FormalTerm, B::FormalTerm, C::FormalTerm,
        P::FormalTerm, p1::FormalTerm, p2::FormalTerm, p3::FormalTerm)
    return forall_in(P, p ->
        forall_in(P, q ->
            implies_formula(
                and_formula(
                    element_equality_formula(A, apply_term(p1, p), apply_term(p1, q)),
                    and_formula(
                        element_equality_formula(B, apply_term(p2, p), apply_term(p2, q)),
                        element_equality_formula(C, apply_term(p3, p), apply_term(p3, q))
                    )
                ),
                element_equality_formula(P, p, q)
            )
        )
    )
end

struct TernaryProductPresentation
    carriers::Tuple{AlgebraicCarrier, AlgebraicCarrier, AlgebraicCarrier}
    product_carrier::AlgebraicCarrier
    projs::Tuple{MapDeclaration, MapDeclaration, MapDeclaration}
    proj_syms::Tuple{FormalTerm, FormalTerm, FormalTerm}
    proj_resp_refs::Tuple{Any, Any, Any}
    triple_exists::Axiom
    triple_unique::Axiom

    function TernaryProductPresentation(::_AlgebraToken,
            carriers::Tuple{AlgebraicCarrier, AlgebraicCarrier, AlgebraicCarrier},
            product_carrier::AlgebraicCarrier,
            projs::Tuple{MapDeclaration, MapDeclaration, MapDeclaration},
            proj_syms::Tuple{FormalTerm, FormalTerm, FormalTerm},
            proj_resp_refs::Tuple{Any, Any, Any},
            triple_exists::Axiom, triple_unique::Axiom)
        return new(carriers, product_carrier, projs, proj_syms, proj_resp_refs, triple_exists, triple_unique)
    end
end

struct TernaryOperation
    signature::OperationSignature
    presentation::TernaryProductPresentation
    output_carrier::AlgebraicCarrier
    op_map::MapDeclaration
    op_sym::FormalTerm
    op_resp_ref::Any

    function TernaryOperation(::_AlgebraToken, signature::OperationSignature,
            presentation::TernaryProductPresentation, output_carrier::AlgebraicCarrier,
            op_map::MapDeclaration, op_sym::FormalTerm, op_resp_ref)
        return new(signature, presentation, output_carrier, op_map, op_sym, op_resp_ref)
    end
end

operation_signature(op::TernaryOperation) = op.signature
operation_key(op::TernaryOperation) = op.op_map.semantic_key
arity(::TernaryOperation) = 3

function ternary_operation(theory::TheorySnapshot,
        c1::AlgebraicCarrier, c2::AlgebraicCarrier, c3::AlgebraicCarrier,
        output_carrier::AlgebraicCarrier, prefix::String, name::String)
    _verify_carrier_in_theory(theory, c1, "ternary_operation carrier 1")
    _verify_carrier_in_theory(theory, c2, "ternary_operation carrier 2")
    _verify_carrier_in_theory(theory, c3, "ternary_operation carrier 3")
    _verify_carrier_in_theory(theory, output_carrier, "ternary_operation output carrier")
    t1, P_car = _admit_set_with_setoid(theory, "$(prefix).P", "$(name) ternary product P")
    t2, p1, p1_s, p1_r = _admit_total_map(t1, "$(prefix).p1", "$(name) proj1", P_car.decl, c1.decl)
    t3, p2, p2_s, p2_r = _admit_total_map(t2, "$(prefix).p2", "$(name) proj2", P_car.decl, c2.decl)
    t4, p3, p3_s, p3_r = _admit_total_map(t3, "$(prefix).p3", "$(name) proj3", P_car.decl, c3.decl)
    t5, mu, mu_s, mu_r = _admit_total_map(t4, "$(prefix).mu", "$(name) ternary op map", P_car.decl, output_carrier.decl)
    ex_f = ternary_product_existence_formula(c1.symbol, c2.symbol, c3.symbol, P_car.symbol, p1_s, p2_s, p3_s)
    t6, tri_ex = declare_axiom(t5, "$(prefix).triple_exists", "$(name) ternary product existence", ex_f)
    un_f = ternary_product_uniqueness_formula(c1.symbol, c2.symbol, c3.symbol, P_car.symbol, p1_s, p2_s, p3_s)
    t7, tri_un = declare_axiom(t6, "$(prefix).triple_unique", "$(name) ternary product uniqueness", un_f)
    pres = TernaryProductPresentation(_AlgebraToken(), (c1, c2, c3), P_car,
        (p1, p2, p3), (p1_s, p2_s, p3_s), (p1_r, p2_r, p3_r), tri_ex, tri_un)
    sig = OperationSignature((c1, c2, c3), output_carrier; totality=:total)
    op = TernaryOperation(_AlgebraToken(), sig, pres, output_carrier, mu, mu_s, mu_r)
    return t7, op
end

const UniversalOperation = Union{NullaryOperation, UnaryOperation, BinaryOperation, HeterogeneousBinaryOperation, TernaryOperation}

# ---------------------------------------------------------------------------
# P2A-C01: Universal Operation Qualification Validators in a TheorySnapshot
# ---------------------------------------------------------------------------

function _verify_nullary_op_in_theory(theory::TheorySnapshot, op::NullaryOperation, label::String="nullary operation")
    _verify_carrier_in_theory(theory, op.singleton.carrier, "$(label) singleton carrier")
    _verify_carrier_in_theory(theory, op.carrier, "$(label) target carrier")
    _verify_evidence(theory, op.singleton.nonempty, carrier_nonempty_formula(op.singleton.carrier.symbol), "$(label) singleton nonemptiness")
    _verify_evidence(theory, op.singleton.unique, singleton_uniqueness_formula(op.singleton.carrier.symbol), "$(label) singleton uniqueness")
    _verify_total_map_in_theory(theory, op.op_map, op.op_resp_ref, op.singleton.carrier.decl, op.carrier.decl, "$(label) op_map")
    formal_symbol(op.op_map) == op.op_sym || throw(ArgumentError("$(label) op_sym mismatch"))
    return op
end

function _verify_unary_op_in_theory(theory::TheorySnapshot, op::UnaryOperation, label::String="unary operation")
    _verify_carrier_in_theory(theory, op.source_carrier, "$(label) source carrier")
    _verify_carrier_in_theory(theory, op.target_carrier, "$(label) target carrier")
    _verify_total_map_in_theory(theory, op.op_map, op.op_resp_ref, op.source_carrier.decl, op.target_carrier.decl, "$(label) op_map")
    formal_symbol(op.op_map) == op.op_sym || throw(ArgumentError("$(label) op_sym mismatch"))
    return op
end

function _verify_het_binary_op_in_theory(theory::TheorySnapshot, op::HeterogeneousBinaryOperation, label::String="heterogeneous binary operation")
    pres = op.presentation
    _verify_carrier_in_theory(theory, pres.left_carrier, "$(label) left carrier")
    _verify_carrier_in_theory(theory, pres.right_carrier, "$(label) right carrier")
    _verify_carrier_in_theory(theory, op.output_carrier, "$(label) output carrier")
    _verify_carrier_in_theory(theory, pres.product_carrier, "$(label) product carrier")
    _verify_total_map_in_theory(theory, pres.proj1, pres.proj1_resp_ref, pres.product_carrier.decl, pres.left_carrier.decl, "$(label) proj1")
    _verify_total_map_in_theory(theory, pres.proj2, pres.proj2_resp_ref, pres.product_carrier.decl, pres.right_carrier.decl, "$(label) proj2")
    _verify_total_map_in_theory(theory, op.op_map, op.op_resp_ref, pres.product_carrier.decl, op.output_carrier.decl, "$(label) op_map")
    formal_symbol(op.op_map) == op.op_sym || throw(ArgumentError("$(label) op_sym mismatch"))
    _verify_evidence(theory, pres.pair_exists,
        het_product_existence_formula(pres.left_carrier.symbol, pres.right_carrier.symbol, pres.product_carrier.symbol, pres.proj1_sym, pres.proj2_sym),
        "$(label) pair_exists")
    _verify_evidence(theory, pres.pair_unique,
        het_product_uniqueness_formula(pres.left_carrier.symbol, pres.right_carrier.symbol, pres.product_carrier.symbol, pres.proj1_sym, pres.proj2_sym),
        "$(label) pair_unique")
    return op
end

# ---------------------------------------------------------------------------
# P2A-C02: Nullary Constant <-> Monoid Identity Map Correspondence Formula
# ---------------------------------------------------------------------------

"""
    nullary_constant_correspondence_formula(T_sym, S_sym, c_sym, e_sym)

Formula: `∀t∈T, ∀x∈S, c(t) =_S e(x)`.
Establishes mathematical correspondence between a nullary operation `c : T → S`
(from a singleton carrier `T`) and a constant identity map `e : S → S`.
"""
function nullary_constant_correspondence_formula(T_sym::FormalTerm, S_sym::FormalTerm,
        c_sym::FormalTerm, e_sym::FormalTerm)
    return forall_in(T_sym, t ->
        forall_in(S_sym, x ->
            element_equality_formula(S_sym, apply_term(c_sym, t), apply_term(e_sym, x))
        )
    )
end
