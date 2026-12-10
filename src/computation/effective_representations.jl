# GEN4A-A: Effective Mathematical Representations & Operation Realizations.
#
# Layer 2 (Effective Representation):
# Connects formal mathematical carriers and operations (`AlgebraicCarrier`,
# `UniversalOperation`) to executable, exact data representations without
# conflating Julia `==` with setoid equality, or unverified callbacks with
# mathematically verified operations.

const VALID_EQUALITY_DECISIONS = (:EQUAL, :NOT_EQUAL, :UNKNOWN)

function _normalize_eq_decision(res)::Symbol
    if res === true
        return :EQUAL
    elseif res === false
        return :NOT_EQUAL
    elseif res isa Symbol && (res in VALID_EQUALITY_DECISIONS)
        return res
    else
        throw(ArgumentError("Equality decider must return Bool or one of $(VALID_EQUALITY_DECISIONS), got $(repr(res))"))
    end
end

"""
    EffectiveCarrier

Effective computational representation of a formal `AlgebraicCarrier`.
Distinguishes:
- complete finite enumeration vs partial/infinite representation (`is_complete_enumeration`)
- setoid equality decision (`:EQUAL`, `:NOT_EQUAL`, `:UNKNOWN`) vs Julia `==`
- exactness and provenance.
"""
struct EffectiveCarrier
    carrier::AlgebraicCarrier
    theory::TheorySnapshot
    rep_type::Type
    elements::Union{Nothing, Vector{Any}}
    is_complete_enumeration::Bool
    is_valid_element::Function
    eq_decider::Union{Nothing, Function}
    is_exact::Bool
    provenance::Symbol
end

"""
    decide_equality(ec::EffectiveCarrier, a, b) -> Symbol

Decide mathematical equality of two representation elements in `ec`.
Returns `:EQUAL`, `:NOT_EQUAL`, or `:UNKNOWN`. Never conflates `:UNKNOWN`
with `:NOT_EQUAL`.
"""
function decide_equality(ec::EffectiveCarrier, a, b)::Symbol
    ec.is_valid_element(a) || throw(ArgumentError("Left element $(repr(a)) is not a valid element of carrier $(ec.carrier.decl.semantic_key)"))
    ec.is_valid_element(b) || throw(ArgumentError("Right element $(repr(b)) is not a valid element of carrier $(ec.carrier.decl.semantic_key)"))
    ec.eq_decider === nothing && return :UNKNOWN
    return _normalize_eq_decision(ec.eq_decider(a, b))
end

"""
    finite_carrier_representation(theory, carrier, elements;
        eq_decider=nothing, is_complete=true, is_valid=nothing,
        is_exact=true, provenance=:explicit_finite_table,
        verify_equivalence=true) -> EffectiveCarrier

Construct a finite effective carrier representation bound to `theory` and `carrier`.
When `is_complete=true` and `eq_decider !== nothing` and `verify_equivalence=true`,
verifies reflexivity, symmetry, and transitivity of the equality decider on all elements.
"""
function finite_carrier_representation(
        theory::TheorySnapshot,
        carrier::AlgebraicCarrier,
        elements::AbstractVector;
        eq_decider::Union{Nothing, Function} = (x, y) -> (x == y ? :EQUAL : :NOT_EQUAL),
        is_complete::Bool = true,
        is_valid::Union{Nothing, Function} = nothing,
        is_exact::Bool = true,
        provenance::Symbol = :explicit_finite_table,
        verify_equivalence::Bool = true)
    _verify_carrier_in_theory(theory, carrier, "EffectiveCarrier")
    elems = Any[e for e in elements]
    rep_T = isempty(elems) ? Any : mapreduce(typeof, promote_type, elems)

    wrapped_eq = if eq_decider === nothing
        nothing
    else
        (x, y) -> _normalize_eq_decision(eq_decider(x, y))
    end

    valid_fn = if is_valid !== nothing
        is_valid
    elseif wrapped_eq !== nothing
        x -> any(e -> wrapped_eq(x, e) == :EQUAL, elems)
    else
        x -> any(e -> x == e, elems)
    end

    if is_complete && wrapped_eq !== nothing && verify_equivalence
        n = length(elems)
        for i in 1:n
            wrapped_eq(elems[i], elems[i]) == :EQUAL ||
                throw(ArgumentError("Equality decider failed reflexivity on $(repr(elems[i])) for $(carrier.decl.semantic_key)"))
        end
        for i in 1:n, j in 1:n
            rij = wrapped_eq(elems[i], elems[j])
            rji = wrapped_eq(elems[j], elems[i])
            if rij == :EQUAL && rji != :EQUAL
                throw(ArgumentError("Equality decider failed symmetry on ($(repr(elems[i])), $(repr(elems[j])))"))
            end
        end
        for i in 1:n, j in 1:n, k in 1:n
            if wrapped_eq(elems[i], elems[j]) == :EQUAL && wrapped_eq(elems[j], elems[k]) == :EQUAL
                wrapped_eq(elems[i], elems[k]) == :EQUAL ||
                    throw(ArgumentError("Equality decider failed transitivity on ($(repr(elems[i])), $(repr(elems[j])), $(repr(elems[k])))"))
            end
        end
    end

    return EffectiveCarrier(carrier, theory, rep_T, elems, is_complete, valid_fn, wrapped_eq, is_exact, provenance)
end

"""
    general_carrier_representation(theory, carrier, rep_type;
        is_valid, eq_decider=nothing, is_exact=true, provenance=:exact_backend) -> EffectiveCarrier

Construct a non-enumerable (e.g. infinite or symbolic) effective carrier representation.
`is_complete_enumeration` is always `false`.
"""
function general_carrier_representation(
        theory::TheorySnapshot,
        carrier::AlgebraicCarrier,
        rep_type::Type;
        is_valid::Function = x -> x isa rep_type,
        eq_decider::Union{Nothing, Function} = nothing,
        is_exact::Bool = true,
        provenance::Symbol = :exact_backend)
    _verify_carrier_in_theory(theory, carrier, "EffectiveCarrier")
    wrapped_eq = eq_decider === nothing ? nothing : ((x, y) -> _normalize_eq_decision(eq_decider(x, y)))
    return EffectiveCarrier(carrier, theory, rep_type, nothing, false, is_valid, wrapped_eq, is_exact, provenance)
end

"""
    EffectiveOperation

Effective computational realization of a formal `UniversalOperation`.
Tracks provenance, verification status (totality & setoid respectfulness),
and operation evaluation count.
"""
struct EffectiveOperation
    op::UniversalOperation
    theory::TheorySnapshot
    input_carriers::Vector{EffectiveCarrier}
    output_carrier::EffectiveCarrier
    evaluator::Function
    table::Union{Nothing, Dict{Tuple, Any}}
    provenance::Symbol
    verified_total::Bool
    verified_respectful::Bool
    is_exact::Bool
    op_count::Base.RefValue{Int}
end

function _verify_op_carrier_bindings(theory::TheorySnapshot, op::UniversalOperation,
        input_carriers::Vector{EffectiveCarrier}, output_carrier::EffectiveCarrier)
    _verify_universal_op_in_theory(theory, op, "EffectiveOperation $(operation_key(op))")
    sig = operation_signature(op)
    length(input_carriers) == arity(sig) ||
        throw(ArgumentError("Arity mismatch for $(operation_key(op)): expected $(arity(sig)), got $(length(input_carriers))"))
    for (i, (ec, expected_sort)) in enumerate(zip(input_carriers, input_sorts(sig)))
        ec.carrier.decl == expected_sort.decl ||
            throw(ArgumentError("Input sort $(i) mismatch for $(operation_key(op)): expected $(expected_sort.decl.semantic_key), got $(ec.carrier.decl.semantic_key)"))
    end
    output_carrier.carrier.decl == output_sort(sig).decl ||
        throw(ArgumentError("Output sort mismatch for $(operation_key(op)): expected $(output_sort(sig).decl.semantic_key), got $(output_carrier.carrier.decl.semantic_key)"))
    return nothing
end

function _cartesian_tuples(vecs::Vector{Vector{Any}})
    if isempty(vecs)
        return Tuple[()]
    end
    result = Tuple[()]
    for v in vecs
        next = Tuple[]
        for prefix in result
            for elem in v
                push!(next, (prefix..., elem))
            end
        end
        result = next
    end
    return result
end

function _lookup_table_entry(table::Dict{Tuple, Any}, input_carriers::Vector{EffectiveCarrier}, args::Tuple)
    if haskey(table, args)
        return (true, table[args])
    end
    # Fallback to setoid-equal key lookup for non-trivial setoids
    for (k, v) in table
        length(k) == length(args) || continue
        matched = true
        for (ec, ki, ai) in zip(input_carriers, k, args)
            if decide_equality(ec, ki, ai) != :EQUAL
                matched = false
                break
            end
        end
        if matched
            return (true, v)
        end
    end
    return (false, nothing)
end

"""
    finite_operation_table(theory, op, input_carriers, output_carrier, raw_table;
        check_respectfulness=true, provenance=:finite_table) -> EffectiveOperation

Construct a verified finite operation table for `op`.
Validates:
1. Operation and carrier bindings in `theory`.
2. All input carriers have complete finite enumerations.
3. Table is total on the finite input domain.
4. Every output is a valid element of `output_carrier`.
5. If `check_respectfulness=true` and equality deciders are available,
   verifies that setoid-equal inputs yield setoid-equal outputs.
"""
function finite_operation_table(
        theory::TheorySnapshot,
        op::UniversalOperation,
        input_carriers::Vector{EffectiveCarrier},
        output_carrier::EffectiveCarrier,
        raw_table::AbstractDict;
        check_respectfulness::Bool = true,
        provenance::Symbol = :finite_table)
    _verify_op_carrier_bindings(theory, op, input_carriers, output_carrier)
    for (i, ec) in enumerate(input_carriers)
        ec.is_complete_enumeration && ec.elements !== nothing ||
            throw(ArgumentError("Input carrier $(i) ($(ec.carrier.decl.semantic_key)) must have a complete finite enumeration for finite_operation_table"))
    end

    # Normalize keys to Tuples
    table = Dict{Tuple, Any}()
    n_in = length(input_carriers)
    for (k, v) in raw_table
        kt = k isa Tuple ? k : (n_in == 1 ? (k,) : throw(ArgumentError("Table key $(repr(k)) must be a Tuple of length $(n_in)")))
        length(kt) == n_in ||
            throw(ArgumentError("Table key $(repr(kt)) has length $(length(kt)), expected $(n_in)"))
        for (i, (ec, ki)) in enumerate(zip(input_carriers, kt))
            ec.is_valid_element(ki) ||
                throw(ArgumentError("Table input $(i) ($(repr(ki))) is not a valid element of $(ec.carrier.decl.semantic_key)"))
        end
        output_carrier.is_valid_element(v) ||
            throw(ArgumentError("Table output $(repr(v)) for input $(repr(kt)) is not a valid element of $(output_carrier.carrier.decl.semantic_key)"))
        table[kt] = v
    end

    # Check totality over the complete finite domain
    domain_vecs = Vector{Any}[ec.elements for ec in input_carriers]
    all_inputs = _cartesian_tuples(domain_vecs)
    frozen = Dict{Tuple, Any}()
    for inp in all_inputs
        found, val = _lookup_table_entry(table, input_carriers, inp)
        found || throw(ArgumentError("Finite operation table for $(operation_key(op)) is missing input $(repr(inp))"))
        frozen[inp] = val
    end

    # Check setoid respectfulness
    verified_resp = false
    if check_respectfulness && output_carrier.eq_decider !== nothing &&
            all(ec -> ec.eq_decider !== nothing, input_carriers)
        for inp1 in all_inputs
            v1 = frozen[inp1]
            for inp2 in all_inputs
                all_eq = true
                for (ec, a1, a2) in zip(input_carriers, inp1, inp2)
                    if decide_equality(ec, a1, a2) != :EQUAL
                        all_eq = false
                        break
                    end
                end
                if all_eq
                    v2 = frozen[inp2]
                    decide_equality(output_carrier, v1, v2) == :EQUAL ||
                        throw(ArgumentError("Operation $(operation_key(op)) violates setoid respectfulness: $(repr(inp1)) = $(repr(inp2)) but $(repr(v1)) != $(repr(v2))"))
                end
            end
        end
        verified_resp = true
    end

    op_count = Ref(0)
    eval_fn = function(args::Tuple)
        op_count[] += 1
        found, val = _lookup_table_entry(frozen, input_carriers, args)
        found || throw(ArgumentError("Input $(repr(args)) not in domain of $(operation_key(op))"))
        return val
    end

    return EffectiveOperation(
        op, theory, input_carriers, output_carrier, eval_fn, frozen,
        provenance, true, verified_resp,
        output_carrier.is_exact && all(ec -> ec.is_exact, input_carriers),
        op_count)
end

"""
    freeze_operation_callback(theory, op, input_carriers, output_carrier, fn;
        check_respectfulness=true) -> EffectiveOperation

Evaluate a user-provided Julia callback `fn` over all elements of complete finite
input carriers, freeze the results into an immutable table, and verify totality,
output membership, and setoid respectfulness.
"""
function freeze_operation_callback(
        theory::TheorySnapshot,
        op::UniversalOperation,
        input_carriers::Vector{EffectiveCarrier},
        output_carrier::EffectiveCarrier,
        fn::Function;
        check_respectfulness::Bool = true)
    _verify_op_carrier_bindings(theory, op, input_carriers, output_carrier)
    for (i, ec) in enumerate(input_carriers)
        ec.is_complete_enumeration && ec.elements !== nothing ||
            throw(ArgumentError("Input carrier $(i) must have a complete finite enumeration to freeze callback"))
    end
    domain_vecs = Vector{Any}[ec.elements for ec in input_carriers]
    raw = Dict{Tuple, Any}()
    for inp in _cartesian_tuples(domain_vecs)
        raw[inp] = isempty(inp) ? fn() : fn(inp...)
    end
    return finite_operation_table(theory, op, input_carriers, output_carrier, raw;
        check_respectfulness=check_respectfulness, provenance=:frozen_callback)
end

"""
    callback_operation_realization(theory, op, input_carriers, output_carrier, fn;
        is_exact=true) -> EffectiveOperation

Wrap a general Julia callback for non-finite or open domains.
Explicitly marks `provenance = :unverified_callback`, `verified_total = false`,
`verified_respectful = false` so it never falsely claims global mathematical verification.
"""
function callback_operation_realization(
        theory::TheorySnapshot,
        op::UniversalOperation,
        input_carriers::Vector{EffectiveCarrier},
        output_carrier::EffectiveCarrier,
        fn::Function;
        is_exact::Bool = true)
    _verify_op_carrier_bindings(theory, op, input_carriers, output_carrier)
    op_count = Ref(0)
    eval_fn = function(args::Tuple)
        length(args) == length(input_carriers) ||
            throw(ArgumentError("Arity mismatch calling $(operation_key(op))"))
        for (i, (ec, a)) in enumerate(zip(input_carriers, args))
            ec.is_valid_element(a) ||
                throw(ArgumentError("Argument $(i) ($(repr(a))) is not a valid element of $(ec.carrier.decl.semantic_key)"))
        end
        op_count[] += 1
        out = isempty(args) ? fn() : fn(args...)
        output_carrier.is_valid_element(out) ||
            throw(ArgumentError("Callback output $(repr(out)) is not a valid element of $(output_carrier.carrier.decl.semantic_key)"))
        return out
    end
    return EffectiveOperation(
        op, theory, input_carriers, output_carrier, eval_fn, nothing,
        :unverified_callback, false, false, is_exact, op_count)
end

"""
    apply_effective_op(eop::EffectiveOperation, args...)

Execute `eop` on representation arguments, validating arity and sorts.
"""
apply_effective_op(eop::EffectiveOperation, args...) = eop.evaluator(Tuple(args))
reset_op_count!(eop::EffectiveOperation) = (eop.op_count[] = 0; nothing)

"""
    EffectiveRepresentation

Complete or partial effective computational realization of a `GenerativeTheorySpec`.
"""
struct EffectiveRepresentation
    spec::GenerativeTheorySpec
    carriers::Dict{String, EffectiveCarrier}
    operations::Dict{String, EffectiveOperation}
    relations::Dict{String, Function}
    maps::Dict{String, Function}
end

"""
    effective_representation(spec, carriers, operations; relations=Dict(), maps=Dict()) -> EffectiveRepresentation

Bind effective carrier and operation realizations to `spec`.
Verifies that every carrier and operation belongs to `spec.theory`.
"""
function effective_representation(
        spec::GenerativeTheorySpec,
        carriers::AbstractVector{EffectiveCarrier},
        operations::AbstractVector{EffectiveOperation};
        relations::Dict{String, Function} = Dict{String, Function}(),
        maps::Dict{String, Function} = Dict{String, Function}())
    c_dict = Dict{String, EffectiveCarrier}()
    for ec in carriers
        _verify_carrier_in_theory(spec.theory, ec.carrier, "EffectiveRepresentation carrier")
        c_dict[ec.carrier.decl.semantic_key] = ec
    end
    op_dict = Dict{String, EffectiveOperation}()
    for eop in operations
        _verify_universal_op_in_theory(spec.theory, eop.op, "EffectiveRepresentation op $(operation_key(eop.op))")
        op_dict[operation_key(eop.op)] = eop
    end
    return EffectiveRepresentation(spec, c_dict, op_dict, relations, maps)
end

has_effective_carrier(rep::EffectiveRepresentation, c::AlgebraicCarrier) =
    haskey(rep.carriers, c.decl.semantic_key)
get_effective_carrier(rep::EffectiveRepresentation, c::AlgebraicCarrier) =
    rep.carriers[c.decl.semantic_key]

has_effective_operation(rep::EffectiveRepresentation, op::UniversalOperation) =
    haskey(rep.operations, operation_key(op))
get_effective_operation(rep::EffectiveRepresentation, op::UniversalOperation) =
    rep.operations[operation_key(op)]

function reset_all_op_counts!(rep::EffectiveRepresentation)
    for eop in values(rep.operations)
        eop.op_count[] = 0
    end
    return nothing
end

total_op_count(rep::EffectiveRepresentation) =
    sum(eop.op_count[] for eop in values(rep.operations); init=0)
