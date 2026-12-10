# GEN4A-C: Mathematical Capability & Property Evidence Resolution.
#
# Resolves mathematical properties (`:associative`, `:commutative`, `:has_identity`,
# `:has_inverse`, `:left_distributive`, `:right_distributive`, `:finite_complete`,
# `:decidable_equality`) from actual `EquationalLaw`s and `EffectiveRepresentation`s —
# NEVER from operation names or structure type names.

"""
    PropertyEvidence

Verified mathematical property bound to a specific operation or carrier key
and a specific `TheorySnapshot` identity (`theory_id`).
"""
struct PropertyEvidence
    property::Symbol
    target_key::String
    source_tier::Symbol        # :kernel_checked, :theory_axiom, :finite_model_verified, :representation_contract
    law::Union{Nothing, EquationalLaw}
    witness::Any               # e.g. identity NullaryOperation, inverse UnaryOperation
    theory_id::UInt64
end

_theory_identity(t::TheorySnapshot) = objectid(t)

function _is_binary_op_app(t::AlgTerm, op_key::String)
    return t isa AlgApp && operation_key(t.op) == op_key && length(t.args) == 2
end

function _law_is_associativity(law::EquationalLaw, op_key::String)::Bool
    isempty(law.conditions) || return false
    function check_dir(l::AlgTerm, r::AlgTerm)
        _is_binary_op_app(l, op_key) && _is_binary_op_app(r, op_key) || return false
        # l = op(op(x, y), z), r = op(x, op(y, z))
        _is_binary_op_app(l.args[1], op_key) && _is_binary_op_app(r.args[2], op_key) || return false
        x1 = l.args[1].args[1]; y1 = l.args[1].args[2]; z1 = l.args[2]
        x2 = r.args[1]; y2 = r.args[2].args[1]; z2 = r.args[2].args[2]
        (x1 isa AlgVar && y1 isa AlgVar && z1 isa AlgVar) || return false
        length(Set([x1.name, y1.name, z1.name])) == 3 || return false
        return alg_term_equal(x1, x2) && alg_term_equal(y1, y2) && alg_term_equal(z1, z2)
    end
    return check_dir(law.lhs, law.rhs) || check_dir(law.rhs, law.lhs)
end

function _law_is_commutativity(law::EquationalLaw, op_key::String)::Bool
    isempty(law.conditions) || return false
    l, r = law.lhs, law.rhs
    _is_binary_op_app(l, op_key) && _is_binary_op_app(r, op_key) || return false
    x1, y1 = l.args[1], l.args[2]
    x2, y2 = r.args[1], r.args[2]
    (x1 isa AlgVar && y1 isa AlgVar) || return false
    x1.name != y1.name || return false
    return alg_term_equal(x1, y2) && alg_term_equal(y1, x2)
end

function _extract_nullary_op(t::AlgTerm)
    if t isa AlgApp && isempty(t.args)
        return t.op
    end
    return nothing
end

function _law_is_left_identity(law::EquationalLaw, op_key::String)
    isempty(law.conditions) || return nothing
    function check_dir(l::AlgTerm, r::AlgTerm)
        _is_binary_op_app(l, op_key) && r isa AlgVar || return nothing
        e_op = _extract_nullary_op(l.args[1])
        e_op === nothing && return nothing
        alg_term_equal(l.args[2], r) && return e_op
        return nothing
    end
    return something(check_dir(law.lhs, law.rhs), check_dir(law.rhs, law.lhs), Some(nothing))
end

function _law_is_right_identity(law::EquationalLaw, op_key::String)
    isempty(law.conditions) || return nothing
    function check_dir(l::AlgTerm, r::AlgTerm)
        _is_binary_op_app(l, op_key) && r isa AlgVar || return nothing
        e_op = _extract_nullary_op(l.args[2])
        e_op === nothing && return nothing
        alg_term_equal(l.args[1], r) && return e_op
        return nothing
    end
    return something(check_dir(law.lhs, law.rhs), check_dir(law.rhs, law.lhs), Some(nothing))
end

function _law_is_left_inverse(law::EquationalLaw, op_key::String, id_key::String)
    isempty(law.conditions) || return nothing
    function check_dir(l::AlgTerm, r::AlgTerm)
        _is_binary_op_app(l, op_key) || return nothing
        e_op = _extract_nullary_op(r)
        (e_op !== nothing && operation_key(e_op) == id_key) || return nothing
        (l.args[1] isa AlgApp && length(l.args[1].args) == 1 && l.args[2] isa AlgVar) || return nothing
        alg_term_equal(l.args[1].args[1], l.args[2]) && return l.args[1].op
        return nothing
    end
    return something(check_dir(law.lhs, law.rhs), check_dir(law.rhs, law.lhs), Some(nothing))
end

function _law_is_right_inverse(law::EquationalLaw, op_key::String, id_key::String)
    isempty(law.conditions) || return nothing
    function check_dir(l::AlgTerm, r::AlgTerm)
        _is_binary_op_app(l, op_key) || return nothing
        e_op = _extract_nullary_op(r)
        (e_op !== nothing && operation_key(e_op) == id_key) || return nothing
        (l.args[2] isa AlgApp && length(l.args[2].args) == 1 && l.args[1] isa AlgVar) || return nothing
        alg_term_equal(l.args[2].args[1], l.args[1]) && return l.args[2].op
        return nothing
    end
    return something(check_dir(law.lhs, law.rhs), check_dir(law.rhs, law.lhs), Some(nothing))
end

function _law_is_left_distributive(law::EquationalLaw, mul_key::String, add_key::String)::Bool
    isempty(law.conditions) || return false
    function check_dir(l::AlgTerm, r::AlgTerm)
        # mul(x, add(y, z)) = add(mul(x, y), mul(x, z))
        _is_binary_op_app(l, mul_key) && _is_binary_op_app(r, add_key) || return false
        x1 = l.args[1]; _is_binary_op_app(l.args[2], add_key) || return false
        y1, z1 = l.args[2].args[1], l.args[2].args[2]
        (x1 isa AlgVar && y1 isa AlgVar && z1 isa AlgVar) || return false
        length(Set([x1.name, y1.name, z1.name])) == 3 || return false
        _is_binary_op_app(r.args[1], mul_key) && _is_binary_op_app(r.args[2], mul_key) || return false
        return alg_term_equal(r.args[1].args[1], x1) && alg_term_equal(r.args[1].args[2], y1) &&
               alg_term_equal(r.args[2].args[1], x1) && alg_term_equal(r.args[2].args[2], z1)
    end
    return check_dir(law.lhs, law.rhs) || check_dir(law.rhs, law.lhs)
end

function _law_is_right_distributive(law::EquationalLaw, mul_key::String, add_key::String)::Bool
    isempty(law.conditions) || return false
    function check_dir(l::AlgTerm, r::AlgTerm)
        # mul(add(x, y), z) = add(mul(x, z), mul(y, z))
        _is_binary_op_app(l, mul_key) && _is_binary_op_app(r, add_key) || return false
        _is_binary_op_app(l.args[1], add_key) || return false
        x1, y1 = l.args[1].args[1], l.args[1].args[2]
        z1 = l.args[2]
        (x1 isa AlgVar && y1 isa AlgVar && z1 isa AlgVar) || return false
        length(Set([x1.name, y1.name, z1.name])) == 3 || return false
        _is_binary_op_app(r.args[1], mul_key) && _is_binary_op_app(r.args[2], mul_key) || return false
        return alg_term_equal(r.args[1].args[1], x1) && alg_term_equal(r.args[1].args[2], z1) &&
               alg_term_equal(r.args[2].args[1], y1) && alg_term_equal(r.args[2].args[2], z1)
    end
    return check_dir(law.lhs, law.rhs) || check_dir(law.rhs, law.lhs)
end

_law_source_tier(law::EquationalLaw) = law.evidence isa Theorem ? :kernel_checked : :theory_axiom

"""
    resolve_property_evidence(spec::GenerativeTheorySpec, property::Symbol, op::UniversalOperation;
        secondary_op=nothing, rep=nothing) -> Union{Nothing, PropertyEvidence}

Query whether `spec` (and optionally `rep`) provides verified mathematical evidence
for `property` on `op`. Checks actual `EquationalLaw` structure, never operation names.
"""
function resolve_property_evidence(
        spec::GenerativeTheorySpec,
        property::Symbol,
        op::UniversalOperation;
        secondary_op::Union{Nothing, UniversalOperation} = nothing,
        rep::Union{Nothing, EffectiveRepresentation} = nothing)
    op_key = operation_key(op)
    tid = _theory_identity(spec.theory)

    if property == :associative
        for law in spec.laws
            if _law_is_associativity(law, op_key)
                return PropertyEvidence(:associative, op_key, _law_source_tier(law), law, nothing, tid)
            end
        end
        return nothing
    elseif property == :commutative
        for law in spec.laws
            if _law_is_commutativity(law, op_key)
                return PropertyEvidence(:commutative, op_key, _law_source_tier(law), law, nothing, tid)
            end
        end
        return nothing
    elseif property == :has_identity
        left_ids = Dict{String, Tuple{UniversalOperation, EquationalLaw}}()
        right_ids = Dict{String, Tuple{UniversalOperation, EquationalLaw}}()
        for law in spec.laws
            le = _law_is_left_identity(law, op_key)
            if le !== nothing
                left_ids[operation_key(le)] = (le, law)
            end
            re = _law_is_right_identity(law, op_key)
            if re !== nothing
                right_ids[operation_key(re)] = (re, law)
            end
        end
        for (ek, (e_op, llaw)) in left_ids
            if haskey(right_ids, ek)
                return PropertyEvidence(:has_identity, op_key, _law_source_tier(llaw), llaw, e_op, tid)
            end
        end
        return nothing
    elseif property == :has_inverse
        id_ev = resolve_property_evidence(spec, :has_identity, op)
        id_ev === nothing && return nothing
        id_key = operation_key(id_ev.witness)
        left_invs = Dict{String, Tuple{UniversalOperation, EquationalLaw}}()
        right_invs = Dict{String, Tuple{UniversalOperation, EquationalLaw}}()
        for law in spec.laws
            li = _law_is_left_inverse(law, op_key, id_key)
            if li !== nothing
                left_invs[operation_key(li)] = (li, law)
            end
            ri = _law_is_right_inverse(law, op_key, id_key)
            if ri !== nothing
                right_invs[operation_key(ri)] = (ri, law)
            end
        end
        for (ik, (i_op, llaw)) in left_invs
            if haskey(right_invs, ik)
                return PropertyEvidence(:has_inverse, op_key, _law_source_tier(llaw), llaw, i_op, tid)
            end
        end
        return nothing
    elseif property == :left_distributive
        secondary_op === nothing && return nothing
        add_key = operation_key(secondary_op)
        for law in spec.laws
            if _law_is_left_distributive(law, op_key, add_key)
                return PropertyEvidence(:left_distributive, op_key, _law_source_tier(law), law, secondary_op, tid)
            end
        end
        return nothing
    elseif property == :right_distributive
        secondary_op === nothing && return nothing
        add_key = operation_key(secondary_op)
        for law in spec.laws
            if _law_is_right_distributive(law, op_key, add_key)
                return PropertyEvidence(:right_distributive, op_key, _law_source_tier(law), law, secondary_op, tid)
            end
        end
        return nothing
    end
    return nothing
end

"""
    resolve_carrier_capability(spec::GenerativeTheorySpec, property::Symbol, carrier::AlgebraicCarrier,
        rep::EffectiveRepresentation) -> Union{Nothing, PropertyEvidence}

Query effective carrier capabilities (`:finite_complete`, `:decidable_equality`).
"""
function resolve_carrier_capability(
        spec::GenerativeTheorySpec,
        property::Symbol,
        carrier::AlgebraicCarrier,
        rep::EffectiveRepresentation)
    _theory_identity(spec.theory) == _theory_identity(rep.spec.theory) || return nothing
    has_effective_carrier(rep, carrier) || return nothing
    ec = get_effective_carrier(rep, carrier)
    ck = carrier.decl.semantic_key
    tid = _theory_identity(spec.theory)
    if property == :finite_complete
        if ec.is_complete_enumeration && ec.elements !== nothing
            return PropertyEvidence(:finite_complete, ck, :representation_contract, nothing, length(ec.elements), tid)
        end
    elseif property == :decidable_equality
        if ec.eq_decider !== nothing
            return PropertyEvidence(:decidable_equality, ck, :representation_contract, nothing, ec.eq_decider, tid)
        end
    end
    return nothing
end
