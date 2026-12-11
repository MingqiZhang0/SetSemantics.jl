# Algebra Phase 2C: Generic Finite Multi-Sorted Generated Subalgebras,
# Generation Traces, Independent Minimality Verification, and
# Mature Domain Reuse (Subgroups, Subrings, Submodules, Ideals).
#
# Mathematical boundaries:
# - Layer C (Effective Generated Structures): computes exact finite closure
#   over complete finite `EffectiveRepresentation`s with decidable setoid equality.
# - Never conflates Julia `==` with setoid equality (`decide_equality`).
# - Never treats `:UNKNOWN` equality as `:NOT_EQUAL`.
# - Never claims a budgeted/incomplete partial closure is the final generated subalgebra.
# - Never conflates a computed finite subset with an ST0 `KernelChecked` subcarrier
#   without explicit formal bridge construction.

"""
    GenerationStep

Provenance record for a single element in a generated subalgebra.
- `kind`: `:generator`, `:nullary_op`, `:operation_application`, or `:ambient_fixed`
- `step_id`: 1-based topological index (dependencies must have strictly smaller `step_id`)
- `sort_key`: `AlgebraicCarrier.decl.semantic_key`
- `element`: representative element in the effective carrier
- `op_key`: operation semantic key (for `:nullary_op` and `:operation_application`)
- `input_step_ids`: `Vector{Int}` of predecessor step IDs
- `ambient_inputs`: `Dict{Int, Any}` for fixed-sort/ambient arguments (e.g. ring scalars in ideals/submodules)
"""
struct GenerationStep
    step_id::Int
    kind::Symbol
    sort_key::String
    element::Any
    op_key::Union{Nothing, String}
    input_step_ids::Vector{Int}
    ambient_inputs::Dict{Int, Any}
end

"""
    GeneratedSubalgebra

Result of generic multi-sorted finite subalgebra (or ideal/submodule) generation.
Binds the generated elements and acyclic `GenerationStep` trace to the exact
`GenerativeTheorySpec`, `EffectiveRepresentation`, and generator set.
"""
struct GeneratedSubalgebra
    spec::GenerativeTheorySpec
    representation::EffectiveRepresentation
    generators::Dict{String, Vector{Any}}
    elements::Dict{String, Vector{Any}}
    steps::Vector{GenerationStep}
    fixed_sorts::Set{String}
    absorption_ops::Vector{Tuple{UniversalOperation, Vector{Bool}}} # (op, is_ambient_arg)
    status::Symbol                  # :SUCCESS, :RESOURCE_LIMIT, :INCONCLUSIVE, :EMPTY_CARRIER_BOUNDARY, :INVALID_INPUT
    explanation::String
    metrics::Dict{Symbol, Any}
    spec_fingerprint::UInt64
end

function _spec_fingerprint(spec::GenerativeTheorySpec, rep::EffectiveRepresentation)::UInt64
    h = hash(:Phase2CSpecFingerprint)
    for c in spec.carriers
        h = hash(c.decl.semantic_key, h)
        if has_effective_carrier(rep, c)
            ec = get_effective_carrier(rep, c)
            h = hash(ec.is_complete_enumeration, h)
            h = hash(ec.elements === nothing ? -1 : length(ec.elements), h)
        end
    end
    for op in spec.operations
        h = hash(operation_key(op), h)
    end
    return h
end

function _find_equal_step(ec::EffectiveCarrier, elem, step_ids::Vector{Int}, steps::Vector{GenerationStep})
    for sid in step_ids
        dec = decide_equality(ec, elem, steps[sid].element)
        if dec == :EQUAL
            return (:FOUND, sid)
        elseif dec == :UNKNOWN
            return (:UNKNOWN, 0)
        end
    end
    return (:NOT_FOUND, 0)
end

function _normalize_generators(spec::GenerativeTheorySpec, rep::EffectiveRepresentation,
        generators::AbstractDict)
    norm = Dict{String, Vector{Any}}()
    for c in spec.carriers
        norm[c.decl.semantic_key] = Any[]
    end
    for (k, vals) in generators
        ck = k isa AlgebraicCarrier ? k.decl.semantic_key : String(k)
        haskey(norm, ck) || throw(ArgumentError("Generator sort '$(ck)' is not a carrier of spec"))
        c = first(filter(x -> x.decl.semantic_key == ck, spec.carriers))
        has_effective_carrier(rep, c) || throw(ArgumentError("Carrier '$(ck)' has no effective representation"))
        ec = get_effective_carrier(rep, c)
        for v in vals
            ec.is_valid_element(v) ||
                throw(ArgumentError("Generator $(repr(v)) is not a valid element of carrier '$(ck)'"))
            push!(norm[ck], v)
        end
    end
    return norm
end

"""
    generate_subalgebra(spec::GenerativeTheorySpec, rep::EffectiveRepresentation;
        generators::AbstractDict,
        fixed_sorts::AbstractSet{String} = Set{String}(),
        absorption_ops::Vector{Tuple{UniversalOperation, Vector{Bool}}} = Tuple{UniversalOperation, Vector{Bool}}[],
        include_nullary::Bool = true,
        allow_empty::Bool = false,
        budget::Int = 100_000) -> GeneratedSubalgebra

Generic multi-sorted finite subalgebra closure algorithm.
- Automatically includes nullary operations (unless `include_nullary=false` or sort is fixed).
- Supports heterogeneous operations (e.g. scalar action `R × M → M`) and fixed sorts
  (where the full ambient carrier is used for fixed input positions without mutating that sort).
- Supports `absorption_ops` for ideal generation (where designated argument positions draw
  from the full ambient carrier `R`).
- Produces an acyclic `GenerationStep` trace for every generated element.
- Fails closed on `:UNKNOWN` equality, incomplete enumeration of fixed/ambient sorts,
  empty carrier boundaries, or exceeded `budget`.
"""
function generate_subalgebra(
        spec::GenerativeTheorySpec,
        rep::EffectiveRepresentation;
        generators::AbstractDict,
        fixed_sorts::AbstractSet{String} = Set{String}(),
        absorption_ops::Vector{Tuple{UniversalOperation, Vector{Bool}}} = Tuple{UniversalOperation, Vector{Bool}}[],
        include_nullary::Bool = true,
        allow_empty::Bool = false,
        budget::Int = 100_000)

    fp = _spec_fingerprint(spec, rep)
    fixed_set = Set{String}(String(s) for s in fixed_sorts)
    norm_gens = _normalize_generators(spec, rep, generators)

    # Validate carriers and decidable equality
    carriers_by_key = Dict{String, AlgebraicCarrier}()
    ecs_by_key = Dict{String, EffectiveCarrier}()
    for c in spec.carriers
        ck = c.decl.semantic_key
        has_effective_carrier(rep, c) || return GeneratedSubalgebra(
            spec, rep, norm_gens, Dict{String, Vector{Any}}(), GenerationStep[],
            fixed_set, absorption_ops, :INVALID_INPUT,
            "Missing effective carrier for '$(ck)'", Dict{Symbol, Any}(), fp)
        ec = get_effective_carrier(rep, c)
        if ec.eq_decider === nothing
            return GeneratedSubalgebra(
                spec, rep, norm_gens, Dict{String, Vector{Any}}(), GenerationStep[],
                fixed_set, absorption_ops, :INCONCLUSIVE,
                "Carrier '$(ck)' lacks decidable equality", Dict{Symbol, Any}(), fp)
        end
        if (ck in fixed_set) && (!ec.is_complete_enumeration || ec.elements === nothing)
            return GeneratedSubalgebra(
                spec, rep, norm_gens, Dict{String, Vector{Any}}(), GenerationStep[],
                fixed_set, absorption_ops, :INCONCLUSIVE,
                "Fixed sort '$(ck)' requires complete finite enumeration", Dict{Symbol, Any}(), fp)
        end
        carriers_by_key[ck] = c
        ecs_by_key[ck] = ec
    end

    # Collect active operations: (op, is_ambient_arg_vec)
    active_ops = Tuple{UniversalOperation, Vector{Bool}}[]
    if isempty(absorption_ops)
        for op in spec.operations
            has_effective_operation(rep, op) || return GeneratedSubalgebra(
                spec, rep, norm_gens, Dict{String, Vector{Any}}(), GenerationStep[],
                fixed_set, absorption_ops, :INVALID_INPUT,
                "Missing effective operation for '$(operation_key(op))'", Dict{Symbol, Any}(), fp)
            sig = operation_signature(op)
            out_k = output_sort(sig).decl.semantic_key
            out_k in fixed_set && continue
            if op isa NullaryOperation && !include_nullary
                continue
            end
            amb = Bool[(s.decl.semantic_key in fixed_set) for s in input_sorts(sig)]
            push!(active_ops, (op, amb))
        end
    else
        for (op, amb) in absorption_ops
            has_effective_operation(rep, op) || return GeneratedSubalgebra(
                spec, rep, norm_gens, Dict{String, Vector{Any}}(), GenerationStep[],
                fixed_set, absorption_ops, :INVALID_INPUT,
                "Missing effective operation for '$(operation_key(op))'", Dict{Symbol, Any}(), fp)
            sig = operation_signature(op)
            length(amb) == arity(sig) || throw(ArgumentError("Ambient mask length mismatch for $(operation_key(op))"))
            for (i, is_amb) in enumerate(amb)
                if is_amb
                    ik = input_sorts(sig)[i].decl.semantic_key
                    ec_i = ecs_by_key[ik]
                    (ec_i.is_complete_enumeration && ec_i.elements !== nothing) || return GeneratedSubalgebra(
                        spec, rep, norm_gens, Dict{String, Vector{Any}}(), GenerationStep[],
                        fixed_set, absorption_ops, :INCONCLUSIVE,
                        "Ambient input sort '$(ik)' of '$(operation_key(op))' requires complete finite enumeration",
                        Dict{Symbol, Any}(), fp)
                end
            end
            push!(active_ops, (op, amb))
        end
    end

    steps = GenerationStep[]
    sort_step_ids = Dict{String, Vector{Int}}(c.decl.semantic_key => Int[] for c in spec.carriers)
    op_calls = 0
    iterations = 0

    function _try_add!(sort_key::String, elem, kind::Symbol, op_key::Union{Nothing, String},
            in_ids::Vector{Int}, amb_in::Dict{Int, Any})
        ec = ecs_by_key[sort_key]
        ec.is_valid_element(elem) || return (:INVALID, false)
        st, _ = _find_equal_step(ec, elem, sort_step_ids[sort_key], steps)
        st == :UNKNOWN && return (:UNKNOWN, false)
        st == :FOUND && return (:OK, false)
        sid = length(steps) + 1
        push!(steps, GenerationStep(sid, kind, sort_key, elem, op_key, in_ids, amb_in))
        push!(sort_step_ids[sort_key], sid)
        return (:OK, true)
    end

    # 1. Seed initial generators
    for c in spec.carriers
        ck = c.decl.semantic_key
        ck in fixed_set && continue
        for g in norm_gens[ck]
            st, _ = _try_add!(ck, g, :generator, nothing, Int[], Dict{Int, Any}())
            if st == :UNKNOWN
                return GeneratedSubalgebra(spec, rep, norm_gens, Dict{String, Vector{Any}}(),
                    steps, fixed_set, absorption_ops, :INCONCLUSIVE,
                    "Equality undecided while seeding generator in '$(ck)'",
                    Dict{Symbol, Any}(:op_calls => op_calls, :iterations => iterations), fp)
            end
        end
    end

    # 2. Seed nullary operations
    for (op, _) in active_ops
        op isa NullaryOperation || continue
        out_k = output_sort(operation_signature(op)).decl.semantic_key
        eop = get_effective_operation(rep, op)
        op_calls += 1
        val = apply_effective_op(eop)
        st, _ = _try_add!(out_k, val, :nullary_op, operation_key(op), Int[], Dict{Int, Any}())
        if st == :UNKNOWN
            return GeneratedSubalgebra(spec, rep, norm_gens, Dict{String, Vector{Any}}(),
                steps, fixed_set, absorption_ops, :INCONCLUSIVE,
                "Equality undecided while seeding nullary operation '$(operation_key(op))'",
                Dict{Symbol, Any}(:op_calls => op_calls, :iterations => iterations), fp)
        end
    end

    # 3. Fixed-point closure loop
    changed = true
    while changed
        changed = false
        iterations += 1
        for (op, amb_mask) in active_ops
            op isa NullaryOperation && continue
            sig = operation_signature(op)
            in_sorts = input_sorts(sig)
            out_k = output_sort(sig).decl.semantic_key
            eop = get_effective_operation(rep, op)
            n_in = length(in_sorts)

            # Build per-argument candidate lists: (is_ambient, value_or_step_id)
            arg_lists = Vector{Vector{Any}}(undef, n_in)
            empty_arg = false
            for i in 1:n_in
                ik = in_sorts[i].decl.semantic_key
                if amb_mask[i]
                    elems_i = ecs_by_key[ik].elements
                    if elems_i === nothing || isempty(elems_i)
                        empty_arg = true
                        break
                    end
                    arg_lists[i] = elems_i
                else
                    sids_i = sort_step_ids[ik]
                    if isempty(sids_i)
                        empty_arg = true
                        break
                    end
                    arg_lists[i] = Any[sid for sid in sids_i]
                end
            end
            empty_arg && continue

            for tup in _cartesian_tuples(arg_lists)
                op_calls += 1
                if op_calls > budget
                    partial_elems = Dict{String, Vector{Any}}(
                        ck => Any[steps[sid].element for sid in sids] for (ck, sids) in sort_step_ids
                    )
                    return GeneratedSubalgebra(spec, rep, norm_gens, partial_elems, steps,
                        fixed_set, absorption_ops, :RESOURCE_LIMIT,
                        "Generation closure exceeded budget ($(budget)) after $(iterations) iterations; partial result is NOT certified closed.",
                        Dict{Symbol, Any}(:op_calls => op_calls, :iterations => iterations, :generated_count => length(steps)), fp)
                end

                eval_args = Vector{Any}(undef, n_in)
                in_ids = Int[]
                amb_in = Dict{Int, Any}()
                for i in 1:n_in
                    if amb_mask[i]
                        eval_args[i] = tup[i]
                        amb_in[i] = tup[i]
                    else
                        sid = tup[i]::Int
                        eval_args[i] = steps[sid].element
                        push!(in_ids, sid)
                    end
                end

                out_val = apply_effective_op(eop, eval_args...)
                st, added = _try_add!(out_k, out_val, :operation_application, operation_key(op), in_ids, amb_in)
                if st == :UNKNOWN
                    partial_elems = Dict{String, Vector{Any}}(
                        ck => Any[steps[sid].element for sid in sids] for (ck, sids) in sort_step_ids
                    )
                    return GeneratedSubalgebra(spec, rep, norm_gens, partial_elems, steps,
                        fixed_set, absorption_ops, :INCONCLUSIVE,
                        "Equality undecided during closure for operation '$(operation_key(op))'",
                        Dict{Symbol, Any}(:op_calls => op_calls, :iterations => iterations), fp)
                end
                if added
                    changed = true
                end
            end
        end
    end

    result_elems = Dict{String, Vector{Any}}()
    for c in spec.carriers
        ck = c.decl.semantic_key
        if ck in fixed_set
            result_elems[ck] = copy(ecs_by_key[ck].elements)
        else
            result_elems[ck] = Any[steps[sid].element for sid in sort_step_ids[ck]]
        end
    end

    # Check empty carrier boundary for non-fixed sorts
    if !allow_empty
        for c in spec.carriers
            ck = c.decl.semantic_key
            ck in fixed_set && continue
            if isempty(result_elems[ck])
                return GeneratedSubalgebra(spec, rep, norm_gens, result_elems, steps,
                    fixed_set, absorption_ops, :EMPTY_CARRIER_BOUNDARY,
                    "Empty generator set with no nullary operations yields empty sort '$(ck)'; non-empty carrier contract not satisfied.",
                    Dict{Symbol, Any}(:op_calls => op_calls, :iterations => iterations, :generated_count => length(steps)), fp)
            end
        end
    end

    metrics = Dict{Symbol, Any}(
        :op_calls => op_calls,
        :iterations => iterations,
        :generated_count => length(steps),
        :num_operations => length(active_ops),
    )
    return GeneratedSubalgebra(spec, rep, norm_gens, result_elems, steps,
        fixed_set, absorption_ops, :SUCCESS,
        "Generated finite closure with $(length(steps)) traceable elements in $(iterations) iterations ($(op_calls) op calls).",
        metrics, fp)
end

"""
    verify_generated_subalgebra(gen::GeneratedSubalgebra; independent_exhaustive=false)
        -> NamedTuple{(:valid, :minimality_verified, :reason, :checks)}

Independent verifier for `GeneratedSubalgebra`:
1. Verifies `gen.status == :SUCCESS` and spec/representation fingerprint matches.
2. Verifies all initial generators are contained in `gen.elements`.
3. Verifies every `GenerationStep` is acyclic (`input_step_ids < step_id`), valid,
   and re-evaluating the recorded operation yields a setoid-equal element.
4. Verifies NO untraceable extra elements exist in `gen.elements` (rejects forged
   larger closed subalgebras!).
5. Verifies full closure under all active operations.
6. When `independent_exhaustive=true` (for small single-sort finite carriers <= 12),
   independently enumerates all subsets containing the generators to confirm
   `gen.elements` is the unique minimal closed subset.
"""
function verify_generated_subalgebra(gen::GeneratedSubalgebra; independent_exhaustive::Bool = false)
    gen.status == :SUCCESS || return (valid=false, minimality_verified=false,
        reason="Generation status is $(gen.status), not :SUCCESS", checks=0)

    fp = _spec_fingerprint(gen.spec, gen.representation)
    fp == gen.spec_fingerprint || return (valid=false, minimality_verified=false,
        reason="Spec/representation fingerprint mismatch (stale certificate)", checks=0)

    checks = 0
    rep = gen.representation
    ecs_by_key = Dict(c.decl.semantic_key => get_effective_carrier(rep, c) for c in gen.spec.carriers)
    ops_by_key = Dict(operation_key(op) => op for op in gen.spec.operations)

    # 1. Verify step DAG
    step_by_id = Dict{Int, GenerationStep}()
    for (idx, st) in enumerate(gen.steps)
        checks += 1
        st.step_id == idx || return (valid=false, minimality_verified=false,
            reason="Non-sequential step_id $(st.step_id) at index $(idx)", checks=checks)
        haskey(ecs_by_key, st.sort_key) || return (valid=false, minimality_verified=false,
            reason="Unknown sort_key '$(st.sort_key)' in step $(idx)", checks=checks)
        ec = ecs_by_key[st.sort_key]
        ec.is_valid_element(st.element) || return (valid=false, minimality_verified=false,
            reason="Invalid element in step $(idx)", checks=checks)

        if st.kind == :generator
            gens_s = get(gen.generators, st.sort_key, Any[])
            any(g -> decide_equality(ec, g, st.element) == :EQUAL, gens_s) ||
                return (valid=false, minimality_verified=false,
                    reason="Step $(idx) claims :generator but element is not in initial generators", checks=checks)
        elseif st.kind == :nullary_op
            st.op_key !== nothing && haskey(ops_by_key, st.op_key) ||
                return (valid=false, minimality_verified=false,
                    reason="Step $(idx) references unknown nullary op $(repr(st.op_key))", checks=checks)
            op = ops_by_key[st.op_key]
            op isa NullaryOperation || return (valid=false, minimality_verified=false,
                reason="Step $(idx) op '$(st.op_key)' is not NullaryOperation", checks=checks)
            val = apply_effective_op(get_effective_operation(rep, op))
            decide_equality(ec, val, st.element) == :EQUAL ||
                return (valid=false, minimality_verified=false,
                    reason="Step $(idx) nullary op evaluation mismatch", checks=checks)
        elseif st.kind == :operation_application
            st.op_key !== nothing && haskey(ops_by_key, st.op_key) ||
                return (valid=false, minimality_verified=false,
                    reason="Step $(idx) references unknown op $(repr(st.op_key))", checks=checks)
            op = ops_by_key[st.op_key]
            sig = operation_signature(op)
            in_sorts = input_sorts(sig)
            output_sort(sig).decl.semantic_key == st.sort_key ||
                return (valid=false, minimality_verified=false,
                    reason="Step $(idx) output sort mismatch", checks=checks)
            args = Vector{Any}(undef, length(in_sorts))
            in_ptr = 1
            for i in 1:length(in_sorts)
                ik = in_sorts[i].decl.semantic_key
                if haskey(st.ambient_inputs, i)
                    val_i = st.ambient_inputs[i]
                    ecs_by_key[ik].is_valid_element(val_i) ||
                        return (valid=false, minimality_verified=false,
                            reason="Step $(idx) invalid ambient input at arg $(i)", checks=checks)
                    args[i] = val_i
                else
                    in_ptr <= length(st.input_step_ids) ||
                        return (valid=false, minimality_verified=false,
                            reason="Step $(idx) missing input_step_id for arg $(i)", checks=checks)
                    pid = st.input_step_ids[in_ptr]
                    in_ptr += 1
                    (1 <= pid < st.step_id) ||
                        return (valid=false, minimality_verified=false,
                            reason="Step $(idx) has cyclic or invalid predecessor step_id $(pid)", checks=checks)
                    pred = step_by_id[pid]
                    pred.sort_key == ik ||
                        return (valid=false, minimality_verified=false,
                            reason="Step $(idx) predecessor $(pid) sort mismatch", checks=checks)
                    args[i] = pred.element
                end
            end
            val = apply_effective_op(get_effective_operation(rep, op), args...)
            decide_equality(ec, val, st.element) == :EQUAL ||
                return (valid=false, minimality_verified=false,
                    reason="Step $(idx) operation re-evaluation mismatch", checks=checks)
        else
            return (valid=false, minimality_verified=false,
                reason="Unknown step kind $(repr(st.kind))", checks=checks)
        end
        step_by_id[st.step_id] = st
    end

    # 2. Verify all generators are contained in gen.elements
    for (ck, gvals) in gen.generators
        ck in gen.fixed_sorts && continue
        ec = ecs_by_key[ck]
        elems = get(gen.elements, ck, Any[])
        for g in gvals
            checks += 1
            any(e -> decide_equality(ec, g, e) == :EQUAL, elems) ||
                return (valid=false, minimality_verified=false,
                    reason="Initial generator $(repr(g)) missing from generated sort '$(ck)'", checks=checks)
        end
    end

    # 3. Verify NO untraceable extra elements exist in gen.elements (prevents minimality forgery)
    for c in gen.spec.carriers
        ck = c.decl.semantic_key
        ck in gen.fixed_sorts && continue
        ec = ecs_by_key[ck]
        traced_elems = [st.element for st in gen.steps if st.sort_key == ck]
        for e in get(gen.elements, ck, Any[])
            checks += 1
            any(te -> decide_equality(ec, e, te) == :EQUAL, traced_elems) ||
                return (valid=false, minimality_verified=false,
                    reason="Untraceable extra element $(repr(e)) in sort '$(ck)' violates minimality", checks=checks)
        end
    end

    # 4. Verify closure under all active operations
    active_ops = if isempty(gen.absorption_ops)
        [(op, Bool[(s.decl.semantic_key in gen.fixed_sorts) for s in input_sorts(operation_signature(op))])
         for op in gen.spec.operations if !(output_sort(operation_signature(op)).decl.semantic_key in gen.fixed_sorts)]
    else
        gen.absorption_ops
    end

    for (op, amb_mask) in active_ops
        sig = operation_signature(op)
        in_sorts = input_sorts(sig)
        out_k = output_sort(sig).decl.semantic_key
        out_ec = ecs_by_key[out_k]
        out_elems = gen.elements[out_k]
        eop = get_effective_operation(rep, op)
        if op isa NullaryOperation
            checks += 1
            val = apply_effective_op(eop)
            any(e -> decide_equality(out_ec, val, e) == :EQUAL, out_elems) ||
                return (valid=false, minimality_verified=false,
                    reason="Missing nullary operation '$(operation_key(op))' value", checks=checks)
            continue
        end
        arg_lists = Vector{Vector{Any}}(undef, length(in_sorts))
        for i in 1:length(in_sorts)
            ik = in_sorts[i].decl.semantic_key
            arg_lists[i] = amb_mask[i] ? ecs_by_key[ik].elements : gen.elements[ik]
        end
        for tup in _cartesian_tuples(arg_lists)
            checks += 1
            val = apply_effective_op(eop, tup...)
            any(e -> decide_equality(out_ec, val, e) == :EQUAL, out_elems) ||
                return (valid=false, minimality_verified=false,
                    reason="Not closed under '$(operation_key(op))' on $(repr(tup))", checks=checks)
        end
    end

    # 5. Optional independent exhaustive minimality check for small single-sort finite carriers
    if independent_exhaustive && length(gen.spec.carriers) == 1
        c = gen.spec.carriers[1]
        ck = c.decl.semantic_key
        ec = ecs_by_key[ck]
        if ec.is_complete_enumeration && ec.elements !== nothing && length(ec.elements) <= 12
            all_e = ec.elements
            n = length(all_e)
            gen_set = gen.elements[ck]
            for mask in 0:((1 << n) - 1)
                sub = Any[all_e[i] for i in 1:n if ((mask >> (i - 1)) & 1) == 1]
                # Must contain all generators
                all(g -> any(s -> decide_equality(ec, g, s) == :EQUAL, sub), gen.generators[ck]) || continue
                # Check if closed under all active_ops
                is_closed = true
                for (op, amb_mask) in active_ops
                    eop = get_effective_operation(rep, op)
                    if op isa NullaryOperation
                        v = apply_effective_op(eop)
                        if !any(s -> decide_equality(ec, v, s) == :EQUAL, sub)
                            is_closed = false; break
                        end
                    else
                        in_sorts = input_sorts(operation_signature(op))
                        al = [amb_mask[i] ? all_e : sub for i in 1:length(in_sorts)]
                        for tup in _cartesian_tuples(al)
                            v = apply_effective_op(eop, tup...)
                            if !any(s -> decide_equality(ec, v, s) == :EQUAL, sub)
                                is_closed = false; break
                            end
                        end
                        is_closed || break
                    end
                end
                if is_closed
                    # Every closed subset containing generators must contain gen_set
                    for ge in gen_set
                        any(s -> decide_equality(ec, ge, s) == :EQUAL, sub) ||
                            return (valid=false, minimality_verified=false,
                                reason="Exhaustive check found smaller closed subset not containing $(repr(ge))", checks=checks)
                    end
                end
            end
        end
    end

    return (valid=true, minimality_verified=true,
        reason="All $(length(gen.steps)) generation steps, generator containment, no extra elements, and closure verified.",
        checks=checks)
end

# ---------------------------------------------------------------------------
# Mature Domain Interfaces Reusing Generic `generate_subalgebra`
# ---------------------------------------------------------------------------

"""
    generate_subgroup(spec, rep, carrier, generators; budget=100_000) -> GeneratedSubalgebra

Generate the subgroup `⟨S⟩` by delegating directly to generic `generate_subalgebra`.
"""
function generate_subgroup(
        spec::GenerativeTheorySpec,
        rep::EffectiveRepresentation,
        carrier::AlgebraicCarrier,
        generators::AbstractVector;
        budget::Int = 100_000)
    return generate_subalgebra(spec, rep;
        generators=Dict(carrier => collect(Any, generators)),
        include_nullary=true, allow_empty=false, budget=budget)
end

"""
    generate_subring(spec, rep, carrier, generators; unital=true, one_op=nothing, budget=100_000) -> GeneratedSubalgebra

Generate a subring (unital if `unital=true`, non-unital if `unital=false` by excluding `one_op`)
using generic `generate_subalgebra`.
"""
function generate_subring(
        spec::GenerativeTheorySpec,
        rep::EffectiveRepresentation,
        carrier::AlgebraicCarrier,
        generators::AbstractVector;
        unital::Bool = true,
        one_op::Union{Nothing, NullaryOperation} = nothing,
        budget::Int = 100_000)
    if unital || one_op === nothing
        return generate_subalgebra(spec, rep;
            generators=Dict(carrier => collect(Any, generators)),
            include_nullary=true, allow_empty=false, budget=budget)
    end
    # Non-unital subring: exclude `one_op` from active operations
    ops = Tuple{UniversalOperation, Vector{Bool}}[]
    for op in spec.operations
        operation_key(op) == operation_key(one_op) && continue
        sig = operation_signature(op)
        push!(ops, (op, falses(arity(sig)) |> collect))
    end
    return generate_subalgebra(spec, rep;
        generators=Dict(carrier => collect(Any, generators)),
        absorption_ops=ops, include_nullary=true, allow_empty=false, budget=budget)
end

"""
    generate_submodule(spec, rep, scalar_carrier, module_carrier, generators; budget=100_000) -> GeneratedSubalgebra

Generate the left `R`-submodule `span_R(S)` while holding the scalar ring carrier `R`
fixed (`fixed_sorts = Set([scalar_carrier.decl.semantic_key])`).
"""
function generate_submodule(
        spec::GenerativeTheorySpec,
        rep::EffectiveRepresentation,
        scalar_carrier::AlgebraicCarrier,
        module_carrier::AlgebraicCarrier,
        generators::AbstractVector;
        budget::Int = 100_000)
    return generate_subalgebra(spec, rep;
        generators=Dict(module_carrier => collect(Any, generators)),
        fixed_sorts=Set([scalar_carrier.decl.semantic_key]),
        include_nullary=true, allow_empty=false, budget=budget)
end

"""
    generate_ideal(spec, rep, ring_carrier, generators;
        add_op, neg_op, zero_op, mul_op, side=:two_sided, budget=100_000) -> GeneratedSubalgebra

Generate a `:left`, `:right`, or `:two_sided` ideal in a finite ring `R` by reusing
generic `generate_subalgebra` with ambient absorption masks:
- `:left`: `r * x` with `r ∈ R` (ambient), `x ∈ I`
- `:right`: `x * r` with `x ∈ I`, `r ∈ R` (ambient)
- `:two_sided`: both left and right absorption
Never unconditionally inserts `1_R` into the ideal.
"""
function generate_ideal(
        spec::GenerativeTheorySpec,
        rep::EffectiveRepresentation,
        ring_carrier::AlgebraicCarrier,
        generators::AbstractVector;
        add_op::BinaryOperation,
        neg_op::UnaryOperation,
        zero_op::NullaryOperation,
        mul_op::BinaryOperation,
        side::Symbol = :two_sided,
        budget::Int = 100_000)
    side in (:left, :right, :two_sided) ||
        throw(ArgumentError("Ideal side must be :left, :right, or :two_sided, got $(repr(side))"))

    abs_ops = Tuple{UniversalOperation, Vector{Bool}}[
        (zero_op, Bool[]),
        (add_op, Bool[false, false]),
        (neg_op, Bool[false]),
    ]
    if side == :left || side == :two_sided
        push!(abs_ops, (mul_op, Bool[true, false]))   # r * x
    end
    if side == :right || side == :two_sided
        push!(abs_ops, (mul_op, Bool[false, true]))   # x * r
    end

    gen = generate_subalgebra(spec, rep;
        generators=Dict(ring_carrier => collect(Any, generators)),
        absorption_ops=abs_ops,
        include_nullary=false,
        allow_empty=false,
        budget=budget)
    gen.metrics[:ideal_side] = side
    return gen
end
