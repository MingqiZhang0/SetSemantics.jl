# GEN4A-E: Finite Equivalence Classes, Finite Quotient Algebras & Finite Isomorphism.
#
# Strategy C: `FiniteEquivalenceClasses` — verifies reflexivity, symmetry,
# transitivity, and setoid-equality compatibility on a finite complete carrier,
# then partitions the carrier into exact equivalence classes.
#
# Strategy D: `FiniteQuotientAlgebra` — verifies congruence for every operation
# in `spec`, computes induced quotient operations directly from the original
# operations (checking representative independence across ALL class members),
# and optionally bridges to an ST3 `QualifiedQuotientAlgebra`.
#
# Mathematical boundary:
# Representative selection uses the explicit finite enumeration order; it does
# NOT assume general Axiom of Choice for arbitrary abstract setoids.

"""
    EquivalenceClass

An equivalence class `[rep]` of a finite carrier, storing all equivalent members
and a canonical representative chosen by the finite enumeration order.
"""
struct EquivalenceClass
    representative::Any
    members::Vector{Any}
    class_index::Int
end

Base.show(io::IO, c::EquivalenceClass) = print(io, "[$(c.representative)]")

function _decide_rel(rel_fn::Function, a, b)::Symbol
    r = rel_fn(a, b)
    if r === true || r == :EQUAL || r == :TRUE
        return :EQUAL
    elseif r === false || r == :NOT_EQUAL || r == :FALSE
        return :NOT_EQUAL
    elseif r == :UNKNOWN
        return :UNKNOWN
    else
        throw(ArgumentError("Equivalence relation must return Bool or :EQUAL/:NOT_EQUAL/:UNKNOWN, got $(repr(r))"))
    end
end

# ---------------------------------------------------------------------------
# Strategy C: Finite Equivalence Classes
# ---------------------------------------------------------------------------

function _check_equiv_classes(task::ComputationTask, rep::Union{Nothing, EffectiveRepresentation})
    rep === nothing && return (false, "Missing EffectiveRepresentation", PropertyEvidence[])
    carrier = get(task.payload, :carrier, nothing)
    rel_fn = get(task.payload, :relation, nothing)
    (carrier isa AlgebraicCarrier && rel_fn isa Function) ||
        return (false, "Payload requires :carrier::AlgebraicCarrier and :relation::Function", PropertyEvidence[])
    fin_ev = resolve_carrier_capability(task.spec, :finite_complete, carrier, rep)
    fin_ev === nothing &&
        return (false, "Carrier $(carrier.decl.semantic_key) lacks complete finite enumeration representation", PropertyEvidence[])
    eq_ev = resolve_carrier_capability(task.spec, :decidable_equality, carrier, rep)
    eq_ev === nothing &&
        return (false, "Carrier $(carrier.decl.semantic_key) lacks decidable equality representation", PropertyEvidence[])
    return (true, "Carrier has complete finite enumeration and decidable equality", PropertyEvidence[fin_ev, eq_ev])
end

function _exec_equiv_classes(task::ComputationTask, rep::EffectiveRepresentation, _evs::Vector{PropertyEvidence})
    carrier = task.payload[:carrier]::AlgebraicCarrier
    rel_fn = task.payload[:relation]::Function
    ec = get_effective_carrier(rep, carrier)
    elems = ec.elements
    n = length(elems)
    checks = 0

    # 1. Verify reflexivity
    for a in elems
        checks += 1
        d = _decide_rel(rel_fn, a, a)
        if d == :UNKNOWN
            return ComputationResult(:INCONCLUSIVE, nothing, :compute_equivalence_classes,
                "FiniteEquivalenceClasses", "Relation undecided on ($(repr(a)), $(repr(a)))",
                ComputationalEvidence(:executed, task.spec.theory))
        elseif d != :EQUAL
            return ComputationResult(:COUNTEREXAMPLE_FOUND, (property=:reflexivity, witness=a),
                :compute_equivalence_classes, "FiniteEquivalenceClasses",
                "Relation failed reflexivity on $(repr(a))",
                ComputationalEvidence(:finite_model_verified, task.spec.theory))
        end
    end

    # 2. Verify symmetry & setoid-equality compatibility
    for a in elems, b in elems
        checks += 1
        dab = _decide_rel(rel_fn, a, b)
        dba = _decide_rel(rel_fn, b, a)
        if dab == :UNKNOWN || dba == :UNKNOWN
            return ComputationResult(:INCONCLUSIVE, nothing, :compute_equivalence_classes,
                "FiniteEquivalenceClasses", "Relation undecided on ($(repr(a)), $(repr(b)))",
                ComputationalEvidence(:executed, task.spec.theory))
        end
        if dab == :EQUAL && dba != :EQUAL
            return ComputationResult(:COUNTEREXAMPLE_FOUND, (property=:symmetry, witness=(a, b)),
                :compute_equivalence_classes, "FiniteEquivalenceClasses",
                "Relation failed symmetry on ($(repr(a)), $(repr(b)))",
                ComputationalEvidence(:finite_model_verified, task.spec.theory))
        end
        if decide_equality(ec, a, b) == :EQUAL && dab != :EQUAL
            return ComputationResult(:COUNTEREXAMPLE_FOUND, (property=:eq_compatibility, witness=(a, b)),
                :compute_equivalence_classes, "FiniteEquivalenceClasses",
                "Relation incompatible with carrier setoid equality on ($(repr(a)), $(repr(b)))",
                ComputationalEvidence(:finite_model_verified, task.spec.theory))
        end
    end

    # 3. Verify transitivity
    for a in elems, b in elems, c in elems
        checks += 1
        if checks > task.budget
            return ComputationResult(:RESOURCE_LIMIT, nothing, :compute_equivalence_classes,
                "FiniteEquivalenceClasses", "Equivalence verification exceeded budget ($(task.budget))",
                ComputationalEvidence(:executed, task.spec.theory))
        end
        if _decide_rel(rel_fn, a, b) == :EQUAL && _decide_rel(rel_fn, b, c) == :EQUAL
            if _decide_rel(rel_fn, a, c) != :EQUAL
                return ComputationResult(:COUNTEREXAMPLE_FOUND, (property=:transitivity, witness=(a, b, c)),
                    :compute_equivalence_classes, "FiniteEquivalenceClasses",
                    "Relation failed transitivity on ($(repr(a)), $(repr(b)), $(repr(c)))",
                    ComputationalEvidence(:finite_model_verified, task.spec.theory))
            end
        end
    end

    # 4. Partition into equivalence classes
    classes = EquivalenceClass[]
    assigned = falses(n)
    for i in 1:n
        assigned[i] && continue
        members = Any[elems[i]]
        assigned[i] = true
        for j in (i+1):n
            if !assigned[j] && _decide_rel(rel_fn, elems[i], elems[j]) == :EQUAL
                push!(members, elems[j])
                assigned[j] = true
            end
        end
        push!(classes, EquivalenceClass(elems[i], members, length(classes) + 1))
    end

    proj_fn = function(x)
        ec.is_valid_element(x) || throw(ArgumentError("$(repr(x)) is not in $(carrier.decl.semantic_key)"))
        for cls in classes
            if _decide_rel(rel_fn, x, cls.representative) == :EQUAL
                return cls
            end
        end
        error("Internal error: element $(repr(x)) did not match any equivalence class")
    end

    ev = ComputationalEvidence(:finite_model_verified, task.spec.theory;
        limitations=[
            "Canonical representatives chosen by finite enumeration order (does not invoke general Axiom of Choice).",
            "Equivalence verified on finite carrier; not a SetSemantics KernelChecked theorem."
        ])
    return ComputationResult(:SUCCESS,
        (classes=classes, projection=proj_fn),
        :compute_equivalence_classes, "FiniteEquivalenceClasses",
        "Verified equivalence relation and partitioned $(n) elements into $(length(classes)) equivalence classes.",
        ev; metrics=Dict{Symbol, Any}(
            :carrier_size => n,
            :relation_checks => checks,
            :num_classes => length(classes)))
end

const STRATEGY_FINITE_EQUIV_CLASSES = ComputationStrategy(
    "FiniteEquivalenceClasses", :compute_equivalence_classes, 100,
    _check_equiv_classes, _exec_equiv_classes)

function compute_equivalence_classes(spec::GenerativeTheorySpec, rep::EffectiveRepresentation,
        carrier::AlgebraicCarrier, relation::Function;
        budget::Int = 1_000_000,
        registry::StrategyRegistry = default_strategy_registry())
    task = ComputationTask(:compute_equivalence_classes, spec,
        Dict{Symbol, Any}(:carrier => carrier, :relation => relation); budget=budget)
    return select_and_execute(task, rep; registry=registry)
end

# ---------------------------------------------------------------------------
# Strategy D: Finite Quotient Algebra Construction
# ---------------------------------------------------------------------------

"""
    EffectiveQuotientAlgebra

Computed finite quotient algebra with equivalence classes, projections,
and induced quotient operations verified for representative independence.
"""
struct EffectiveQuotientAlgebra
    source_spec::GenerativeTheorySpec
    quotient_carriers::Dict{String, Vector{EquivalenceClass}}
    projections::Dict{String, Function}
    quotient_operations::Dict{String, Dict{Tuple, EquivalenceClass}}
    formal_quotient::Any   # optional ST3 QualifiedQuotientAlgebra
end

function _check_finite_quotient(task::ComputationTask, rep::Union{Nothing, EffectiveRepresentation})
    rep === nothing && return (false, "Missing EffectiveRepresentation", PropertyEvidence[])
    rels = get(task.payload, :relations, nothing)
    rels isa AbstractDict ||
        return (false, "Payload requires :relations::AbstractDict mapping carrier semantic_key -> Function", PropertyEvidence[])
    evs = PropertyEvidence[]
    for c in task.spec.carriers
        fin_ev = resolve_carrier_capability(task.spec, :finite_complete, c, rep)
        fin_ev === nothing &&
            return (false, "Carrier $(c.decl.semantic_key) lacks complete finite enumeration representation", PropertyEvidence[])
        eq_ev = resolve_carrier_capability(task.spec, :decidable_equality, c, rep)
        eq_ev === nothing &&
            return (false, "Carrier $(c.decl.semantic_key) lacks decidable equality representation", PropertyEvidence[])
        push!(evs, fin_ev, eq_ev)
    end
    for op in task.spec.operations
        has_effective_operation(rep, op) ||
            return (false, "Missing effective representation for operation $(operation_key(op))", PropertyEvidence[])
    end
    return (true, "All carriers finite+decidable and all operations effective", evs)
end

function _exec_finite_quotient(task::ComputationTask, rep::EffectiveRepresentation, _evs::Vector{PropertyEvidence})
    rels = task.payload[:relations]::AbstractDict
    formal_q = get(task.payload, :formal_quotient, nothing)

    q_carriers = Dict{String, Vector{EquivalenceClass}}()
    projs = Dict{String, Function}()
    rel_map = Dict{String, Function}()
    total_rel_checks = 0

    # 1. Partition each carrier
    for c in task.spec.carriers
        ck = c.decl.semantic_key
        ec = get_effective_carrier(rep, c)
        rfn = haskey(rels, ck) ? rels[ck] : ((a, b) -> decide_equality(ec, a, b))
        rel_map[ck] = rfn
        eq_res = compute_equivalence_classes(task.spec, rep, c, rfn; budget=task.budget)
        if !is_success(eq_res)
            return ComputationResult(eq_res.status, eq_res.value, :construct_finite_quotient,
                "FiniteQuotientAlgebra",
                "Equivalence relation failed on carrier $(ck): $(eq_res.explanation)",
                eq_res.evidence)
        end
        q_carriers[ck] = eq_res.value.classes
        projs[ck] = eq_res.value.projection
        total_rel_checks += get(eq_res.metrics, :relation_checks, 0)
    end

    # 2. Verify congruence & compute induced quotient operations directly from original ops
    q_ops = Dict{String, Dict{Tuple, EquivalenceClass}}()
    quot_op_evals = 0
    for op in task.spec.operations
        ok = operation_key(op)
        eop = get_effective_operation(rep, op)
        sig = operation_signature(op)
        in_keys = [s.decl.semantic_key for s in input_sorts(sig)]
        out_key = output_sort(sig).decl.semantic_key
        out_proj = projs[out_key]

        in_class_vecs = Vector{Any}[Any[cls for cls in q_carriers[ik]] for ik in in_keys]
        q_table = Dict{Tuple, EquivalenceClass}()

        for cls_tuple in _cartesian_tuples(in_class_vecs)
            # Evaluate on canonical representatives first
            rep_args = Tuple(cls.representative for cls in cls_tuple)
            quot_op_evals += 1
            base_out = apply_effective_op(eop, rep_args...)
            base_cls = out_proj(base_out)

            # Verify congruence across ALL member combinations of the input classes!
            member_vecs = Vector{Any}[cls.members for cls in cls_tuple]
            for m_tuple in _cartesian_tuples(member_vecs)
                quot_op_evals += 1
                m_out = apply_effective_op(eop, m_tuple...)
                m_cls = out_proj(m_out)
                if m_cls.class_index != base_cls.class_index
                    ev = ComputationalEvidence(:finite_model_verified, task.spec.theory)
                    return ComputationResult(:COUNTEREXAMPLE_FOUND,
                        (operation=ok, rep_args=rep_args, alt_args=m_tuple,
                         rep_class=base_cls, alt_class=m_cls),
                        :construct_finite_quotient, "FiniteQuotientAlgebra",
                        "Congruence failed for $(ok): $(repr(rep_args)) -> $(base_cls) vs $(repr(m_tuple)) -> $(m_cls)",
                        ev)
                end
            end
            q_table[cls_tuple] = base_cls
        end
        q_ops[ok] = q_table
    end

    eqa = EffectiveQuotientAlgebra(task.spec, q_carriers, projs, q_ops, formal_q)
    ev = ComputationalEvidence(:finite_model_verified, task.spec.theory;
        dependencies=[operation_key(op) for op in task.spec.operations],
        limitations=[
            "Quotient operations computed by exhaustive representative-independence check on finite classes.",
            formal_q === nothing ?
                "Not bound to a formal ST3 QualifiedQuotientAlgebra." :
                "Associated with formal ST3 QualifiedQuotientAlgebra; finite realization is independently verified, not KernelChecked."
        ])
    return ComputationResult(:SUCCESS, eqa, :construct_finite_quotient, "FiniteQuotientAlgebra",
        "Constructed finite quotient algebra with $(length(q_ops)) congruence-verified operations.",
        ev; metrics=Dict{Symbol, Any}(
            :relation_checks => total_rel_checks,
            :quotient_op_evals => quot_op_evals,
            :class_counts => Dict(k => length(v) for (k, v) in q_carriers)))
end

const STRATEGY_FINITE_QUOTIENT = ComputationStrategy(
    "FiniteQuotientAlgebra", :construct_finite_quotient, 100,
    _check_finite_quotient, _exec_finite_quotient)

function construct_finite_quotient(spec::GenerativeTheorySpec, rep::EffectiveRepresentation,
        relations::AbstractDict;
        formal_quotient = nothing,
        budget::Int = 1_000_000,
        registry::StrategyRegistry = default_strategy_registry())
    task = ComputationTask(:construct_finite_quotient, spec,
        Dict{Symbol, Any}(:relations => relations, :formal_quotient => formal_quotient);
        budget=budget)
    return select_and_execute(task, rep; registry=registry)
end

# ---------------------------------------------------------------------------
# Finite Isomorphism Verification (e.g., Z4/(2) ≅ Z2)
# ---------------------------------------------------------------------------

"""
    verify_finite_isomorphism(eqa::EffectiveQuotientAlgebra, target_rep::EffectiveRepresentation,
        carrier_key_map::Dict{String, String}, op_key_map::Dict{String, String},
        bijection_maps::Dict{String, Function}) -> ComputationResult

Verify that `bijection_maps` define a totality-checked, injective, surjective,
operation-preserving isomorphism from `eqa` (a finite quotient algebra) to
`target_rep` (a finite `EffectiveRepresentation`).
Preserves mathematical identity distinction: isomorphic ≠ identical declaration.
"""
function verify_finite_isomorphism(
        eqa::EffectiveQuotientAlgebra,
        target_rep::EffectiveRepresentation,
        carrier_key_map::AbstractDict{String, String},
        op_key_map::AbstractDict{String, String},
        bijection_maps::AbstractDict)
    checks = 0
    # 1. Check totality, injectivity, surjectivity for each carrier
    for (src_ck, tgt_ck) in carrier_key_map
        haskey(eqa.quotient_carriers, src_ck) ||
            return ComputationResult(:INVALID_INPUT, nothing, :verify_finite_isomorphism,
                "FiniteIsomorphismVerifier", "Unknown source quotient carrier $(src_ck)",
                ComputationalEvidence(:executed, eqa.source_spec.theory))
        haskey(target_rep.carriers, tgt_ck) ||
            return ComputationResult(:INVALID_INPUT, nothing, :verify_finite_isomorphism,
                "FiniteIsomorphismVerifier", "Unknown target carrier $(tgt_ck)",
                ComputationalEvidence(:executed, target_rep.spec.theory))
        src_classes = eqa.quotient_carriers[src_ck]
        tgt_ec = target_rep.carriers[tgt_ck]
        tgt_ec.is_complete_enumeration && tgt_ec.elements !== nothing ||
            return ComputationResult(:MISSING_REPRESENTATION, nothing, :verify_finite_isomorphism,
                "FiniteIsomorphismVerifier", "Target carrier $(tgt_ck) lacks complete finite enumeration",
                ComputationalEvidence(:executed, target_rep.spec.theory))
        f = bijection_maps[src_ck]

        images = Any[]
        for cls in src_classes
            checks += 1
            y = f(cls)
            tgt_ec.is_valid_element(y) ||
                return ComputationResult(:COUNTEREXAMPLE_FOUND, (property=:totality, input=cls, output=y),
                    :verify_finite_isomorphism, "FiniteIsomorphismVerifier",
                    "Map image $(repr(y)) not in target carrier $(tgt_ck)",
                    ComputationalEvidence(:finite_model_verified, eqa.source_spec.theory))
            push!(images, y)
        end
        # Injectivity
        for i in 1:length(src_classes), j in (i+1):length(src_classes)
            checks += 1
            if decide_equality(tgt_ec, images[i], images[j]) == :EQUAL
                return ComputationResult(:COUNTEREXAMPLE_FOUND,
                    (property=:injectivity, c1=src_classes[i], c2=src_classes[j]),
                    :verify_finite_isomorphism, "FiniteIsomorphismVerifier",
                    "Map is not injective: $(src_classes[i]) and $(src_classes[j]) map to equal elements",
                    ComputationalEvidence(:finite_model_verified, eqa.source_spec.theory))
            end
        end
        # Surjectivity
        for te in tgt_ec.elements
            checks += 1
            if !any(im -> decide_equality(tgt_ec, im, te) == :EQUAL, images)
                return ComputationResult(:COUNTEREXAMPLE_FOUND,
                    (property=:surjectivity, missing_target=te),
                    :verify_finite_isomorphism, "FiniteIsomorphismVerifier",
                    "Map is not surjective: $(repr(te)) has no preimage",
                    ComputationalEvidence(:finite_model_verified, eqa.source_spec.theory))
            end
        end
    end

    # 2. Check operation preservation for every mapped operation
    for (src_ok, tgt_ok) in op_key_map
        q_table = eqa.quotient_operations[src_ok]
        tgt_eop = target_rep.operations[tgt_ok]
        src_op = first(op for op in eqa.source_spec.operations if operation_key(op) == src_ok)
        sig = operation_signature(src_op)
        in_keys = [s.decl.semantic_key for s in input_sorts(sig)]
        out_key = output_sort(sig).decl.semantic_key
        out_f = bijection_maps[out_key]

        for (cls_tuple, cls_out) in q_table
            checks += 1
            mapped_in = Tuple(bijection_maps[ik](c) for (ik, c) in zip(in_keys, cls_tuple))
            lhs = out_f(cls_out)
            rhs = apply_effective_op(tgt_eop, mapped_in...)
            if decide_equality(tgt_eop.output_carrier, lhs, rhs) != :EQUAL
                return ComputationResult(:COUNTEREXAMPLE_FOUND,
                    (property=:homomorphism, op=src_ok, input=cls_tuple, lhs=lhs, rhs=rhs),
                    :verify_finite_isomorphism, "FiniteIsomorphismVerifier",
                    "Operation $(src_ok) not preserved at $(cls_tuple): $(repr(lhs)) != $(repr(rhs))",
                    ComputationalEvidence(:finite_model_verified, eqa.source_spec.theory))
            end
        end
    end

    ev = ComputationalEvidence(:finite_model_verified, eqa.source_spec.theory;
        dependencies=collect(keys(op_key_map)),
        limitations=[
            "Finite isomorphism verified exhaustively on finite carriers.",
            "Isomorphism does NOT equate formal declaration identities of the two carriers."
        ])
    return ComputationResult(:SUCCESS, true, :verify_finite_isomorphism,
        "FiniteIsomorphismVerifier",
        "Verified finite algebraic isomorphism across $(length(carrier_key_map)) carrier(s) and $(length(op_key_map)) operation(s).",
        ev; metrics=Dict{Symbol, Any}(:checks => checks))
end
