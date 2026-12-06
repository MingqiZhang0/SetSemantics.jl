# GEN0-D: Minimal Viable Theory Mapping & Theorem Transfer (Φ : T1 → T2).
#
# Maps carriers, operations, and equational law evidence from a source `GenerativeTheorySpec`
# to a target `GenerativeTheorySpec`, translates `AlgTerm`s and `EquationalProofTrace`s,
# and re-compiles + re-checks (`SetSemantics.checked_proof`) in the target `TheorySnapshot`
# to produce a genuine `KernelChecked` `Theorem` in T2.

struct TheoryMapping
    source::GenerativeTheorySpec
    target::GenerativeTheorySpec
    carrier_map::Dict{String, AlgebraicCarrier}
    op_map::Dict{String, UniversalOperation}
    law_map::Dict{String, EquationalLaw}

    function TheoryMapping(::_AlgebraToken, source::GenerativeTheorySpec, target::GenerativeTheorySpec,
            carrier_map::Dict{String, AlgebraicCarrier},
            op_map::Dict{String, UniversalOperation},
            law_map::Dict{String, EquationalLaw})
        return new(source, target, carrier_map, op_map, law_map)
    end
end

function translate_term(mapping::TheoryMapping, t::AlgTerm)
    if t isa AlgVar
        k = t.carrier.decl.semantic_key
        haskey(mapping.carrier_map, k) ||
            throw(ArgumentError("TheoryMapping missing carrier mapping for '$(k)'"))
        return AlgVar(t.name, mapping.carrier_map[k])
    elseif t isa AlgApp
        ok = operation_key(t.op)
        haskey(mapping.op_map, ok) ||
            throw(ArgumentError("TheoryMapping missing operation mapping for '$(ok)'"))
        new_op = mapping.op_map[ok]
        new_args = Tuple(translate_term(mapping, a) for a in t.args)
        return AlgApp(new_op, new_args)
    end
    error("Unsupported AlgTerm in translate_term: $(typeof(t))")
end

"""
    theory_mapping(source, target, carrier_map, op_map, law_map) -> TheoryMapping

Construct a verified theory interpretation `Φ : source → target`.
Verifies:
1. Every mapped carrier and operation exists in `target.theory`.
2. Every mapped operation's signature matches the translated source operation signature.
3. For every mapped law `L1 => L2`, `L2` is verified in `target.theory` and its translated
   LHS, RHS, and conditions match `L2`.
"""
function theory_mapping(source::GenerativeTheorySpec, target::GenerativeTheorySpec,
        carrier_map::AbstractDict{String, AlgebraicCarrier},
        op_map::AbstractDict{String, <:UniversalOperation},
        law_map::AbstractDict{String, EquationalLaw})
    cmap = Dict{String, AlgebraicCarrier}(carrier_map)
    omap = Dict{String, UniversalOperation}(op_map)
    lmap = Dict{String, EquationalLaw}(law_map)
    for (sk, tc) in cmap
        _verify_carrier_in_theory(target.theory, tc, "TheoryMapping target carrier for $(sk)")
    end
    for op in source.operations
        ok = operation_key(op)
        haskey(omap, ok) || continue
        top = omap[ok]
        _verify_universal_op_in_theory(target.theory, top, "TheoryMapping target op for $(ok)")
        sig_s = operation_signature(op)
        sig_t = operation_signature(top)
        arity(sig_s) == arity(sig_t) ||
            throw(ArgumentError("TheoryMapping arity mismatch for operation '$(ok)'"))
        for (sc, tc) in zip(input_sorts(sig_s), input_sorts(sig_t))
            cmap[sc.decl.semantic_key].decl == tc.decl ||
                throw(ArgumentError("TheoryMapping input sort mismatch for operation '$(ok)'"))
        end
        cmap[output_sort(sig_s).decl.semantic_key].decl == output_sort(sig_t).decl ||
            throw(ArgumentError("TheoryMapping output sort mismatch for operation '$(ok)'"))
    end
    tmp = TheoryMapping(_AlgebraToken(), source, target, cmap, omap, lmap)
    for (lname, tlaw) in lmap
        _verify_evidence(target.theory, tlaw.evidence, tlaw.formula, "TheoryMapping target law '$(lname)'")
        # Find source law and verify translated formula matches
        slaws = filter(l -> l.name == lname, source.laws)
        isempty(slaws) && throw(ArgumentError("TheoryMapping references unknown source law '$(lname)'"))
        slaw = only(slaws)
        tr_lhs = translate_term(tmp, slaw.lhs)
        tr_rhs = translate_term(tmp, slaw.rhs)
        tr_conds = Pair{AlgTerm, AlgTerm}[translate_term(tmp, cl) => translate_term(tmp, cr) for (cl, cr) in slaw.conditions]
        expected_f = elaborate_conditional_term_equation(tr_conds, tr_lhs, tr_rhs)
        canonicalize(tlaw.formula) == canonicalize(expected_f) ||
            throw(ArgumentError("TheoryMapping target law '$(tlaw.name)' does not match translated source law '$(lname)'"))
    end
    return tmp
end

"""
    transfer_proof_trace(mapping::TheoryMapping, trace::EquationalProofTrace) -> EquationalProofTrace

Translate an `EquationalProofTrace` from `mapping.source` to `mapping.target`.
"""
function transfer_proof_trace(mapping::TheoryMapping, trace::EquationalProofTrace)
    trace.status === :proved || throw(ArgumentError("Cannot transfer non-proved trace"))
    tr_lhs = translate_term(mapping, trace.lhs)
    tr_rhs = translate_term(mapping, trace.rhs)
    tr_conds = Pair{AlgTerm, AlgTerm}[translate_term(mapping, cl) => translate_term(mapping, cr) for (cl, cr) in trace.conditions]
    tr_steps = ProofStep[]
    for step in trace.steps
        haskey(mapping.law_map, step.law.name) ||
            throw(ArgumentError("TheoryMapping missing target evidence for law '$(step.law.name)' used in trace"))
        tlaw = mapping.law_map[step.law.name]
        tr_subst = Dict{String, AlgTerm}(k => translate_term(mapping, v) for (k, v) in step.substitution)
        push!(tr_steps, ProofStep(
            tlaw, step.direction, copy(step.path), tr_subst,
            translate_term(mapping, step.from_term),
            translate_term(mapping, step.to_term),
            copy(step.condition_indices)
        ))
    end
    return EquationalProofTrace(
        string(theory_digest(mapping.target.theory)),
        tr_lhs, tr_rhs, tr_conds, tr_steps, :proved, Pair{AlgTerm, AlgTerm}[], trace.stats
    )
end

"""
    transfer_theorem(mapping::TheoryMapping, trace::EquationalProofTrace; key, name)
        -> (TheorySnapshot, Theorem)

Translate `trace` via `mapping`, compile it in `mapping.target.theory`, and verify via
`SetSemantics.checked_proof` to obtain a fresh `KernelChecked` `Theorem` in the target theory.
"""
function transfer_theorem(mapping::TheoryMapping, trace::EquationalProofTrace;
        key::String = "gen0.transfer.$(hash((alg_term_string(trace.lhs), alg_term_string(trace.rhs))))",
        name::String = "Transferred theorem via TheoryMapping")
    tr_trace = transfer_proof_trace(mapping, trace)
    return compile_equational_proof(mapping.target, tr_trace; key=key, name=name)
end
