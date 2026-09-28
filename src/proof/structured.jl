"""A diagnostic produced by the untrusted structured-proof front end."""
struct StructuredProofError <: Exception
    code::Symbol
    message::String
    goal_id::Union{Nothing,Int}
end

function Base.showerror(io::IO, error::StructuredProofError)
    print(io, "structured proof error [", error.code, "]: ", error.message)
    error.goal_id === nothing || print(io, " (goal ", error.goal_id, ")")
end

_structured_error(code::Symbol, message::AbstractString, goal=nothing) =
    throw(StructuredProofError(code, String(message), goal))

"""One inspectable open goal. IDs and labels are local navigation metadata."""
struct StructuredGoal
    id::Int
    owner::Base.RefValue{Nothing}
    target::FormalFormula
    hypotheses::Tuple
    eigenvariables::Tuple
    formation_context::Tuple
    path::Tuple
end

abstract type _StructuredEntry end

struct _StructuredHypothesis <: _StructuredEntry
    name::Symbol
    token::Int
    formula::FormalFormula
    role::Symbol
end

struct _StructuredEigenvariable <: _StructuredEntry
    name::Symbol
    parameter::ParameterTerm
end

struct _StructuredDerivedFact <: _StructuredEntry
    name::Symbol
    formula::FormalFormula
    expression::Any
    captured_entries::Tuple
end

abstract type _StructuredEvidenceExpression end

struct _StructuredHypothesisEvidence <: _StructuredEvidenceExpression
    token::Int
end

struct _StructuredExternalEvidence <: _StructuredEvidenceExpression
    index::Int
end

struct _StructuredFrameEvidence <: _StructuredEvidenceExpression
    frame_id::Int
    captured_entries::Tuple
end

struct _StructuredProjectionEvidence <: _StructuredEvidenceExpression
    evidence::_StructuredEvidenceExpression
    side::Symbol
end

struct _StructuredApplicationEvidence <: _StructuredEvidenceExpression
    implication::_StructuredEvidenceExpression
    argument::_StructuredEvidenceExpression
end

struct _StructuredSpecializationEvidence <: _StructuredEvidenceExpression
    universal::_StructuredEvidenceExpression
    argument::FormalTerm
end

abstract type _StructuredProofSpec end

struct _StructuredExactSpec <: _StructuredProofSpec
    evidence::_StructuredEvidenceExpression
end

struct _StructuredAndIntroSpec <: _StructuredProofSpec
    left::Int
    right::Int
end

struct _StructuredHaveSpec <: _StructuredProofSpec
    lemma::Int
    continuation::Int
end

struct _StructuredImpIntroSpec <: _StructuredProofSpec
    antecedent::FormalFormula
    child::Int
end

struct _StructuredForAllIntroSpec <: _StructuredProofSpec
    target::FormalFormula
    eigenvariable::ParameterTerm
    child::Int
end

struct _StructuredOrIntroLeftSpec <: _StructuredProofSpec
    child::Int
    right::FormalFormula
end

struct _StructuredOrIntroRightSpec <: _StructuredProofSpec
    left::FormalFormula
    child::Int
end

struct _StructuredCasesSpec <: _StructuredProofSpec
    disjunction::_StructuredEvidenceExpression
    left_child::Int
    right_child::Int
end

struct _StructuredExistsIntroSpec <: _StructuredProofSpec
    target::FormalFormula
    witness::FormalTerm
    child::Int
end

struct _StructuredExistsCasesSpec <: _StructuredProofSpec
    existential::_StructuredEvidenceExpression
    eigenvariable::ParameterTerm
    branch::Int
end

struct _StructuredFalseElimSpec <: _StructuredProofSpec
    bottom::_StructuredEvidenceExpression
    target::FormalFormula
end

struct _StructuredFrame
    goal::StructuredGoal
    entries::Tuple
    spec::Union{Nothing,_StructuredProofSpec}
    children::Tuple
end

struct _StructuredExternal
    name::Symbol
    formula::FormalFormula
    evidence::Union{Axiom,Theorem,CheckedProofArtifact,AbstractProofPremise}
    premise_indices::Tuple
end

"""An editable, explicit proof session. It is not a formal or portable artifact."""
mutable struct StructuredProofSession
    owner::Base.RefValue{Nothing}
    theory::TheorySnapshot
    target::FormalFormula
    root_id::Int
    frames::Dict{Int,_StructuredFrame}
    focused::Union{Nothing,Int}
    next_goal_id::Int
    next_token::Int
    eigen_counter::Int
    names::Set{Symbol}
    external::Vector{_StructuredExternal}
    premises::Vector{AbstractProofPremise}
    premise_formulas::Vector{FormalFormula}
    step_count::Int
    finalized::Bool
end

struct _StructuredResultSeal end
const _STRUCTURED_RESULT_SEAL = _StructuredResultSeal()

"""A structured proof plus its ordinary kernel-checked proof artifact."""
struct StructuredProofResult
    target::FormalFormula
    artifact::CheckedProofArtifact
    premise_names::Tuple
    step_count::Int
    summary::String

    function StructuredProofResult(target::FormalFormula,
            artifact::CheckedProofArtifact, premise_names::Tuple, step_count::Int,
            summary::String, seal::_StructuredResultSeal)
        seal === _STRUCTURED_RESULT_SEAL || throw(ArgumentError(
            "invalid structured proof result seal"))
        _kernel_same_formula(target, artifact.target) || throw(ArgumentError(
            "structured result target mismatch"))
        step_count >= 0 || throw(ArgumentError("invalid structured step count"))
        return new(target, artifact, premise_names, step_count, summary)
    end
end

function _structured_name(name)
    converted = name isa Symbol ? name : name isa AbstractString ? Symbol(name) : nothing
    converted === nothing && _structured_error(:duplicate_name,
        "proof names must be symbols or strings")
    isempty(String(converted)) && _structured_error(:duplicate_name,
        "proof names may not be empty")
    return converted
end

function _structured_valid_formula(formula)
    formula isa FormalFormula || _structured_error(:invalid_evidence,
        "the target or derived proposition must be a formal formula")
    try
        is_portable(formula) || _structured_error(:invalid_evidence,
            "session-local or foreign formulas cannot be proof targets")
        semantic_digest(formula)
    catch error
        error isa StructuredProofError && rethrow()
        _structured_error(:invalid_evidence,
            "the formula is outside the supported formal language")
    end
    return formula
end

function _structured_checked_artifact(theory::TheorySnapshot,
        artifact::CheckedProofArtifact)
    artifact.checking_theory_digest == theory_digest(theory) ||
        _structured_error(:wrong_theory,
            "checked proof evidence belongs to a different TheorySnapshot")
    artifact.foundation_digest == foundation(theory).digest ||
        _structured_error(:wrong_theory,
            "checked proof evidence belongs to a different foundation")
    try
        checked = checked_proof(theory, artifact.target, artifact.premises,
            artifact.certificate; candidate=artifact.provisional_candidate)
        checked.digest == artifact.digest || _structured_error(:invalid_evidence,
            "checked proof evidence did not reproduce its proof digest")
    catch error
        error isa StructuredProofError && rethrow()
        _structured_error(:invalid_evidence,
            "checked proof evidence failed the existing kernel check")
    end
    return artifact
end

function _structured_normalize_external(theory::TheorySnapshot, evidence)
    if evidence isa Conjecture
        _structured_error(:invalid_evidence,
            "a Conjecture is not proof evidence")
    elseif evidence isa Axiom || evidence isa Theorem
        reference = declaration_ref(evidence)
        declaration = try
            lookup(theory, reference)
        catch
            _structured_error(:wrong_theory,
                "the declaration is absent from the session TheorySnapshot")
        end
        (typeof(declaration) === typeof(evidence) &&
            semantic_digest(declaration) == semantic_digest(evidence)) ||
            _structured_error(:wrong_theory,
                "the declaration does not match the session TheorySnapshot")
        evidence isa Theorem && verification_class(evidence) !== KernelChecked &&
            _structured_error(:invalid_evidence,
                "the theorem is not kernel checked")
        return evidence, statement(evidence)
    elseif evidence isa AbstractProofPremise && _builtin_proof_premise(evidence)
        formula = try
            _resolve_proof_premise(theory, evidence)
        catch
            _structured_error(:wrong_theory,
                "the explicit proof premise is not valid in the session theory")
        end
        return evidence, formula
    elseif evidence isa CheckedProofArtifact
        _structured_checked_artifact(theory, evidence)
        evidence.provisional_candidate === nothing ||
            _structured_error(:invalid_evidence,
                "a candidate-scoped proof cannot be reused as a closed external premise")
        return evidence, evidence.target
    end
    _structured_error(:invalid_evidence,
        "evidence must be an Axiom, Theorem, or CheckedProofArtifact")
end

function _structured_append_premise!(session::StructuredProofSession,
        premise::AbstractProofPremise)
    formula = try
        _resolve_proof_premise(session.theory, premise)
    catch
        _structured_error(:invalid_evidence,
            "an external proof dependency is not valid in the session theory")
    end
    push!(session.premises, premise)
    push!(session.premise_formulas, formula)
    return length(session.premises)
end

function _structured_register_external!(session::StructuredProofSession,
        name::Symbol, evidence, formula::FormalFormula)
    premise_indices = if evidence isa Axiom
        (_structured_append_premise!(session,
            TopLevelAxiomPremise(declaration_ref(evidence))),)
    elseif evidence isa Theorem
        (_structured_append_premise!(session,
            TheoremPremise(declaration_ref(evidence))),)
    elseif evidence isa AbstractProofPremise
        (_structured_append_premise!(session, evidence),)
    else
        Tuple(_structured_append_premise!(session, premise)
            for premise in evidence.premises)
    end
    push!(session.external, _StructuredExternal(name, formula, evidence,
        premise_indices))
    push!(session.names, name)
    return length(session.external)
end

function _structured_goal(session::StructuredProofSession, id::Int,
        target::FormalFormula, entries::Tuple, path::Tuple)
    hypotheses = Pair{Symbol,FormalFormula}[]
    eigenvariables = Pair{Symbol,ParameterTerm}[]
    formation = FormalFormula[formula for formula in session.premise_formulas
        if formula isa MembershipFormula]
    for entry in entries
        if entry isa _StructuredHypothesis
            push!(hypotheses, entry.name => entry.formula)
            entry.formula isa MembershipFormula && push!(formation, entry.formula)
        elseif entry isa _StructuredDerivedFact
            push!(hypotheses, entry.name => entry.formula)
        elseif entry isa _StructuredEigenvariable
            push!(eigenvariables, entry.name => entry.parameter)
        end
    end
    return StructuredGoal(id, session.owner, target, Tuple(hypotheses), Tuple(eigenvariables),
        Tuple(formation), path)
end

function begin_structured_proof(theory::TheorySnapshot, target::FormalFormula;
        premises=())
    _structured_valid_formula(target)
    named = Tuple(premises)
    seen = Set{Symbol}()
    parsed = Tuple{Symbol,Any,FormalFormula}[]
    for pair in named
        pair isa Pair || _structured_error(:invalid_evidence,
            "premises must be supplied as ordered name => evidence pairs")
        name = _structured_name(first(pair))
        name in seen && _structured_error(:duplicate_name,
            "duplicate external premise name :$(name)")
        push!(seen, name)
        evidence, formula = _structured_normalize_external(theory, last(pair))
        push!(parsed, (name, evidence, formula))
    end
    session = StructuredProofSession(Ref(nothing), theory, target, 1,
        Dict{Int,_StructuredFrame}(), nothing, 2, 1, 0, Set{Symbol}(),
        _StructuredExternal[], AbstractProofPremise[], FormalFormula[], 0, false)
    for (name, evidence, formula) in parsed
        _structured_register_external!(session, name, evidence, formula)
    end
    root_goal = _structured_goal(session, 1, target, (), (:root,))
    session.frames[1] = _StructuredFrame(root_goal, (), nothing, ())
    session.focused = 1
    return session
end

function structured_proof(f::Function, theory::TheorySnapshot,
        target::FormalFormula; premises=())
    session = begin_structured_proof(theory, target; premises)
    f(session)
    return finish_structured_proof(session)
end

function _structured_ensure_editable(session::StructuredProofSession)
    session.finalized && _structured_error(:closed_session,
        "a finalized proof session cannot be edited")
    return nothing
end

function _structured_open_ids(session::StructuredProofSession)
    result = Int[]
    function visit(id::Int)
        frame = session.frames[id]
        if frame.spec === nothing
            push!(result, id)
        else
            for child in frame.children
                visit(child)
            end
        end
        return nothing
    end
    visit(session.root_id)
    return result
end

open_goals(session::StructuredProofSession) =
    Tuple(session.frames[id].goal for id in _structured_open_ids(session))

function current_goal(session::StructuredProofSession)
    _structured_ensure_editable(session)
    ids = _structured_open_ids(session)
    isempty(ids) && _structured_error(:no_open_goal, "the proof has no open goals")
    session.focused in ids || (session.focused = first(ids))
    return session.frames[session.focused].goal
end

function focus_goal!(session::StructuredProofSession, goal_id::Integer)
    _structured_ensure_editable(session)
    id = Int(goal_id)
    id in _structured_open_ids(session) || _structured_error(:unknown_goal,
        "goal $(id) is not currently open")
    session.focused = id
    return current_goal(session)
end

function focus_goal!(session::StructuredProofSession, goal::StructuredGoal)
    goal.owner === session.owner || _structured_error(:foreign_goal,
        "a goal from another proof session cannot be focused", goal.id)
    return focus_goal!(session, goal.id)
end

function next_goal!(session::StructuredProofSession)
    _structured_ensure_editable(session)
    ids = _structured_open_ids(session)
    isempty(ids) && _structured_error(:no_open_goal, "the proof has no open goals")
    current = findfirst(==(session.focused), ids)
    session.focused = current === nothing || current == length(ids) ? first(ids) : ids[current + 1]
    return current_goal(session)
end

function _structured_current_frame(session::StructuredProofSession)
    goal = current_goal(session)
    return session.frames[goal.id]
end

function _structured_fresh_names(session::StructuredProofSession, names...)
    converted = Tuple(_structured_name(name) for name in names)
    length(unique(converted)) == length(converted) ||
        _structured_error(:duplicate_name, "new names in one step must be distinct")
    for name in converted
        name in session.names && _structured_error(:duplicate_name,
            "name :$(name) is already visible in this proof session")
    end
    return converted
end

function _structured_reserve_names!(session::StructuredProofSession, names)
    foreach(name -> push!(session.names, name), names)
    return nothing
end

function _structured_next_token!(session::StructuredProofSession)
    token = session.next_token
    session.next_token += 1
    return token
end

function _structured_fresh_eigen!(session::StructuredProofSession,
        kind::FormalKind, target::FormalFormula)
    while true
        session.eigen_counter += 1
        eigen = ParameterTerm("SetSemantics/structured/eigen/$(session.eigen_counter)",
            kind)
        budget = _KernelWorkBudget(_KERNEL_MAX_WORK)
        occupied = _kernel_contains_parameter(target, eigen, budget)
        for formula in session.premise_formulas
            occupied |= _kernel_contains_parameter(formula, eigen, budget)
        end
        for frame in values(session.frames)
            occupied |= _kernel_contains_parameter(frame.goal.target, eigen, budget)
        end
        occupied || return eigen
    end
end

function _structured_new_child!(session::StructuredProofSession,
        parent::_StructuredFrame, target::FormalFormula, entries::Tuple, path::Symbol)
    id = session.next_goal_id
    session.next_goal_id += 1
    goal = _structured_goal(session, id, target, entries,
        (parent.goal.path..., path))
    session.frames[id] = _StructuredFrame(goal, entries, nothing, ())
    return id
end

function _structured_split!(session::StructuredProofSession,
        parent::_StructuredFrame, spec::_StructuredProofSpec,
        children::Tuple)
    session.frames[parent.goal.id] = _StructuredFrame(parent.goal, parent.entries,
        spec, children)
    session.step_count += 1
    ids = _structured_open_ids(session)
    session.focused = isempty(ids) ? nothing : first(ids)
    return children
end

function _structured_close!(session::StructuredProofSession,
        frame::_StructuredFrame, spec::_StructuredProofSpec)
    session.frames[frame.goal.id] = _StructuredFrame(frame.goal, frame.entries,
        spec, ())
    session.step_count += 1
    ids = _structured_open_ids(session)
    session.focused = isempty(ids) ? nothing : first(ids)
    return session
end

function _structured_same(left::FormalFormula, right::FormalFormula)
    return _kernel_same_formula(left, right)
end

function _structured_lookup(session::StructuredProofSession,
        entries::Tuple, name)
    symbol = _structured_name(name)
    for entry in Iterators.reverse(entries)
        if entry isa _StructuredHypothesis && entry.name === symbol
            return entry.formula, _StructuredHypothesisEvidence(entry.token)
        elseif entry isa _StructuredDerivedFact && entry.name === symbol
            return entry.formula, entry.expression
        end
    end
    for (index, evidence) in Iterators.reverse(collect(enumerate(session.external)))
        if evidence.name === symbol
            return evidence.formula, _StructuredExternalEvidence(index)
        end
    end
    _structured_error(:unknown_hypothesis,
        "no visible hypothesis or evidence is named :$(symbol)",
        session.focused)
end

function _structured_resolve_evidence(session::StructuredProofSession,
        frame::_StructuredFrame, value)
    if value isa Symbol || value isa AbstractString
        return _structured_lookup(session, frame.entries, value)
    end
    evidence, formula = _structured_normalize_external(session.theory, value)
    _structured_same(formula, frame.goal.target) || _structured_error(
        :goal_target_mismatch,
        "the supplied evidence does not prove the exact current goal",
        frame.goal.id)
    name = Symbol("external_", length(session.external) + 1)
    while name in session.names
        name = Symbol(String(name), "_", length(session.external) + 1)
    end
    return formula, (:unregistered_external, name, evidence)
end

function exact!(session::StructuredProofSession, evidence_or_name)
    _structured_ensure_editable(session)
    frame = _structured_current_frame(session)
    formula, expression = _structured_resolve_evidence(session, frame,
        evidence_or_name)
    _structured_same(formula, frame.goal.target) || _structured_error(
        :goal_target_mismatch,
        "exact evidence must prove the exact current goal", frame.goal.id)
    if expression isa Tuple && length(expression) == 3 &&
            first(expression) === :unregistered_external
        _, name, evidence = expression
        index = _structured_register_external!(session, name, evidence, formula)
        expression = _StructuredExternalEvidence(index)
    end
    expression isa _StructuredEvidenceExpression || _structured_error(
        :invalid_evidence, "the supplied value is not exact proof evidence", frame.goal.id)
    return _structured_close!(session, frame, _StructuredExactSpec(expression))
end

function assumption!(session::StructuredProofSession)
    _structured_ensure_editable(session)
    frame = _structured_current_frame(session)
    for entry in Iterators.reverse(frame.entries)
        if entry isa _StructuredHypothesis &&
                _structured_same(entry.formula, frame.goal.target)
            return _structured_close!(session, frame, _StructuredExactSpec(
                _StructuredHypothesisEvidence(entry.token)))
        elseif entry isa _StructuredDerivedFact &&
                _structured_same(entry.formula, frame.goal.target)
            return _structured_close!(session, frame, _StructuredExactSpec(
                entry.expression))
        end
    end
    for index in eachindex(session.external)
        evidence = session.external[index]
        if _structured_same(evidence.formula, frame.goal.target)
            return _structured_close!(session, frame, _StructuredExactSpec(
                _StructuredExternalEvidence(index)))
        end
    end
    _structured_error(:goal_target_mismatch,
        "no visible assumption or explicit external evidence exactly matches the goal",
        frame.goal.id)
end

function _structured_require_shape(frame::_StructuredFrame, ::Type{T}) where T
    frame.goal.target isa T || _structured_error(:goal_shape_mismatch,
        "the current goal has shape $(typeof(frame.goal.target)), expected $(T)",
        frame.goal.id)
    return frame.goal.target
end

"""Prove the antecedent of an implication temporarily and continue with its consequent."""
function intro!(session::StructuredProofSession, name)
    _structured_ensure_editable(session)
    frame = _structured_current_frame(session)
    target = _structured_require_shape(frame, ImpliesFormula)
    symbol, = _structured_fresh_names(session, name)
    assumption = getfield(target, :antecedent)
    token = _structured_next_token!(session)
    entry = _StructuredHypothesis(symbol, token, assumption, :implication)
    child = _structured_new_child!(session, frame, getfield(target, :consequent),
        (frame.entries..., entry), :implication)
    _structured_reserve_names!(session, (symbol,))
    _structured_split!(session, frame, _StructuredImpIntroSpec(assumption, child),
        (child,))
    return current_goal(session)
end

"""Introduce a bounded universal variable using the kernel's membership guard."""
function fix!(session::StructuredProofSession, name)
    _structured_ensure_editable(session)
    frame = _structured_current_frame(session)
    target = _structured_require_shape(frame, ForAllInFormula)
    symbol, = _structured_fresh_names(session, name)
    kind = getfield(target, :binder_kind)
    eigen = _structured_fresh_eigen!(session, kind, target)
    membership = MembershipFormula(eigen, getfield(target, :domain))
    body = substitute_bound(getfield(target, :body), eigen)
    token = _structured_next_token!(session)
    eigen_entry = _StructuredEigenvariable(symbol, eigen)
    membership_entry = _StructuredHypothesis(symbol, token, membership,
        :eigen_membership)
    child = _structured_new_child!(session, frame, body,
        (frame.entries..., eigen_entry, membership_entry), :forall)
    _structured_reserve_names!(session, (symbol,))
    _structured_split!(session, frame,
        _StructuredForAllIntroSpec(target, eigen, child), (child,))
    return current_goal(session)
end

function and_intro!(session::StructuredProofSession)
    _structured_ensure_editable(session)
    frame = _structured_current_frame(session)
    target = _structured_require_shape(frame, AndFormula)
    left = _structured_new_child!(session, frame, getfield(target, :left),
        frame.entries, :and_left)
    right = _structured_new_child!(session, frame, getfield(target, :right),
        frame.entries, :and_right)
    _structured_split!(session, frame, _StructuredAndIntroSpec(left, right),
        (left, right))
    return current_goal(session)
end

function or_left!(session::StructuredProofSession)
    _structured_ensure_editable(session)
    frame = _structured_current_frame(session)
    target = _structured_require_shape(frame, OrFormula)
    child = _structured_new_child!(session, frame, getfield(target, :left),
        frame.entries, :or_left)
    _structured_split!(session, frame,
        _StructuredOrIntroLeftSpec(child, getfield(target, :right)), (child,))
    return current_goal(session)
end

function or_right!(session::StructuredProofSession)
    _structured_ensure_editable(session)
    frame = _structured_current_frame(session)
    target = _structured_require_shape(frame, OrFormula)
    child = _structured_new_child!(session, frame, getfield(target, :right),
        frame.entries, :or_right)
    _structured_split!(session, frame,
        _StructuredOrIntroRightSpec(getfield(target, :left), child), (child,))
    return current_goal(session)
end

function _structured_named_evidence(session, frame, name)
    formula, expression = _structured_lookup(session, frame.entries, name)
    return formula, expression
end

function and_left!(session::StructuredProofSession, evidence_name)
    _structured_ensure_editable(session)
    frame = _structured_current_frame(session)
    formula, evidence = _structured_named_evidence(session, frame, evidence_name)
    formula isa AndFormula || _structured_error(:goal_shape_mismatch,
        "the selected evidence is not a conjunction", frame.goal.id)
    _structured_same(getfield(formula, :left), frame.goal.target) ||
        _structured_error(:goal_target_mismatch,
            "the left conjunct is not the exact current goal", frame.goal.id)
    return _structured_close!(session, frame, _StructuredExactSpec(
        _StructuredProjectionEvidence(evidence, :left)))
end

function and_right!(session::StructuredProofSession, evidence_name)
    _structured_ensure_editable(session)
    frame = _structured_current_frame(session)
    formula, evidence = _structured_named_evidence(session, frame, evidence_name)
    formula isa AndFormula || _structured_error(:goal_shape_mismatch,
        "the selected evidence is not a conjunction", frame.goal.id)
    _structured_same(getfield(formula, :right), frame.goal.target) ||
        _structured_error(:goal_target_mismatch,
            "the right conjunct is not the exact current goal", frame.goal.id)
    return _structured_close!(session, frame, _StructuredExactSpec(
        _StructuredProjectionEvidence(evidence, :right)))
end

function and_elim_left!(session::StructuredProofSession, name, source_name)
    _structured_ensure_editable(session)
    frame = _structured_current_frame(session)
    symbol, = _structured_fresh_names(session, name)
    formula, evidence = _structured_named_evidence(session, frame, source_name)
    formula isa AndFormula || _structured_error(:goal_shape_mismatch,
        "the selected evidence is not a conjunction", frame.goal.id)
    entry = _StructuredDerivedFact(symbol, getfield(formula, :left),
        _StructuredProjectionEvidence(evidence, :left), frame.entries)
    entries = (frame.entries..., entry)
    session.frames[frame.goal.id] = _StructuredFrame(
        _structured_goal(session, frame.goal.id, frame.goal.target, entries,
            frame.goal.path),
        entries, frame.spec, frame.children)
    _structured_reserve_names!(session, (symbol,))
    session.step_count += 1
    return current_goal(session)
end

function and_elim_right!(session::StructuredProofSession, name, source_name)
    _structured_ensure_editable(session)
    frame = _structured_current_frame(session)
    symbol, = _structured_fresh_names(session, name)
    formula, evidence = _structured_named_evidence(session, frame, source_name)
    formula isa AndFormula || _structured_error(:goal_shape_mismatch,
        "the selected evidence is not a conjunction", frame.goal.id)
    entry = _StructuredDerivedFact(symbol, getfield(formula, :right),
        _StructuredProjectionEvidence(evidence, :right), frame.entries)
    entries = (frame.entries..., entry)
    session.frames[frame.goal.id] = _StructuredFrame(
        _structured_goal(session, frame.goal.id, frame.goal.target, entries,
            frame.goal.path),
        entries, frame.spec, frame.children)
    _structured_reserve_names!(session, (symbol,))
    session.step_count += 1
    return current_goal(session)
end

function _structured_default_name(session::StructuredProofSession, base::Symbol)
    name = base
    suffix = 1
    while name in session.names
        name = Symbol(String(base), "_", suffix)
        suffix += 1
    end
    return name
end

"""Eliminate a disjunction by proving the same goal in both named branches."""
function cases!(session::StructuredProofSession, evidence_name;
        left_name=nothing, right_name=nothing)
    _structured_ensure_editable(session)
    frame = _structured_current_frame(session)
    formula, evidence = _structured_named_evidence(session, frame, evidence_name)
    formula isa OrFormula || _structured_error(:goal_shape_mismatch,
        "the selected evidence is not a disjunction", frame.goal.id)
    left = left_name === nothing ? _structured_default_name(session, :left_case) : left_name
    right = right_name === nothing ? _structured_default_name(session, :right_case) : right_name
    names = _structured_fresh_names(session, left, right)
    left_token = _structured_next_token!(session)
    right_token = _structured_next_token!(session)
    left_entry = _StructuredHypothesis(names[1], left_token,
        getfield(formula, :left), :or_case)
    right_entry = _StructuredHypothesis(names[2], right_token,
        getfield(formula, :right), :or_case)
    left_child = _structured_new_child!(session, frame, frame.goal.target,
        (frame.entries..., left_entry), :left_case)
    right_child = _structured_new_child!(session, frame, frame.goal.target,
        (frame.entries..., right_entry), :right_case)
    _structured_reserve_names!(session, names)
    _structured_split!(session, frame,
        _StructuredCasesSpec(evidence, left_child, right_child),
        (left_child, right_child))
    return current_goal(session)
end

function apply!(session::StructuredProofSession, implication_name, argument_name)
    _structured_ensure_editable(session)
    frame = _structured_current_frame(session)
    implication, implication_evidence = _structured_named_evidence(session,
        frame, implication_name)
    argument, argument_evidence = _structured_named_evidence(session,
        frame, argument_name)
    implication isa ImpliesFormula || _structured_error(:goal_shape_mismatch,
        "the selected evidence is not an implication", frame.goal.id)
    _structured_same(getfield(implication, :antecedent), argument) ||
        _structured_error(:goal_target_mismatch,
            "the argument evidence does not prove the exact implication antecedent",
            frame.goal.id)
    _structured_same(getfield(implication, :consequent), frame.goal.target) ||
        _structured_error(:goal_target_mismatch,
            "the implication consequent is not the exact current goal", frame.goal.id)
    expression = _StructuredApplicationEvidence(implication_evidence,
        argument_evidence)
    return _structured_close!(session, frame, _StructuredExactSpec(expression))
end

function apply!(session::StructuredProofSession, name, implication_name,
        argument_name)
    _structured_ensure_editable(session)
    frame = _structured_current_frame(session)
    symbol, = _structured_fresh_names(session, name)
    implication, implication_evidence = _structured_named_evidence(session,
        frame, implication_name)
    argument, argument_evidence = _structured_named_evidence(session,
        frame, argument_name)
    implication isa ImpliesFormula || _structured_error(:goal_shape_mismatch,
        "the selected evidence is not an implication", frame.goal.id)
    _structured_same(getfield(implication, :antecedent), argument) ||
        _structured_error(:goal_target_mismatch,
            "the argument evidence does not prove the exact implication antecedent",
            frame.goal.id)
    derived = getfield(implication, :consequent)
    entry = _StructuredDerivedFact(symbol, derived,
        _StructuredApplicationEvidence(implication_evidence, argument_evidence),
        frame.entries)
    entries = (frame.entries..., entry)
    session.frames[frame.goal.id] = _StructuredFrame(
        _structured_goal(session, frame.goal.id, frame.goal.target, entries,
            frame.goal.path),
        entries, frame.spec, frame.children)
    _structured_reserve_names!(session, (symbol,))
    session.step_count += 1
    return current_goal(session)
end

function specialize!(session::StructuredProofSession, universal_name,
        argument::FormalTerm)
    _structured_ensure_editable(session)
    frame = _structured_current_frame(session)
    universal, evidence = _structured_named_evidence(session, frame,
        universal_name)
    universal isa ForAllInFormula || _structured_error(:goal_shape_mismatch,
        "the selected evidence is not a bounded universal formula", frame.goal.id)
    _kernel_kind(argument) === getfield(universal, :binder_kind) ||
        _structured_error(:invalid_specialization,
            "the specialization term has the wrong formal kind", frame.goal.id)
    _structured_has_formation(session, frame, argument,
        getfield(universal, :domain)) || _structured_error(
        :invalid_specialization,
        "the specialization term is not structurally formation-qualified in the exact quantified domain",
        frame.goal.id)
    result = substitute_bound(getfield(universal, :body), argument)
    _structured_same(result, frame.goal.target) || _structured_error(
        :goal_target_mismatch,
        "the specialized formula is not the exact current goal", frame.goal.id)
    expression = _StructuredSpecializationEvidence(evidence, argument)
    return _structured_close!(session, frame, _StructuredExactSpec(expression))
end

function specialize!(session::StructuredProofSession, name, universal_name,
        argument::FormalTerm)
    _structured_ensure_editable(session)
    frame = _structured_current_frame(session)
    symbol, = _structured_fresh_names(session, name)
    universal, evidence = _structured_named_evidence(session, frame,
        universal_name)
    universal isa ForAllInFormula || _structured_error(:goal_shape_mismatch,
        "the selected evidence is not a bounded universal formula", frame.goal.id)
    _kernel_kind(argument) === getfield(universal, :binder_kind) ||
        _structured_error(:invalid_specialization,
            "the specialization term has the wrong formal kind", frame.goal.id)
    _structured_has_formation(session, frame, argument,
        getfield(universal, :domain)) || _structured_error(
        :invalid_specialization,
        "the specialization term is not structurally formation-qualified in the exact quantified domain",
        frame.goal.id)
    result = substitute_bound(getfield(universal, :body), argument)
    entry = _StructuredDerivedFact(symbol, result,
        _StructuredSpecializationEvidence(evidence, argument), frame.entries)
    entries = (frame.entries..., entry)
    session.frames[frame.goal.id] = _StructuredFrame(
        _structured_goal(session, frame.goal.id, frame.goal.target, entries,
            frame.goal.path),
        entries, frame.spec, frame.children)
    _structured_reserve_names!(session, (symbol,))
    session.step_count += 1
    return current_goal(session)
end

function exists_intro!(session::StructuredProofSession, witness::FormalTerm)
    _structured_ensure_editable(session)
    frame = _structured_current_frame(session)
    target = _structured_require_shape(frame, ExistsInFormula)
    _kernel_kind(witness) === getfield(target, :binder_kind) ||
        _structured_error(:invalid_witness,
            "the witness has the wrong formal kind", frame.goal.id)
    _structured_has_formation(session, frame, witness,
        getfield(target, :domain)) || _structured_error(:invalid_witness,
        "the witness is not structurally formation-qualified in the exact quantified domain",
        frame.goal.id)
    body = substitute_bound(getfield(target, :body), witness)
    child = _structured_new_child!(session, frame, body, frame.entries,
        :exists_witness)
    _structured_split!(session, frame,
        _StructuredExistsIntroSpec(target, witness, child), (child,))
    return current_goal(session)
end

function exists_cases!(session::StructuredProofSession, existential_name;
        eigen_name=:witness, membership_name=:witness_member,
        body_name=:witness_body)
    _structured_ensure_editable(session)
    frame = _structured_current_frame(session)
    existential, evidence = _structured_named_evidence(session, frame,
        existential_name)
    existential isa ExistsInFormula || _structured_error(:goal_shape_mismatch,
        "the selected evidence is not a bounded existential formula", frame.goal.id)
    names = _structured_fresh_names(session, eigen_name, membership_name, body_name)
    eigen = _structured_fresh_eigen!(session,
        getfield(existential, :binder_kind), existential)
    membership = MembershipFormula(eigen, getfield(existential, :domain))
    body = substitute_bound(getfield(existential, :body), eigen)
    membership_token = _structured_next_token!(session)
    body_token = _structured_next_token!(session)
    eigen_entry = _StructuredEigenvariable(names[1], eigen)
    membership_entry = _StructuredHypothesis(names[2], membership_token,
        membership, :existential_membership)
    body_entry = _StructuredHypothesis(names[3], body_token, body,
        :existential_body)
    branch = _structured_new_child!(session, frame, frame.goal.target,
        (frame.entries..., eigen_entry, membership_entry, body_entry), :exists_case)
    _structured_reserve_names!(session, names)
    _structured_split!(session, frame, _StructuredExistsCasesSpec(evidence,
        eigen, branch), (branch,))
    return current_goal(session)
end

function exfalso!(session::StructuredProofSession, bottom_name)
    _structured_ensure_editable(session)
    frame = _structured_current_frame(session)
    bottom, evidence = _structured_named_evidence(session, frame, bottom_name)
    bottom isa BottomFormula || _structured_error(:goal_shape_mismatch,
        "the selected evidence is not Bottom", frame.goal.id)
    return _structured_close!(session, frame,
        _StructuredFalseElimSpec(evidence, frame.goal.target))
end

function _structured_context_has(session::StructuredProofSession,
        frame::_StructuredFrame, formula::FormalFormula)
    any(candidate -> _structured_same(candidate, formula),
        session.premise_formulas) && return true
    return any(entry -> entry isa _StructuredHypothesis &&
        _structured_same(entry.formula, formula), frame.entries)
end

"""Mirror the kernel's bounded-quantifier formation side condition.

Only root proof premises and actual local hypotheses are kernel context facts.
Derived structured facts are proof expressions that are inlined at finalization;
they do not mutate the kernel formation context. Term validation and structural
qualification use the same private kernel predicates as `ForAllElimNode` and
`ExistsIntroNode`, including map-application target qualification.
"""
function _structured_has_formation(session::StructuredProofSession,
        frame::_StructuredFrame, term::FormalTerm, domain::FormalTerm)
    facts = MembershipFormula[formula for formula in session.premise_formulas
        if formula isa MembershipFormula]
    for entry in frame.entries
        entry isa _StructuredHypothesis && entry.formula isa MembershipFormula &&
            push!(facts, entry.formula)
    end
    expected = MembershipFormula(term, domain)
    budget = _KernelWorkBudget(_KERNEL_MAX_WORK)
    try
        _kernel_validate_term!(term, Tuple(facts), (), 0, budget)
        if term isa MapApplicationTerm
            return _kernel_has_formation_fact(Tuple(facts), expected, budget)
        end
        return _kernel_has_fact(Tuple(facts), expected, budget)
    catch error
        error isa _KernelReject && return false
        rethrow()
    end
end

function contradiction!(session::StructuredProofSession, positive_name,
        negative_name)
    _structured_ensure_editable(session)
    frame = _structured_current_frame(session)
    positive, pos_evidence = _structured_named_evidence(session, frame, positive_name)
    negative, neg_evidence = _structured_named_evidence(session, frame, negative_name)
    negative isa ImpliesFormula &&
        _structured_same(getfield(negative, :antecedent), positive) &&
        getfield(negative, :consequent) isa BottomFormula ||
        _structured_error(:goal_target_mismatch,
            "contradiction requires P and an exact implication P → Bottom",
            frame.goal.id)
    expression = _StructuredApplicationEvidence(neg_evidence, pos_evidence)
    _structured_same(frame.goal.target, BottomFormula()) || _structured_error(
        :goal_target_mismatch, "contradiction derives Bottom; use exfalso! for another goal",
        frame.goal.id)
    return _structured_close!(session, frame, _StructuredExactSpec(expression))
end

function have!(session::StructuredProofSession, name, proposition::FormalFormula)
    _structured_ensure_editable(session)
    frame = _structured_current_frame(session)
    symbol, = _structured_fresh_names(session, name)
    _structured_valid_formula(proposition)
    lemma = _structured_new_child!(session, frame, proposition, frame.entries,
        :have_proof)
    fact = _StructuredDerivedFact(symbol, proposition,
        _StructuredFrameEvidence(lemma, frame.entries), frame.entries)
    continuation = _structured_new_child!(session, frame, frame.goal.target,
        (frame.entries..., fact), :have_continue)
    _structured_reserve_names!(session, (symbol,))
    _structured_split!(session, frame, _StructuredHaveSpec(lemma, continuation),
        (lemma, continuation))
    return current_goal(session)
end

"""Create a named conjunction of evidence without introducing a kernel rule."""
function and_elim!(session::StructuredProofSession, left_name, right_name,
        source_name)
    _structured_ensure_editable(session)
    frame = _structured_current_frame(session)
    names = _structured_fresh_names(session, left_name, right_name)
    formula, evidence = _structured_named_evidence(session, frame, source_name)
    formula isa AndFormula || _structured_error(:goal_shape_mismatch,
        "the selected evidence is not a conjunction", frame.goal.id)
    left = _StructuredDerivedFact(names[1], getfield(formula, :left),
        _StructuredProjectionEvidence(evidence, :left), frame.entries)
    right = _StructuredDerivedFact(names[2], getfield(formula, :right),
        _StructuredProjectionEvidence(evidence, :right), frame.entries)
    entries = (frame.entries..., left, right)
    session.frames[frame.goal.id] = _StructuredFrame(
        _structured_goal(session, frame.goal.id, frame.goal.target, entries,
            frame.goal.path),
        entries, frame.spec, frame.children)
    _structured_reserve_names!(session, names)
    session.step_count += 1
    return current_goal(session)
end

false_elim!(session::StructuredProofSession, bottom_name) =
    exfalso!(session, bottom_name)

function _structured_visible_context(session::StructuredProofSession,
        entries::Tuple)
    formulas = FormalFormula[session.premise_formulas...]
    for entry in entries
        entry isa _StructuredHypothesis && push!(formulas, entry.formula)
    end
    return Tuple(formulas)
end

function _structured_local_index(entries::Tuple, token::Int)
    local_index = 0
    for entry in entries
        if entry isa _StructuredHypothesis
            local_index += 1
            entry.token == token && return local_index
        end
    end
    return nothing
end

function _structured_emit!(nodes::Vector{Any}, node)
    push!(nodes, node)
    return length(nodes)
end

function _structured_compile_external!(nodes::Vector{Any},
        session::StructuredProofSession, index::Int, entries::Tuple)
    1 <= index <= length(session.external) || _structured_error(:invalid_evidence,
        "external evidence reference is outside this session")
    external = session.external[index]
    if external.evidence isa Axiom || external.evidence isa Theorem ||
            external.evidence isa AbstractProofPremise
        length(external.premise_indices) == 1 || _structured_error(:invalid_evidence,
            "invalid external declaration premise mapping")
        return _structured_emit!(nodes,
            HypothesisNode(first(external.premise_indices)))
    end
    artifact = external.evidence
    _structured_checked_artifact(session.theory, artifact)
    length(external.premise_indices) == length(artifact.premises) ||
        _structured_error(:invalid_evidence,
            "checked artifact dependency mapping is incomplete")
    mapping = Int[]
    old_premise_count = length(artifact.premises)
    ambient_local_count = count(entry -> entry isa _StructuredHypothesis, entries)
    function remap_hypothesis(old_index::Int)
        if old_index <= old_premise_count
            return external.premise_indices[old_index]
        end
        return length(session.premise_formulas) + ambient_local_count +
            (old_index - old_premise_count)
    end
    for (old_index, node) in enumerate(artifact.certificate.nodes)
        if node isa HypothesisNode
            old_premise_index = getfield(node, :index)
            push!(mapping, _structured_emit!(nodes,
                HypothesisNode(remap_hypothesis(old_premise_index))))
        else
            remap(reference) = mapping[reference]
            copied = if node isa AndIntroNode
                AndIntroNode(remap(node.left), remap(node.right))
            elseif node isa AndElimLeftNode
                AndElimLeftNode(remap(node.child))
            elseif node isa AndElimRightNode
                AndElimRightNode(remap(node.child))
            elseif node isa OrIntroLeftNode
                OrIntroLeftNode(remap(node.child), node.right)
            elseif node isa OrIntroRightNode
                OrIntroRightNode(node.left, remap(node.child))
            elseif node isa OrElimNode
                OrElimNode(remap(node.disjunction), remap(node.left_case),
                    remap(node.right_case))
            elseif node isa ImplicationIntroNode
                ImplicationIntroNode(node.antecedent, remap(node.child))
            elseif node isa ImplicationElimNode
                ImplicationElimNode(remap(node.implication), remap(node.argument))
            elseif node isa FalseElimNode
                FalseElimNode(remap(node.child), node.target)
            elseif node isa ForAllIntroNode
                ForAllIntroNode(node.target, node.eigenvariable, remap(node.child))
            elseif node isa ForAllElimNode
                ForAllElimNode(remap(node.child), node.argument)
            elseif node isa ExistsIntroNode
                ExistsIntroNode(node.target, node.witness, remap(node.child))
            elseif node isa ExistsElimNode
                ExistsElimNode(remap(node.existential), node.eigenvariable,
                    remap(node.branch))
            else
                _structured_error(:invalid_evidence,
                    "checked artifact contains an unsupported certificate node")
            end
            push!(mapping, _structured_emit!(nodes, copied))
        end
    end
    return mapping[artifact.certificate.root]
end

function _structured_compile_expression!(nodes::Vector{Any},
        session::StructuredProofSession, expression::_StructuredEvidenceExpression,
        entries::Tuple, active_facts::Set{Int})
    if expression isa _StructuredHypothesisEvidence
        local_index = _structured_local_index(entries, expression.token)
        local_index === nothing && _structured_error(:unknown_hypothesis,
            "a local hypothesis escaped its structured scope")
        return _structured_emit!(nodes,
            HypothesisNode(length(session.premise_formulas) + local_index))
    elseif expression isa _StructuredExternalEvidence
        return _structured_compile_external!(nodes, session, expression.index,
            entries)
    elseif expression isa _StructuredFrameEvidence
        expression.frame_id in active_facts && _structured_error(
            :invalid_evidence, "a local have proof contains a circular reference")
        _structured_frame_complete(session, expression.frame_id) ||
            _structured_error(:unfinished_goals,
                "a local have proposition has not been proved")
        push!(active_facts, expression.frame_id)
        root = _structured_compile_frame!(nodes, session, expression.frame_id,
            expression.captured_entries, active_facts)
        delete!(active_facts, expression.frame_id)
        return root
    elseif expression isa _StructuredProjectionEvidence
        child = _structured_compile_expression!(nodes, session,
            expression.evidence, entries, active_facts)
        return expression.side === :left ?
            _structured_emit!(nodes, AndElimLeftNode(child)) :
            _structured_emit!(nodes, AndElimRightNode(child))
    elseif expression isa _StructuredApplicationEvidence
        implication = _structured_compile_expression!(nodes, session,
            expression.implication, entries, active_facts)
        argument = _structured_compile_expression!(nodes, session,
            expression.argument, entries, active_facts)
        return _structured_emit!(nodes, ImplicationElimNode(implication, argument))
    elseif expression isa _StructuredSpecializationEvidence
        universal = _structured_compile_expression!(nodes, session,
            expression.universal, entries, active_facts)
        return _structured_emit!(nodes,
            ForAllElimNode(universal, expression.argument))
    end
    _structured_error(:invalid_evidence, "unknown structured evidence expression")
end

function _structured_frame_complete(session::StructuredProofSession, id::Int)
    frame = get(session.frames, id, nothing)
    frame === nothing && return false
    frame.spec === nothing && return false
    return all(child -> _structured_frame_complete(session, child), frame.children)
end

function _structured_compile_frame!(nodes::Vector{Any},
        session::StructuredProofSession, id::Int, entries::Tuple,
        active_facts::Set{Int})
    frame = session.frames[id]
    if frame.spec isa _StructuredHaveSpec
        _structured_frame_complete(session, frame.spec.lemma) ||
            _structured_error(:unfinished_goals,
                "the local have proof is unfinished", frame.spec.lemma)
        return _structured_compile_frame!(nodes, session,
            frame.spec.continuation,
            session.frames[frame.spec.continuation].entries, active_facts)
    end
    spec = frame.spec
    spec === nothing && _structured_error(:unfinished_goals,
        "goal $(id) has not been completed", id)
    if spec isa _StructuredExactSpec
        return _structured_compile_expression!(nodes, session, spec.evidence,
            entries, active_facts)
    elseif spec isa _StructuredAndIntroSpec
        left = _structured_compile_frame!(nodes, session, spec.left,
            session.frames[spec.left].entries, active_facts)
        right = _structured_compile_frame!(nodes, session, spec.right,
            session.frames[spec.right].entries, active_facts)
        return _structured_emit!(nodes, AndIntroNode(left, right))
    elseif spec isa _StructuredImpIntroSpec
        child = _structured_compile_frame!(nodes, session, spec.child,
            session.frames[spec.child].entries, active_facts)
        return _structured_emit!(nodes, ImplicationIntroNode(spec.antecedent,
            child))
    elseif spec isa _StructuredForAllIntroSpec
        child = _structured_compile_frame!(nodes, session, spec.child,
            session.frames[spec.child].entries, active_facts)
        return _structured_emit!(nodes, ForAllIntroNode(spec.target,
            spec.eigenvariable, child))
    elseif spec isa _StructuredOrIntroLeftSpec
        child = _structured_compile_frame!(nodes, session, spec.child,
            session.frames[spec.child].entries, active_facts)
        return _structured_emit!(nodes, OrIntroLeftNode(child, spec.right))
    elseif spec isa _StructuredOrIntroRightSpec
        child = _structured_compile_frame!(nodes, session, spec.child,
            session.frames[spec.child].entries, active_facts)
        return _structured_emit!(nodes, OrIntroRightNode(spec.left, child))
    elseif spec isa _StructuredCasesSpec
        disjunction = _structured_compile_expression!(nodes, session,
            spec.disjunction, entries, active_facts)
        left = _structured_compile_frame!(nodes, session, spec.left_child,
            session.frames[spec.left_child].entries, active_facts)
        right = _structured_compile_frame!(nodes, session, spec.right_child,
            session.frames[spec.right_child].entries, active_facts)
        return _structured_emit!(nodes, OrElimNode(disjunction, left, right))
    elseif spec isa _StructuredExistsIntroSpec
        child = _structured_compile_frame!(nodes, session, spec.child,
            session.frames[spec.child].entries, active_facts)
        return _structured_emit!(nodes, ExistsIntroNode(spec.target,
            spec.witness, child))
    elseif spec isa _StructuredExistsCasesSpec
        existential = _structured_compile_expression!(nodes, session,
            spec.existential, entries, active_facts)
        branch = _structured_compile_frame!(nodes, session, spec.branch,
            session.frames[spec.branch].entries, active_facts)
        return _structured_emit!(nodes, ExistsElimNode(existential,
            spec.eigenvariable, branch))
    elseif spec isa _StructuredFalseElimSpec
        bottom = _structured_compile_expression!(nodes, session, spec.bottom,
            entries, active_facts)
        return _structured_emit!(nodes, FalseElimNode(bottom, spec.target))
    end
    _structured_error(:unsupported_operation, "unknown structured proof step", id)
end

function finish_structured_proof(session::StructuredProofSession)
    _structured_ensure_editable(session)
    open = _structured_open_ids(session)
    isempty(open) || _structured_error(:unfinished_goals,
        "cannot finalize while goals remain open: " * join(open, ", "))
    _structured_frame_complete(session, session.root_id) || _structured_error(
        :unfinished_goals, "the structured proof tree is incomplete")
    nodes = Any[]
    root = _structured_compile_frame!(nodes, session, session.root_id, (), Set{Int}())
    certificate = try
        ProofCertificate(Tuple(nodes), root)
    catch
        _structured_error(:kernel_rejected,
            "the structured elaborator generated a malformed certificate")
    end
    artifact = try
        checked_proof(session.theory, session.target, Tuple(session.premises),
            certificate)
    catch
        _structured_error(:kernel_rejected,
            "the existing proof kernel rejected the elaborated certificate")
    end
    _structured_same(artifact.target, session.target) || _structured_error(
        :kernel_rejected, "the checked artifact has a different target")
    session.finalized = true
    session.focused = nothing
    summary = "Kernel-checked structured proof of " *
        _structured_render_formula(session, session.target) * "; " *
        "$(session.step_count) structured steps, " *
        "$(length(artifact.premises)) exact premise dependencies."
    return StructuredProofResult(session.target, artifact,
        Tuple(external.name for external in session.external), session.step_count,
        summary, _STRUCTURED_RESULT_SEAL)
end

function declare_structured_theorem(session::StructuredProofSession,
        key::AbstractString, name::AbstractString)
    result = finish_structured_proof(session)
    theory, theorem = try
        declare_theorem(session.theory, key, name, result.target, result.artifact)
    catch
        _structured_error(:kernel_rejected,
            "the existing theorem declaration API rejected the checked proof")
    end
    return theory, theorem, result
end

function _structured_render_term(session::StructuredProofSession, term::FormalTerm,
        binders::Tuple=())
    if term isa BoundVariableTerm
        index = getfield(term, :index)
        return index < length(binders) ? String(binders[end-index]) : "#$(index)"
    elseif term isa ParameterTerm
        for frame in values(session.frames), entry in frame.entries
            if entry isa _StructuredEigenvariable &&
                    _kernel_same_term(entry.parameter, term)
                return String(entry.name)
            end
        end
        return "ξ"
    elseif term isa DeclaredConstantTerm
        try
            return display_name(lookup(session.theory, getfield(term, :semantic_id)))
        catch
            return getfield(term, :semantic_id)
        end
    elseif term isa RuntimeConstantTerm
        return "<runtime>"
    elseif term isa FormalMapSymbol || term isa FormalRelationSymbol
        id = getfield(term, :semantic_id)
        try
            return display_name(lookup(session.theory, id))
        catch
            return id
        end
    elseif term isa ProductSetTerm
        return "$( _structured_render_term(session, getfield(term, :left_set), binders) ) × $( _structured_render_term(session, getfield(term, :right_set), binders) )"
    elseif term isa IdentityMapTerm
        return "id($( _structured_render_term(session, getfield(term, :carrier), binders) ))"
    elseif term isa CompositeMapTerm
        return "$( _structured_render_term(session, getfield(term, :after), binders) ) ∘ $( _structured_render_term(session, getfield(term, :before), binders) )"
    elseif term isa IdentityRelationTerm
        return "Δ($( _structured_render_term(session, getfield(term, :carrier), binders) ))"
    elseif term isa ConverseRelationTerm
        return "$( _structured_render_term(session, getfield(term, :relation), binders) )⁻¹"
    elseif term isa CompositeRelationTerm
        return "$( _structured_render_term(session, getfield(term, :after), binders) ) ⋅ $( _structured_render_term(session, getfield(term, :before), binders) )"
    elseif term isa MapApplicationTerm
        return "$( _structured_render_term(session, getfield(term, :map), binders) )($( _structured_render_term(session, getfield(term, :argument), binders) ))"
    elseif term isa PairTerm
        return "($( _structured_render_term(session, getfield(term, :first), binders) ), $( _structured_render_term(session, getfield(term, :second), binders) ))"
    end
    return string(nameof(typeof(term)))
end

function _structured_render_formula(session::StructuredProofSession,
        formula::FormalFormula, binders::Tuple=())
    if formula isa BottomFormula
        return "⊥"
    elseif formula isa MembershipFormula
        return "$( _structured_render_term(session, getfield(formula, :element), binders) ) ∈ $( _structured_render_term(session, getfield(formula, :set), binders) )"
    elseif formula isa SubsetFormula
        return "$( _structured_render_term(session, getfield(formula, :subset), binders) ) ⊆ $( _structured_render_term(session, getfield(formula, :ambient), binders) )"
    elseif formula isa ElementEqualityFormula
        return "$( _structured_render_term(session, getfield(formula, :left), binders) ) = $( _structured_render_term(session, getfield(formula, :right), binders) )"
    elseif formula isa RelationFormula
        return "$( _structured_render_term(session, getfield(formula, :relation), binders) )($( _structured_render_term(session, getfield(formula, :left), binders) ), $( _structured_render_term(session, getfield(formula, :right), binders) ))"
    elseif formula isa AndFormula
        return "($( _structured_render_formula(session, getfield(formula, :left), binders) ) ∧ $( _structured_render_formula(session, getfield(formula, :right), binders) ))"
    elseif formula isa OrFormula
        return "($( _structured_render_formula(session, getfield(formula, :left), binders) ) ∨ $( _structured_render_formula(session, getfield(formula, :right), binders) ))"
    elseif formula isa ImpliesFormula
        return "($( _structured_render_formula(session, getfield(formula, :antecedent), binders) ) → $( _structured_render_formula(session, getfield(formula, :consequent), binders) ))"
    elseif formula isa ForAllInFormula || formula isa ExistsInFormula
        name = Symbol("x", length(binders) + 1)
        quantifier = formula isa ForAllInFormula ? "∀" : "∃"
        body = _structured_render_formula(session, getfield(formula, :body),
            (binders..., name))
        return "$(quantifier)$(name) ∈ $( _structured_render_term(session, getfield(formula, :domain), binders) ), $(body)"
    end
    return string(nameof(typeof(formula)))
end

function render_goal(session::StructuredProofSession, goal::StructuredGoal=current_goal(session))
    lines = ["Goal $(goal.id): $(_structured_render_formula(session, goal.target))"]
    isempty(goal.eigenvariables) || push!(lines,
        "Eigenvariables: " * join(("$(name) : $(_structured_render_term(session, parameter))"
            for (name, parameter) in goal.eigenvariables), ", "))
    isempty(goal.hypotheses) || append!(lines,
        ["  :$(name) : $(_structured_render_formula(session, formula))"
            for (name, formula) in goal.hypotheses])
    isempty(goal.formation_context) || push!(lines,
        "Formation facts: " * join((_structured_render_formula(session, formula)
            for formula in goal.formation_context), "; "))
    return join(lines, "\n")
end

function render_context(session::StructuredProofSession,
        goal::StructuredGoal=current_goal(session))
    lines = String["Theory: $(theory_digest(session.theory).hex)"]
    for external in session.external
        push!(lines, "  :$(external.name) : $(_structured_render_formula(session, external.formula))")
    end
    for (name, formula) in goal.hypotheses
        push!(lines, "  :$(name) : $(_structured_render_formula(session, formula))")
    end
    for (name, parameter) in goal.eigenvariables
        push!(lines, "  eigen $(name) : $(_structured_render_term(session, parameter))")
    end
    return join(lines, "\n")
end

function render_proof_state(session::StructuredProofSession)
    session.finalized && return "Proof finalized."
    ids = _structured_open_ids(session)
    isempty(ids) && return "No open goals."
    return join(("$(id == session.focused ? "▶ " : "  ")" *
        replace(render_goal(session, session.frames[id].goal), "\n" => "\n  ")
        for id in ids), "\n")
end

function proof_summary(result::StructuredProofResult)
    return result.summary
end
