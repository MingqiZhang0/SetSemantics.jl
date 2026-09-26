# Phase E runtime observations: formal propositions evaluated through runtime
# semantic providers under an explicit interpretation. An observation is
# runtime evidence; it is never a proof artifact.

"""
    RuntimeObservation

A session-local evidence artifact pairing a formal proposition with the
runtime `Judgment` produced by evaluating it through the runtime semantic
providers under one exact `RuntimeInterpretation`. It records the runtime
bindings used and the semantic operation that produced it. It is not a proof
and cannot be used as a premise, an obligation proof, or any portable
certificate, even when its formula happens to be portable.
"""
struct RuntimeObservation
    formula::FormalFormula
    judgment::Judgment
    interpretation::RuntimeInterpretation
    bindings::Tuple{Vararg{RuntimeBinding}}
    operation::Symbol

    function RuntimeObservation(formula::FormalFormula, judgment::Judgment,
            interpretation::RuntimeInterpretation,
            bindings::Tuple{Vararg{RuntimeBinding}}, operation::Symbol,
            seal::_BridgeArtifactSeal)
        _require_bridge_seal(seal)
        return new(formula, judgment, interpretation, bindings, operation)
    end
end

"""Return the formal proposition a runtime observation evaluated."""
observation_formula(observation::RuntimeObservation) = observation.formula

"""Return the runtime judgment a runtime observation recorded."""
judgment(observation::RuntimeObservation) = observation.judgment

"""Return the runtime semantic operation that produced an observation."""
observation_operation(observation::RuntimeObservation) = observation.operation

"""Return the runtime bindings an observation realized through."""
observation_bindings(observation::RuntimeObservation) = observation.bindings

portability(::RuntimeObservation) = SessionLocal
is_portable(::RuntimeObservation) = false

_UNEVALUATED_JUDGMENT = Judgment(Unknown; provenance=
    "runtime evaluation is unavailable for this formula form")

function _observe_formula(interpretation::RuntimeInterpretation,
        formula::MembershipFormula, env, bound, used)
    element = _realize(interpretation, formula.element, env, bound, used)
    set = _realize(interpretation, formula.set, env, bound, used)
    return membership(element, set), :membership
end

function _observe_formula(interpretation::RuntimeInterpretation,
        formula::SubsetFormula, env, bound, used)
    subset = _realize(interpretation, formula.subset, env, bound, used)
    ambient = _realize(interpretation, formula.ambient, env, bound, used)
    return subseteq(subset, ambient), :subseteq
end

function _observe_formula(interpretation::RuntimeInterpretation,
        formula::RelationFormula, env, bound, used)
    relation = _realize(interpretation, formula.relation, env, bound, used)
    left = _realize(interpretation, formula.left, env, bound, used)
    right = _realize(interpretation, formula.right, env, bound, used)
    return relates(relation, left, right), :relates
end

function _observe_formula(interpretation::RuntimeInterpretation,
        formula::ElementEqualityFormula, env, bound, used)
    context = _realize(interpretation, formula.context, env, bound, used)
    left = _realize(interpretation, formula.left, env, bound, used)
    right = _realize(interpretation, formula.right, env, bound, used)
    # Mathematical equality goes through the `equal_in` protocol, whose generic
    # answer is Unknown; it never falls back to Julia `==` or `isequal`.
    return equal_in(left, right, context), :equal_in
end

function _observe_formula(interpretation::RuntimeInterpretation,
        formula::AndFormula, env, bound, used)
    left_judgment, _ = _observe_formula(interpretation, formula.left, env, bound, used)
    right_judgment, _ = _observe_formula(interpretation, formula.right, env, bound, used)
    return _conjoin_requirements(left_judgment, right_judgment), :and
end

# Bounded quantifiers, disjunction, implication, and bottom have no runtime
# evaluation in Phase E: there is no finite-enumeration certificate layer and
# no existing package protocol combining their judgments. They report Unknown
# rather than iterating runtime sets or inventing a truth table.
_observe_formula(interpretation::RuntimeInterpretation, formula::FormalFormula,
    env, bound, used) = _UNEVALUATED_JUDGMENT, :unevaluated

"""
    observe(interpretation, formula; parameters=(), bound=())

Evaluate a formal proposition through the runtime semantic providers under an
explicit interpretation and return a `RuntimeObservation`. Atomic membership,
subset, relation, and contextual-equality formulas realize their terms through
the interpretation's explicit bindings and call the existing `membership`,
`subseteq`, `relates`, and `equal_in` protocols, preserving the provider's
judgment faithfully — `Unknown` stays `Unknown` and missing decision
procedures never become `Denied`. Conjunctions combine through the package's
existing requirement-conjunction model. Other formula forms are not evaluated
and record `Unknown`. Configuration problems (missing bindings, wrong theory,
wrong binding kinds) raise bridge errors rather than producing judgments, and
provider exceptions propagate.
"""
function observe(interpretation::RuntimeInterpretation, formula::FormalFormula;
        parameters=(), bound=())
    used = RuntimeBinding[]
    env = _parameter_env(parameters)
    bound_values = Tuple(bound)
    _validate_runtime_tree!(interpretation, formula, env,
        ntuple(_ -> nothing, length(bound_values)))
    result, operation = _observe_formula(interpretation, formula,
        env, bound_values, used)
    return RuntimeObservation(formula, result, interpretation,
        Tuple(used), operation, _BRIDGE_ARTIFACT_SEAL)
end

"""
    runtime_membership_formula(value, set::FormalTerm)

Build the session-local proposition `value ∈ set` where `value` is a raw Julia
runtime object wrapped in a `RuntimeConstantTerm`. The formula is
session-local and can never enter portable theorem artifacts. When the runtime
value already has an explicit object binding, prefer the formal
`DeclaredConstantTerm` so observations can be compared with formal theorem
statements.
"""
runtime_membership_formula(value, set::FormalTerm) =
    MembershipFormula(RuntimeConstantTerm(value, ObjectKind), set)

runtime_membership_formula(value, set::PowerSetTerm) =
    MembershipFormula(RuntimeConstantTerm(value, SetKind), set)

"""Explain a runtime observation as deterministic structured data."""
function explain(observation::RuntimeObservation)
    return (formula=observation.formula,
        judgment=observation.judgment,
        operation=observation.operation,
        theory=theory_digest(observation.interpretation.theory),
        runtime_bindings=Tuple(binding.reference for binding in observation.bindings))
end
