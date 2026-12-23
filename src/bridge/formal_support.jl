# Phase E safe bridge direction: formally checked proposition status reflected
# into provenance-aware runtime-facing judgments. The reverse direction
# (runtime Judgment to formal proof) does not exist.

"""
    formal_judgment(theory, theorem)::Judgment
    formal_judgment(theory, axiom)::Judgment

Reflect the formally checked status of an admitted proposition-bearing
declaration into a `Judgment`. An admitted `Axiom` is `Affirmed` with basis
`AssumptionDependent`, because the proposition is assumed. A kernel-checked
`Theorem` is `Affirmed`; its basis is `Established` only when its transitive
provenance contains no top-level axiom and no admission assumption, and
`AssumptionDependent` otherwise. Kernel checking means the proof checked, not
that the theorem is assumption-free. Conjectures and non-proposition
declarations are rejected. This is the allowed bridge direction; no API
converts a `Judgment` back into a theorem.
"""
function formal_judgment(theory::TheorySnapshot, declaration::Theorem)
    lookup(theory, declaration_ref(declaration))
    report = explain(theory, declaration)
    basis = isempty(report.axioms) && isempty(report.admission_assumptions) ?
        Established : AssumptionDependent
    return Judgment(Affirmed; basis, provenance=
        "kernel-checked theorem $(declaration.semantic_id)")
end

function formal_judgment(theory::TheorySnapshot, declaration::Axiom)
    lookup(theory, declaration_ref(declaration))
    return Judgment(Affirmed; basis=AssumptionDependent,
        provenance="admitted axiom $(declaration.semantic_id)")
end

formal_judgment(theory::TheorySnapshot, declaration::AbstractDeclaration) =
    throw(ArgumentError(
        "formal_judgment applies only to admitted theorems and axioms, not $(typeof(declaration))"))

formal_judgment(theory::TheorySnapshot, reference::DeclarationRef) =
    formal_judgment(theory, lookup(theory, reference))

"""
    InterpretedFormalSupport

A session-local record of a formal theorem (or axiom) being read as a claim
about the runtime objects bound in one exact `RuntimeInterpretation`. It
tracks the theorem reference and statement, the pure formal judgment, the
exact theory snapshot, the interpretation, and the runtime bindings the
statement requires. Because every runtime binding is an interpretation
assumption in Phase E, the interpreted judgment is `Affirmed` with basis
`AssumptionDependent` even when the formal theorem is assumption-free.
"""
struct InterpretedFormalSupport
    reference::DeclarationRef
    statement::FormalFormula
    formal_judgment::Judgment
    judgment::Judgment
    theory::TheorySnapshot
    interpretation::RuntimeInterpretation
    bindings::Tuple{Vararg{RuntimeBinding}}
    formal_axioms::Tuple
    formal_admission_assumptions::Tuple

    function InterpretedFormalSupport(reference::DeclarationRef,
            statement::FormalFormula, formal_judgment::Judgment,
            judgment::Judgment, theory::TheorySnapshot,
            interpretation::RuntimeInterpretation,
            bindings::Tuple{Vararg{RuntimeBinding}}, formal_axioms::Tuple,
            formal_admission_assumptions::Tuple, seal::_BridgeArtifactSeal)
        _require_bridge_seal(seal)
        return new(reference, statement, formal_judgment, judgment, theory,
            interpretation, bindings, formal_axioms, formal_admission_assumptions)
    end
end

"""Return the formal declaration reference an interpreted support reads."""
formal_ref(support::InterpretedFormalSupport) = support.reference

"""Return the formal proposition an interpreted support reads."""
statement(support::InterpretedFormalSupport) = support.statement

"""Return the pure formal judgment of the underlying theorem or axiom."""
formal_judgment(support::InterpretedFormalSupport) = support.formal_judgment

"""Return the runtime-interpreted judgment, which records binding assumptions."""
judgment(support::InterpretedFormalSupport) = support.judgment

"""Return the runtime bindings the supported statement requires."""
support_bindings(support::InterpretedFormalSupport) = support.bindings

portability(::InterpretedFormalSupport) = SessionLocal
is_portable(::InterpretedFormalSupport) = false

"""
    interpret_theorem(interpretation, theorem)

Read an admitted theorem (or axiom) as a claim about the runtime objects bound
in an explicit interpretation. Every denotational formal symbol occurring in
the statement must have an appropriate runtime binding; a missing binding is a
configuration error (`MissingRuntimeBindingError`), not a mathematical
outcome. The result records the runtime binding assumptions: its judgment is
`Affirmed` with basis `AssumptionDependent`. This does not evaluate the
statement at runtime — a formally proved quantified statement stays supported
even when runtime evaluation is unavailable.
"""
function interpret_theorem(interpretation::RuntimeInterpretation,
        declaration::Union{Theorem,Axiom})
    theory = interpretation.theory
    lookup(theory, declaration_ref(declaration))
    formal = formal_judgment(theory, declaration)
    proposition = statement(declaration)
    used = RuntimeBinding[]
    for semantic_id in declaration_ids(proposition)
        _binding_for(interpretation, semantic_id, used)
    end
    report = explain(theory, declaration)
    interpreted = Judgment(Affirmed; basis=AssumptionDependent, provenance=
        "formal support for $(declaration.semantic_id) read through session-local runtime interpretation assumptions")
    return InterpretedFormalSupport(declaration_ref(declaration), proposition,
        formal, interpreted, theory, interpretation, Tuple(used),
        report.axioms, report.admission_assumptions, _BRIDGE_ARTIFACT_SEAL)
end

interpret_theorem(interpretation::RuntimeInterpretation, reference::DeclarationRef) =
    interpret_theorem(interpretation, lookup(interpretation.theory, reference))

"""Explain an interpreted formal support as deterministic structured data."""
function explain(support::InterpretedFormalSupport)
    return (theorem=support.reference,
        statement=support.statement,
        formal_judgment=support.formal_judgment,
        judgment=support.judgment,
        theory=theory_digest(support.theory),
        runtime_bindings=Tuple(binding.reference for binding in support.bindings),
        formal_axioms=support.formal_axioms,
        formal_admission_assumptions=support.formal_admission_assumptions)
end
