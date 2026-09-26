# Phase E comparison of interpreted formal support against runtime
# observations. Comparison is diagnostic: agreement does not strengthen a
# theorem and conflict does not make the formal theory inconsistent.

"""The diagnostic status of a bridge comparison."""
@enum BridgeStatus::UInt8 begin
    Agreement
    Conflict
    Undetermined
    NotComparable
end

"""
    BridgeComparison

A session-local diagnostic comparing an `InterpretedFormalSupport` with a
`RuntimeObservation` of the same canonical formal proposition under the same
exact interpretation. `Agreement` means the formal and runtime judgments
share their truth-bearing outcome; it creates no stronger theorem. `Conflict`
means the runtime observation denies what the formal theory affirms (or vice
versa); it signals an incompatible interpretation assumption or provider, not
a formal inconsistency. `Undetermined` means the runtime side is not
truth-bearing. `NotComparable` means the two artifacts concern different
propositions, theories, or interpretations.
"""
struct BridgeComparison
    support::InterpretedFormalSupport
    observation::RuntimeObservation
    status::BridgeStatus
    detail::String

    function BridgeComparison(support::InterpretedFormalSupport,
            observation::RuntimeObservation, status::BridgeStatus,
            detail::String, seal::_BridgeArtifactSeal)
        _require_bridge_seal(seal)
        return new(support, observation, status, detail)
    end
end

_bridge_comparison(support, observation, status, detail) =
    BridgeComparison(support, observation, status, detail, _BRIDGE_ARTIFACT_SEAL)

"""Return the diagnostic status of a bridge comparison."""
comparison_status(comparison::BridgeComparison) = comparison.status

portability(::BridgeComparison) = SessionLocal
is_portable(::BridgeComparison) = false

"""
    compare(support, observation)

Compare interpreted formal support with a runtime observation of the same
canonical formal proposition in the same exact interpretation. Comparability
uses canonical formal structure and exact interpretation identity, never
display strings or runtime object identity. The result is diagnostic only:
`Agreement` does not promote runtime evidence to proof, and `Conflict` does
not refute the formal theorem or declare the theory inconsistent.
"""
function compare(support::InterpretedFormalSupport, observation::RuntimeObservation)
    if support.interpretation.identity !== observation.interpretation.identity ||
            theory_digest(support.theory) != theory_digest(observation.interpretation.theory)
        return _bridge_comparison(support, observation, NotComparable,
            "formal support and runtime observation belong to different theories or interpretations")
    end
    if !isequal(support.statement, observation.formula)
        return _bridge_comparison(support, observation, NotComparable,
            "formal support and runtime observation concern different propositions")
    end
    formal = support.judgment
    runtime = observation.judgment
    formal_truth = is_affirmed(formal) || is_denied(formal)
    runtime_truth = is_affirmed(runtime) || is_denied(runtime)
    if formal_truth && runtime_truth
        if formal.outcome === runtime.outcome
            return _bridge_comparison(support, observation, Agreement,
                "formal support and runtime observation agree; this is diagnostic evidence, not a stronger theorem")
        end
        return _bridge_comparison(support, observation, Conflict,
            "runtime observation disagrees with formal support; at least one interpretation assumption or provider is incompatible with the formal claim, and the formal theory is not thereby inconsistent")
    end
    return _bridge_comparison(support, observation, Undetermined,
        "the runtime observation is not truth-bearing, so no agreement or conflict can be diagnosed")
end

"""Explain a bridge comparison as deterministic structured data."""
function explain(comparison::BridgeComparison)
    return (status=comparison.status,
        detail=comparison.detail,
        formula=comparison.observation.formula,
        theory=theory_digest(comparison.support.theory),
        formal_judgment=comparison.support.judgment,
        runtime_judgment=comparison.observation.judgment,
        runtime_bindings=Tuple(binding.reference
            for binding in comparison.observation.bindings))
end
