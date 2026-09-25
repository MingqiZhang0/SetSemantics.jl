"""An ordered local proof context `Γ` of formal propositions."""
struct ProofContext
    formulas::Tuple

    function ProofContext(formulas::Tuple=())
        all(formula -> formula isa FormalFormula, formulas) || throw(ArgumentError(
            "proof contexts contain only formal formulas"))
        length(formulas) <= 100_000 || throw(ArgumentError("proof context is too large"))
        return new(formulas)
    end
end

ProofContext(formulas::FormalFormula...) = ProofContext(formulas)

function _extend_proof_context(context::ProofContext, formulas::FormalFormula...)
    return ProofContext((context.formulas..., formulas...))
end
