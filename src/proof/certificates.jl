abstract type _KernelProofNode end

_positive_reference(reference::Integer) = reference > 0 ? Int(reference) :
    throw(ArgumentError("proof node references are positive and one-based"))

struct HypothesisNode <: _KernelProofNode
    index::Int
    HypothesisNode(index::Integer) = new(_positive_reference(index))
end

struct AndIntroNode <: _KernelProofNode
    left::Int
    right::Int
    AndIntroNode(left::Integer, right::Integer) =
        new(_positive_reference(left), _positive_reference(right))
end

struct AndElimLeftNode <: _KernelProofNode
    child::Int
    AndElimLeftNode(child::Integer) = new(_positive_reference(child))
end

struct AndElimRightNode <: _KernelProofNode
    child::Int
    AndElimRightNode(child::Integer) = new(_positive_reference(child))
end

struct OrIntroLeftNode <: _KernelProofNode
    child::Int
    right::FormalFormula
    OrIntroLeftNode(child::Integer, right::FormalFormula) =
        new(_positive_reference(child), right)
end

struct OrIntroRightNode <: _KernelProofNode
    left::FormalFormula
    child::Int
    OrIntroRightNode(left::FormalFormula, child::Integer) =
        new(left, _positive_reference(child))
end

struct OrElimNode <: _KernelProofNode
    disjunction::Int
    left_case::Int
    right_case::Int
    OrElimNode(disjunction::Integer, left_case::Integer, right_case::Integer) =
        new(_positive_reference(disjunction), _positive_reference(left_case),
            _positive_reference(right_case))
end

struct ImplicationIntroNode <: _KernelProofNode
    antecedent::FormalFormula
    child::Int
    ImplicationIntroNode(antecedent::FormalFormula, child::Integer) =
        new(antecedent, _positive_reference(child))
end

struct ImplicationElimNode <: _KernelProofNode
    implication::Int
    argument::Int
    ImplicationElimNode(implication::Integer, argument::Integer) =
        new(_positive_reference(implication), _positive_reference(argument))
end

struct FalseElimNode <: _KernelProofNode
    child::Int
    target::FormalFormula
    FalseElimNode(child::Integer, target::FormalFormula) =
        new(_positive_reference(child), target)
end

struct ForAllIntroNode <: _KernelProofNode
    target::FormalFormula
    eigenvariable::ParameterTerm
    child::Int
    ForAllIntroNode(target::FormalFormula, eigenvariable::ParameterTerm,
            child::Integer) = new(target, eigenvariable, _positive_reference(child))
end

struct ForAllElimNode <: _KernelProofNode
    child::Int
    argument::FormalTerm
    ForAllElimNode(child::Integer, argument::FormalTerm) =
        new(_positive_reference(child), argument)
end

struct ExistsIntroNode <: _KernelProofNode
    target::FormalFormula
    witness::FormalTerm
    child::Int
    ExistsIntroNode(target::FormalFormula, witness::FormalTerm,
            child::Integer) = new(target, witness, _positive_reference(child))
end

struct ExistsElimNode <: _KernelProofNode
    existential::Int
    eigenvariable::ParameterTerm
    branch::Int
    ExistsElimNode(existential::Integer, eigenvariable::ParameterTerm,
            branch::Integer) = new(_positive_reference(existential), eigenvariable,
                _positive_reference(branch))
end

"""A topologically ordered proof DAG. Every edge points to an earlier node."""
struct ProofCertificate
    nodes::Tuple
    root::Int

    function ProofCertificate(nodes::Tuple, root::Integer)
        0 < length(nodes) <= 100_000 || throw(ArgumentError(
            "a proof certificate must contain between 1 and 100000 nodes"))
        1 <= root <= length(nodes) || throw(ArgumentError(
            "proof certificate root is outside the node table"))
        for (index, node) in enumerate(nodes)
            _is_builtin_kernel_node(node) || throw(ArgumentError(
                "proof certificate contains an unknown kernel node"))
            for reference in _kernel_node_references(node)
                1 <= reference < index || throw(ArgumentError(
                    "proof certificate edges must point to earlier nodes"))
            end
        end
        return new(nodes, Int(root))
    end
end

function _is_builtin_kernel_node(node)
    return node isa HypothesisNode || node isa AndIntroNode ||
        node isa AndElimLeftNode || node isa AndElimRightNode ||
        node isa OrIntroLeftNode || node isa OrIntroRightNode ||
        node isa OrElimNode || node isa ImplicationIntroNode ||
        node isa ImplicationElimNode || node isa FalseElimNode ||
        node isa ForAllIntroNode || node isa ForAllElimNode ||
        node isa ExistsIntroNode || node isa ExistsElimNode
end

function _kernel_node_references(node)
    if node isa HypothesisNode
        return ()
    elseif node isa AndIntroNode
        return (node.left, node.right)
    elseif node isa AndElimLeftNode || node isa AndElimRightNode ||
            node isa OrIntroLeftNode || node isa OrIntroRightNode ||
            node isa ImplicationIntroNode || node isa FalseElimNode ||
            node isa ForAllIntroNode || node isa ForAllElimNode ||
            node isa ExistsIntroNode
        return (node.child,)
    elseif node isa OrElimNode
        return (node.disjunction, node.left_case, node.right_case)
    elseif node isa ImplicationElimNode
        return (node.implication, node.argument)
    elseif node isa ExistsElimNode
        return (node.existential, node.branch)
    end
    return ()
end

struct _KernelResultSeal end
const _KERNEL_RESULT_SEAL = _KernelResultSeal()

"""Result of replaying a certificate in the trusted kernel."""
struct KernelCheckResult
    accepted::Bool
    conclusion::Union{Nothing,FormalFormula}
    reason::Union{Nothing,String}

    function KernelCheckResult(accepted::Bool, conclusion::Union{Nothing,FormalFormula},
            reason::Union{Nothing,String}, ::_KernelResultSeal)
        accepted == (conclusion !== nothing) || throw(ArgumentError(
            "accepted kernel results have a conclusion and rejected results do not"))
        accepted == (reason === nothing) || throw(ArgumentError(
            "only rejected kernel results have a reason"))
        return new(accepted, conclusion, reason)
    end
end

_kernel_result(conclusion::FormalFormula) =
    KernelCheckResult(true, conclusion, nothing, _KERNEL_RESULT_SEAL)
_kernel_rejection(reason::AbstractString) =
    KernelCheckResult(false, nothing, String(reason), _KERNEL_RESULT_SEAL)

proof_accepted(result::KernelCheckResult) = result.accepted
proof_conclusion(result::KernelCheckResult) = result.conclusion
proof_rejection_reason(result::KernelCheckResult) = result.reason
