"""
    PredicateSet(descriptor, predicate)

A mathematical set represented by a descriptor and a membership rule. It is not
a Julia collection and intentionally provides no iteration or size interface.
"""
mutable struct _ContextToken end

struct PredicateSet{D,F}
    descriptor::D
    predicate::F
    context_token::_ContextToken

    function PredicateSet{D,F}(descriptor::D, predicate::F) where {D,F}
        return new{D,F}(descriptor, predicate, _ContextToken())
    end
end

PredicateSet(descriptor, predicate) =
    PredicateSet{typeof(descriptor),typeof(predicate)}(descriptor, predicate)
PredicateSet(predicate; descriptor) = PredicateSet(descriptor, predicate)

function membership(x, X::PredicateSet)
    return _lift_judgment(X.predicate(x); provenance="predicate for $(repr(X.descriptor))")
end

"""
    same_context(a, b)

A mathematical judgment that two descriptors are identified as the same direct
context for operations requiring endpoint identity, without transport,
conversion, coercion, or isomorphism. Third-party providers may specialize this
protocol. The generic fallback is conservative and always returns `Unknown`.
"""
same_context(a, b) =
    Judgment(Unknown; provenance="no direct context identity rule for these objects")

function same_context(a::PredicateSet, b::PredicateSet)
    return a.context_token === b.context_token ?
        Judgment(Affirmed; provenance="same predicate-set context") :
        Judgment(Unknown; provenance="separate predicate-set contexts are not identified")
end
