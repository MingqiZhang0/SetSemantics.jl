"""
    PredicateSet(descriptor, predicate)

A mathematical set represented by a descriptor and a membership rule. It is not
a Julia collection and intentionally provides no iteration or size interface.
"""
struct PredicateSet{D,F}
    descriptor::D
    predicate::F
    identity_token::Base.RefValue{Nothing}

    function PredicateSet{D,F}(descriptor::D, predicate::F,
            identity_token::Base.RefValue{Nothing}) where {D,F}
        return new{D,F}(descriptor, predicate, identity_token)
    end
end

PredicateSet(descriptor, predicate) =
    PredicateSet{typeof(descriptor),typeof(predicate)}(descriptor, predicate, Ref(nothing))
PredicateSet(predicate; descriptor) = PredicateSet(descriptor, predicate)

function membership(x, X::PredicateSet)
    return _lift_judgment(X.predicate(x); provenance="predicate for $(repr(X.descriptor))")
end

"""
    object_compatibility(a, b)

A conservative endpoint-compatibility protocol. Third-party mathematical objects
may specialize it. The default recognizes the same mutable context object; it
does not infer identity from structural equality of separately constructed
immutable values or from extensional behavior.
"""
object_compatibility(a, b) = Base.ismutabletype(typeof(a)) && a === b ?
    Judgment(Affirmed; provenance="same mutable context object") :
    Judgment(Unknown; provenance="no compatibility rule for these objects")

function object_compatibility(a::PredicateSet, b::PredicateSet)
    return a.identity_token === b.identity_token ?
        Judgment(Affirmed; provenance="same predicate-set context") :
        Judgment(Unknown; provenance="separate predicate sets have no extensional comparison rule")
end
