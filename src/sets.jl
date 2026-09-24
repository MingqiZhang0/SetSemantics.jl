"""
    PredicateSet(descriptor, predicate)

A mathematical set represented by a descriptor and a membership rule. It is not
a Julia collection and intentionally provides no iteration or size interface.
"""
struct PredicateSet{D,F}
    descriptor::D
    predicate::F
end

PredicateSet(predicate; descriptor) = PredicateSet(descriptor, predicate)

"""Return membership knowledge; the fallback is `NotApplicable` for unsupported objects."""
membership(x, X) = Judgment(NotApplicable; provenance="no membership rule is defined for this object")

function membership(x, X::PredicateSet)
    return _lift_judgment(X.predicate(x); provenance="predicate for $(repr(X.descriptor))")
end

"""
    object_compatibility(a, b)

A conservative endpoint-compatibility protocol. Third-party mathematical objects
may specialize it. The default recognizes only the same Julia object; it does not
infer extensional equality.
"""
object_compatibility(a, b) = a === b ?
    Judgment(Established; provenance="same object") :
    Judgment(Unknown; provenance="no compatibility rule for these objects")

function object_compatibility(a::PredicateSet, b::PredicateSet)
    return isequal(a.descriptor, b.descriptor) ?
        Judgment(Established; provenance="matching set descriptors") :
        Judgment(Unknown; provenance="distinct descriptors have no extensional comparison rule")
end
