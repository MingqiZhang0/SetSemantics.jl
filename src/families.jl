"""A rule-valued family indexed by a mathematical context, without collection semantics."""
struct IndexedFamily{I,F,D}
    indices::I
    rule::F
    descriptor::D
    context_token::_ContextToken

    function IndexedFamily{I,F,D}(indices::I, rule::F,
            descriptor::D) where {I,F,D}
        return new{I,F,D}(indices, rule, descriptor, _ContextToken())
    end
end

IndexedFamily(indices, rule; descriptor=nothing) =
    IndexedFamily{typeof(indices),typeof(rule),typeof(descriptor)}(
        indices, rule, descriptor)

index_set(family::IndexedFamily) = family.indices

same_context(a::IndexedFamily, b::IndexedFamily) =
    a.context_token === b.context_token ?
        Judgment(Affirmed; provenance="same indexed-family context") :
        Judgment(Unknown; provenance="separate indexed-family contexts are not identified")

"""Evaluate a family rule after establishing membership in its index context."""
function family_value(family::IndexedFamily, index)
    indices = index_set(family)
    j = _lift_judgment(membership(index, indices))
    if is_denied(j)
        throw(OutsideIndexSetError(index, indices, j))
    elseif is_unknown(j)
        throw(IndexMembershipUnknownError(index, indices, j))
    elseif is_not_applicable(j)
        throw(IndexMembershipNotApplicableError(index, indices, j))
    end
    return family.rule(index)
end
