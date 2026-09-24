"""The quotient descriptor `carrier(equivalence) / equivalence`."""
struct QuotientSet{E}
    equivalence::E
    identity_token::Base.RefValue{Nothing}

    function QuotientSet{E}(equivalence::E, identity_token::Base.RefValue{Nothing}) where {E}
        if !all(_acceptable_evidence, values(equivalence_evidence(equivalence)))
            throw(InvalidQuotientError("equivalence properties are not all affirmed Established or AssumptionDependent"))
        end
        return new{E}(equivalence, identity_token)
    end
end

QuotientSet(E::EquivalenceRelation) = QuotientSet{typeof(E)}(E, Ref(nothing))

carrier(Q::QuotientSet) = left_endpoint(Q.equivalence)
object_compatibility(a::QuotientSet, b::QuotientSet) =
    a.identity_token === b.identity_token ?
        Judgment(Affirmed; provenance="same quotient context") :
        Judgment(Unknown; provenance="separate quotient contexts are not identified")

"""A quotient element stores a computational representative, not the class identity."""
struct EquivalenceClass{Q,X}
    quotient::Q
    chosen_representative::X

    function EquivalenceClass{Q,X}(quotient::Q, chosen_representative::X) where {Q,X}
        j = membership(chosen_representative, carrier(quotient))
        if !_acceptable_evidence(j)
            throw(InvalidQuotientError("representative membership in the carrier is not affirmed Established or AssumptionDependent: $j"))
        end
        return new{Q,X}(quotient, chosen_representative)
    end
end

EquivalenceClass(Q::QuotientSet, x) = EquivalenceClass{typeof(Q),typeof(x)}(Q, x)

representative(c::EquivalenceClass) = c.chosen_representative

function membership(c::EquivalenceClass, Q::QuotientSet)
    compatibility = object_compatibility(c.quotient, Q)
    if _acceptable_evidence(compatibility)
        return Judgment(Affirmed; basis=evidence_basis(compatibility),
            provenance="class has this quotient context")
    elseif is_denied(compatibility)
        return Judgment(Denied; basis=evidence_basis(compatibility),
            provenance="class has a known different quotient context")
    end
    return compatibility
end

"""Compare classes using their quotient relation; this is not Julia `==`."""
function same_class(a::EquivalenceClass, b::EquivalenceClass)
    compatibility = object_compatibility(a.quotient, b.quotient)
    if is_denied(compatibility)
        return Judgment(NotApplicable; provenance="classes belong to incompatible quotients")
    elseif !_acceptable_evidence(compatibility)
        return Judgment(Unknown; provenance="quotient contexts are not known compatible")
    end

    relation_judgment = relates(a.quotient.equivalence,
        representative(a), representative(b))
    return _under_assumptions(relation_judgment, compatibility)
end

# Software equality is representative-and-descriptor identity semantics. It is
# independent of `same_class`, while retaining lawful hashing.
Base.isequal(a::EquivalenceClass, b::EquivalenceClass) =
    a.quotient === b.quotient && isequal(a.chosen_representative, b.chosen_representative)
Base.:(==)(a::EquivalenceClass, b::EquivalenceClass) = isequal(a, b)
Base.hash(c::EquivalenceClass, h::UInt) = hash((c.quotient, c.chosen_representative), h)

"""Return the canonical projection from the carrier to its quotient."""
function quotient_map(Q::QuotientSet)
    return Map(carrier(Q), Q, x -> EquivalenceClass(Q, x))
end

# A private sample checks an implication on supplied inputs. A false premise is
# vacuous and cannot refute the universal descent property.
function _descent_sample(Q::QuotientSet, operation, x, x′, y, y′)
    left_equivalence = relates(Q.equivalence, x, x′)
    right_equivalence = relates(Q.equivalence, y, y′)
    premises = _conjoin_requirements(left_equivalence, right_equivalence)
    if is_denied(premises)
        return Judgment(NotApplicable; provenance="sample does not satisfy the descent premise")
    elseif is_not_applicable(premises)
        return premises
    elseif is_unknown(premises)
        return premises
    end
    out1 = EquivalenceClass(Q, operation(x, y))
    out2 = EquivalenceClass(Q, operation(x′, y′))
    return _under_assumptions(same_class(out1, out2), premises)
end

struct _DescendedBinaryOperation{Q,F}
    quotient::Q
    operation::F
    evidence::Judgment
end

function _descend_binary(Q::QuotientSet, operation, evidence::Judgment)
    if is_unknown(evidence) || is_not_applicable(evidence)
        throw(_DescentUnknownError(evidence))
    elseif is_denied(evidence)
        throw(_NonDescendingOperationError(evidence))
    elseif !_acceptable_evidence(evidence)
        throw(_DescentUnknownError(evidence))
    end
    return _DescendedBinaryOperation(Q, operation, evidence)
end

function _apply_descended(op::_DescendedBinaryOperation, a::EquivalenceClass, b::EquivalenceClass)
    if a.quotient !== op.quotient || b.quotient !== op.quotient
        throw(InvalidQuotientError("descended operation arguments must belong to its quotient descriptor"))
    end
    result = op.operation(representative(a), representative(b))
    return EquivalenceClass(op.quotient, result)
end
