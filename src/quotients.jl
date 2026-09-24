"""The quotient descriptor `carrier(equivalence) / equivalence`."""
struct QuotientSet{E}
    equivalence::E

    function QuotientSet{E}(equivalence::EquivalenceRelation) where {E}
        if E !== typeof(equivalence)
            throw(InvalidQuotientError("quotient parameter must match its equivalence descriptor"))
        end
        if !all(_acceptable_evidence, values(equivalence_evidence(equivalence)))
            throw(InvalidQuotientError("equivalence properties are not all Established or Assumed"))
        end
        return new{E}(equivalence)
    end
end

QuotientSet(E::EquivalenceRelation) = QuotientSet{typeof(E)}(E)

carrier(Q::QuotientSet) = Q.equivalence.relation.left

"""A quotient element storing a computational representative without identifying it with the class."""
struct EquivalenceClass{Q,X}
    quotient::Q
    chosen_representative::X

    function EquivalenceClass{Q,X}(quotient::Q, chosen_representative::X) where {Q,X}
        j = membership(chosen_representative, carrier(quotient))
        if !_acceptable_evidence(j)
            throw(InvalidQuotientError("representative membership in the carrier is not established or assumed: $j"))
        end
        return new{Q,X}(quotient, chosen_representative)
    end
end

EquivalenceClass(Q::QuotientSet, x) = EquivalenceClass{typeof(Q),typeof(x)}(Q, x)

representative(c::EquivalenceClass) = c.chosen_representative

function membership(c::EquivalenceClass, Q::QuotientSet)
    compatibility = object_compatibility(c.quotient, Q)
    if is_established(compatibility)
        return Judgment(Established; provenance="class has this quotient descriptor")
    elseif is_refuted(compatibility)
        return Judgment(Refuted; provenance="class belongs to a known different quotient")
    end
    return compatibility
end

"""Compare classes using their quotient relation; this is not Julia `==`."""
function same_class(a::EquivalenceClass, b::EquivalenceClass)
    compatibility = object_compatibility(a.quotient, b.quotient)
    if is_refuted(compatibility)
        return Judgment(NotApplicable; provenance="classes belong to incompatible quotients")
    elseif !_acceptable_evidence(compatibility)
        return Judgment(Unknown; provenance="quotient descriptors are not known compatible")
    end

    relation_judgment = relates(a.quotient.equivalence, representative(a), representative(b))
    properties = values(equivalence_evidence(a.quotient.equivalence))
    return _under_assumptions(relation_judgment, properties...)
end

# Software equality is representative-and-descriptor identity semantics. It is
# intentionally independent of `same_class`, while retaining lawful hashing.
Base.isequal(a::EquivalenceClass, b::EquivalenceClass) =
    a.quotient === b.quotient && isequal(a.chosen_representative, b.chosen_representative)
Base.:(==)(a::EquivalenceClass, b::EquivalenceClass) = isequal(a, b)
Base.hash(c::EquivalenceClass, h::UInt) = hash((c.quotient, c.chosen_representative), h)

"""Return the canonical projection from the carrier to its quotient."""
function quotient_map(Q::QuotientSet)
    return Map(carrier(Q), Q, x -> EquivalenceClass(Q, x))
end

# A deliberately private, controlled descent experiment. A sample can refute a
# universal descent claim, but a successful finite sample cannot prove one.
function _descent_sample(Q::QuotientSet, operation, x, x′, y, y′)
    left_equivalence = relates(Q.equivalence, x, x′)
    right_equivalence = relates(Q.equivalence, y, y′)
    premises = _conjoin_requirements(left_equivalence, right_equivalence)
    if !_acceptable_evidence(premises)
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
    elseif is_refuted(evidence)
        throw(_NonDescendingOperationError(evidence))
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
