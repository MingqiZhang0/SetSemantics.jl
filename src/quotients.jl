"""The quotient descriptor `carrier(equivalence) / equivalence`."""
struct QuotientSet{E}
    equivalence::E
    context_token::_ContextToken

    function QuotientSet{E}(equivalence::E) where {E}
        validity = equivalence_validity(equivalence)
        if !_acceptable_evidence(validity)
            throw(InvalidQuotientError("equivalence validity is not affirmed Established or AssumptionDependent: $validity"))
        end
        return new{E}(equivalence, _ContextToken())
    end
end

QuotientSet(E::EquivalenceRelation) = QuotientSet{typeof(E)}(E)

equivalence_relation(Q::QuotientSet) = Q.equivalence
carrier(Q::QuotientSet) = left_endpoint(equivalence_relation(Q))

same_context(a::QuotientSet, b::QuotientSet) =
    a.context_token === b.context_token ?
        Judgment(Affirmed; provenance="same quotient context") :
        Judgment(Unknown; provenance="separate quotient contexts are not identified")

# The quotient carrier is defined as the left endpoint of its equivalence
# relation. Endorelation identity is already included in equivalence_validity.
quotient_validity(Q::QuotientSet) = equivalence_validity(equivalence_relation(Q))

"""A quotient element stores a computational representative, not the class identity."""
struct EquivalenceClass{Q<:QuotientSet,X}
    quotient::Q
    chosen_representative::X
    representative_evidence::Judgment

    function EquivalenceClass{Q,X}(quotient::Q, chosen_representative::X) where {Q<:QuotientSet,X}
        j = membership(chosen_representative, carrier(quotient))
        if !_acceptable_evidence(j)
            throw(InvalidQuotientError("representative membership in the carrier is not affirmed Established or AssumptionDependent: $j"))
        end
        return new{Q,X}(quotient, chosen_representative, j)
    end
end

EquivalenceClass(Q::QuotientSet, x) = EquivalenceClass{typeof(Q),typeof(x)}(Q, x)

quotient(c::EquivalenceClass) = c.quotient
representative(c::EquivalenceClass) = c.chosen_representative

function membership(c::EquivalenceClass, Q::QuotientSet)
    class_quotient = quotient(c)
    context = same_context(class_quotient, Q)
    if _acceptable_evidence(context)
        validity = _conjoin_requirements(
            _conjoin_requirements(c.representative_evidence, quotient_validity(class_quotient)),
            quotient_validity(Q))
        return _under_assumptions(
            Judgment(Affirmed; provenance="class belongs to its quotient context"),
            context, validity)
    elseif is_denied(context)
        return Judgment(Denied; basis=evidence_basis(context),
            provenance="class has a known different quotient context")
    end
    return context
end

"""Compare classes using their quotient relation; this is not Julia `==`."""
function same_class(a::EquivalenceClass, b::EquivalenceClass)
    a_quotient = quotient(a)
    b_quotient = quotient(b)
    context = same_context(a_quotient, b_quotient)
    if is_denied(context)
        return Judgment(NotApplicable; provenance="classes belong to incompatible quotients")
    elseif !_acceptable_evidence(context)
        return Judgment(Unknown; provenance="quotient contexts are not known compatible")
    end

    relation_judgment = relates(equivalence_relation(a_quotient),
        representative(a), representative(b))
    validity = _conjoin_requirements(quotient_validity(a_quotient), quotient_validity(b_quotient))
    return _under_assumptions(relation_judgment, context, validity)
end

# Software equality uses the nominal quotient token and representative value.
# Mathematical class equivalence remains the separate `same_class` judgment.
Base.isequal(a::EquivalenceClass, b::EquivalenceClass) =
    a.quotient.context_token === b.quotient.context_token &&
        isequal(a.chosen_representative, b.chosen_representative)
Base.:(==)(a::EquivalenceClass, b::EquivalenceClass) = isequal(a, b)
Base.hash(c::EquivalenceClass, h::UInt) =
    hash((c.quotient.context_token, c.chosen_representative), h)

"""Return the canonical projection from the carrier to its quotient."""
function quotient_map(Q::QuotientSet)
    return Map(carrier(Q), Q, x -> EquivalenceClass(Q, x))
end

# A private sample checks an implication on supplied inputs. A false premise is
# vacuous and cannot refute the universal descent property.
function _descent_sample(Q::QuotientSet, operation, x, x′, y, y′)
    relation = equivalence_relation(Q)
    left_equivalence = relates(relation, x, x′)
    right_equivalence = relates(relation, y, y′)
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

    function _DescendedBinaryOperation(quotient::Q, operation::F,
            evidence::Judgment) where {Q,F}
        if !_acceptable_evidence(evidence)
            throw(ArgumentError("a descended operation needs affirmed Established or AssumptionDependent evidence"))
        end
        return new{Q,F}(quotient, operation, evidence)
    end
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
    if !_acceptable_evidence(same_context(quotient(a), op.quotient)) ||
            !_acceptable_evidence(same_context(quotient(b), op.quotient))
        throw(InvalidQuotientError("descended operation arguments must belong to its quotient descriptor"))
    end
    result = op.operation(representative(a), representative(b))
    return EquivalenceClass(op.quotient, result)
end
