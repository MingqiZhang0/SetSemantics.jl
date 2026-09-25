"""The false proposition used to define negation as implication to bottom."""
struct BottomFormula <: FormalFormula end

"""Atomic formal membership proposition `element ∈ set`."""
struct MembershipFormula <: FormalFormula
    element::FormalTerm
    set::FormalTerm

    function MembershipFormula(element::FormalTerm, set::FormalTerm)
        _require_object_term(element, "membership element")
        _require_kind(set, SetKind, "membership set")
        return new(element, set)
    end
end

"""Atomic formal inclusion proposition `subset ⊆ ambient`."""
struct SubsetFormula <: FormalFormula
    subset::FormalTerm
    ambient::FormalTerm

    function SubsetFormula(subset::FormalTerm, ambient::FormalTerm)
        _require_kind(subset, SetKind, "subset")
        _require_kind(ambient, SetKind, "ambient set")
        return new(subset, ambient)
    end
end

"""Contextual element-equivalence proposition `left =_context right`."""
struct _QualifiedAtomSeal end
const _QUALIFIED_ATOM_SEAL = _QualifiedAtomSeal()

struct ElementEqualityFormula <: FormalFormula
    context::FormalTerm
    left::FormalTerm
    right::FormalTerm
    left_qualification::MembershipFormula
    right_qualification::MembershipFormula

    function ElementEqualityFormula(context::FormalTerm, left::FormalTerm, right::FormalTerm,
            left_qualification::MembershipFormula,
            right_qualification::MembershipFormula, ::_QualifiedAtomSeal)
        _require_kind(context, SetKind, "equality context")
        _require_object_term(left, "left equality term")
        _require_object_term(right, "right equality term")
        formal_kind(left) === formal_kind(right) || throw(ArgumentError(
            "contextual equality endpoints must have the same formal kind"))
        _same_membership(left_qualification, left, context) || throw(ArgumentError(
            "left equality qualification must establish membership in the equality context"))
        _same_membership(right_qualification, right, context) || throw(ArgumentError(
            "right equality qualification must establish membership in the equality context"))
        return new(context, left, right, left_qualification, right_qualification)
    end
end

"""Atomic application of a signature-known binary relation to two terms."""
struct RelationFormula <: FormalFormula
    relation::FormalRelationSymbol
    left::FormalTerm
    right::FormalTerm
    left_qualification::MembershipFormula
    right_qualification::MembershipFormula

    function RelationFormula(relation::FormalRelationSymbol, left::FormalTerm,
            right::FormalTerm, left_qualification::MembershipFormula,
            right_qualification::MembershipFormula, ::_QualifiedAtomSeal)
        _require_object_term(left, "left relation term")
        _require_object_term(right, "right relation term")
        formal_kind(left) === relation.left_kind || throw(ArgumentError(
            "left relation term has the wrong formal kind"))
        formal_kind(right) === relation.right_kind || throw(ArgumentError(
            "right relation term has the wrong formal kind"))
        _same_membership(left_qualification, left, relation.left_set) || throw(ArgumentError(
            "left relation qualification must use the relation's left endpoint"))
        _same_membership(right_qualification, right, relation.right_set) || throw(ArgumentError(
            "right relation qualification must use the relation's right endpoint"))
        return new(relation, left, right, left_qualification, right_qualification)
    end
end

_same_membership(fact::MembershipFormula, element::FormalTerm, set::FormalTerm) =
    _ir_equal(fact.element, element) && _ir_equal(fact.set, set)

_make_element_equality(context, left, right, left_qualification, right_qualification) =
    ElementEqualityFormula(context, left, right, left_qualification,
        right_qualification, _QUALIFIED_ATOM_SEAL)
_make_relation_formula(relation, left, right, left_qualification, right_qualification) =
    RelationFormula(relation, left, right, left_qualification,
        right_qualification, _QUALIFIED_ATOM_SEAL)

struct AndFormula <: FormalFormula
    left::FormalFormula
    right::FormalFormula
    AndFormula(left::FormalFormula, right::FormalFormula) = new(left, right)
end

struct OrFormula <: FormalFormula
    left::FormalFormula
    right::FormalFormula
    OrFormula(left::FormalFormula, right::FormalFormula) = new(left, right)
end

struct ImpliesFormula <: FormalFormula
    antecedent::FormalFormula
    consequent::FormalFormula
    ImpliesFormula(antecedent::FormalFormula, consequent::FormalFormula) =
        new(antecedent, consequent)
end

"""Construct a formal membership atom."""
membership_formula(element::FormalTerm, set::FormalTerm) =
    MembershipFormula(element, set)

"""Construct a formal subset atom."""
subset_formula(subset::FormalTerm, ambient::FormalTerm) =
    SubsetFormula(subset, ambient)

"""Construct contextual element equality; this is not kernel substitution equality."""
element_equality_formula(context::FormalTerm, left::FormalTerm, right::FormalTerm;
    formation_context=nothing) =
    _form_element_equality(context, left, right, formation_context)

"""Construct a formal relation atom."""
relation_formula(relation::FormalRelationSymbol, left::FormalTerm, right::FormalTerm;
    formation_context=nothing) =
    _form_relation_formula(relation, left, right, formation_context)

relation_formula(::FormalTerm, ::FormalTerm, ::FormalTerm; kwargs...) =
    throw(ArgumentError("relation application requires a signature-known FormalRelationSymbol"))

and_formula(left::FormalFormula, right::FormalFormula) = AndFormula(left, right)
or_formula(left::FormalFormula, right::FormalFormula) = OrFormula(left, right)
implies_formula(antecedent::FormalFormula, consequent::FormalFormula) =
    ImpliesFormula(antecedent, consequent)
not_formula(formula::FormalFormula) = ImpliesFormula(formula, BottomFormula())
iff_formula(left::FormalFormula, right::FormalFormula) = AndFormula(
    ImpliesFormula(left, right), ImpliesFormula(right, left))

portability(formula::BottomFormula) = Portable
portability(formula::MembershipFormula) = _combine_portability(formula.element, formula.set)
portability(formula::SubsetFormula) = _combine_portability(formula.subset, formula.ambient)
portability(formula::ElementEqualityFormula) =
    _combine_portability(formula.context, formula.left, formula.right,
        formula.left_qualification, formula.right_qualification)
portability(formula::RelationFormula) =
    _combine_portability(formula.relation, formula.left, formula.right,
        formula.left_qualification, formula.right_qualification)
portability(formula::AndFormula) = _combine_portability(formula.left, formula.right)
portability(formula::OrFormula) = _combine_portability(formula.left, formula.right)
portability(formula::ImpliesFormula) =
    _combine_portability(formula.antecedent, formula.consequent)
