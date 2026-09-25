"""The false proposition used to define negation as implication to bottom."""
struct BottomFormula <: FormalFormula end

"""Atomic formal membership proposition `element ∈ set`."""
struct MembershipFormula <: FormalFormula
    element::FormalTerm
    set::FormalTerm

    function MembershipFormula(element::FormalTerm, set::FormalTerm)
        _require_kind(element, ObjectKind, "membership element")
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
struct ElementEqualityFormula <: FormalFormula
    context::FormalTerm
    left::FormalTerm
    right::FormalTerm

    function ElementEqualityFormula(context::FormalTerm, left::FormalTerm, right::FormalTerm)
        _require_kind(context, SetKind, "equality context")
        _require_kind(left, ObjectKind, "left equality term")
        _require_kind(right, ObjectKind, "right equality term")
        return new(context, left, right)
    end
end

"""Atomic application of a binary relation to two object terms."""
struct RelationFormula <: FormalFormula
    relation::FormalTerm
    left::FormalTerm
    right::FormalTerm

    function RelationFormula(relation::FormalTerm, left::FormalTerm, right::FormalTerm)
        _require_kind(relation, RelationKind, "relation")
        _require_kind(left, ObjectKind, "left relation term")
        _require_kind(right, ObjectKind, "right relation term")
        return new(relation, left, right)
    end
end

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
element_equality_formula(context::FormalTerm, left::FormalTerm, right::FormalTerm) =
    ElementEqualityFormula(context, left, right)

"""Construct a formal relation atom."""
relation_formula(relation::FormalTerm, left::FormalTerm, right::FormalTerm) =
    RelationFormula(relation, left, right)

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
    _combine_portability(formula.context, formula.left, formula.right)
portability(formula::RelationFormula) =
    _combine_portability(formula.relation, formula.left, formula.right)
portability(formula::AndFormula) = _combine_portability(formula.left, formula.right)
portability(formula::OrFormula) = _combine_portability(formula.left, formula.right)
portability(formula::ImpliesFormula) =
    _combine_portability(formula.antecedent, formula.consequent)
