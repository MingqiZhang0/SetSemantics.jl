"""A local collection of membership hypotheses used only for formation."""
struct FormationContext
    facts::Tuple

    function FormationContext(facts::Tuple=())
        all(fact -> fact isa MembershipFormula, facts) || throw(ArgumentError(
            "formation contexts contain only membership formulas"))
        return new(facts)
    end
end

FormationContext(facts::FormalFormula...) = FormationContext(facts)

"Return a new formation context with one additional scoped membership fact."
function extend_formation_context(context::FormationContext, fact::FormalFormula)
    fact isa MembershipFormula || throw(ArgumentError(
        "only a membership formula can qualify a formal term"))
    return FormationContext((context.facts..., fact))
end

formation_context(::FormalTerm) = FormationContext()
formation_context(variable::_SurfaceVariableTerm) = FormationContext(
    membership_formula(variable, variable.binder_domain))

function _formation_facts(context)
    context === nothing && return ()
    context isa FormationContext || throw(ArgumentError(
        "context must be a FormationContext"))
    return Tuple(_canonicalize_formula(fact, ()) for fact in context.facts)
end

function _has_formation_fact(facts, expected::MembershipFormula)
    return any(fact -> _ir_equal(fact, expected), facts)
end

function _check_qualification(facts, fact::MembershipFormula, role::AbstractString)
    _has_formation_fact(facts, fact) || throw(ArgumentError(
        "$role requires the scoped fact $(fact.element) ∈ $(fact.set)"))
    return nothing
end

"""A formal map application carrying its required actual-domain membership fact."""
struct MapApplicationTerm <: FormalTerm
    map::FormalMapSymbol
    argument::FormalTerm
    qualification::MembershipFormula
    kind::FormalKind

    function MapApplicationTerm(map::FormalMapSymbol, argument::FormalTerm,
            qualification::MembershipFormula)
        _require_object_term(argument, "map argument")
        _ir_equal(qualification.element, argument) || throw(ArgumentError(
            "map application qualification concerns a different argument"))
        _ir_equal(qualification.set, map.actual_domain) || throw(ArgumentError(
            "map application qualification must use the actual domain"))
        return new(map, argument, qualification, ObjectKind)
    end
end

"""An ordered pair carrying both component-membership formation facts."""
struct PairTerm <: FormalTerm
    product::ProductSetTerm
    first::FormalTerm
    second::FormalTerm
    first_qualification::MembershipFormula
    second_qualification::MembershipFormula
    kind::FormalKind

    function PairTerm(product::ProductSetTerm, first::FormalTerm, second::FormalTerm,
            first_qualification::MembershipFormula,
            second_qualification::MembershipFormula)
        _require_object_term(first, "first pair component")
        _require_object_term(second, "second pair component")
        _ir_equal(first_qualification.element, first) || throw(ArgumentError(
            "first pair qualification concerns a different element"))
        _ir_equal(second_qualification.element, second) || throw(ArgumentError(
            "second pair qualification concerns a different element"))
        _ir_equal(first_qualification.set, product.left_set) || throw(ArgumentError(
            "first pair qualification must use the left product factor"))
        _ir_equal(second_qualification.set, product.right_set) || throw(ArgumentError(
            "second pair qualification must use the right product factor"))
        return new(product, first, second, first_qualification,
            second_qualification, ObjectKind)
    end
end

portability(term::MapApplicationTerm) =
    _combine_portability(term.map, term.argument, term.qualification)
portability(term::PairTerm) = _combine_portability(term.product, term.first,
    term.second, term.first_qualification, term.second_qualification)

"""Form `f(x)` only when the current formation context contains `x ∈ domain(f)`."""
function apply_term(map::FormalMapSymbol, argument::FormalTerm;
        context::FormationContext=FormationContext())
    _require_object_term(argument, "map argument")
    required = membership_formula(argument, map.actual_domain)
    facts = (context.facts..., formation_context(argument).facts...)
    _has_formation_fact(facts, required) || throw(ArgumentError(
        "formal map application requires membership in the map's actual domain"))
    return MapApplicationTerm(map, argument, required)
end

"""Form a pair in its specified product after qualifying both components."""
function pair_term(product::ProductSetTerm, first::FormalTerm, second::FormalTerm;
        context::FormationContext=FormationContext())
    first_fact = membership_formula(first, product.left_set)
    second_fact = membership_formula(second, product.right_set)
    facts = (context.facts..., formation_context(first).facts...,
        formation_context(second).facts...)
    _has_formation_fact(facts, first_fact) || throw(ArgumentError(
        "pair formation requires membership in the product's left factor"))
    _has_formation_fact(facts, second_fact) || throw(ArgumentError(
        "pair formation requires membership in the product's right factor"))
    return PairTerm(product, first, second, first_fact, second_fact)
end

function _check_scoped_term(term::FormalTerm, facts)
    if term isa MapApplicationTerm
        _check_qualification(facts, term.qualification, "map application")
        _check_scoped_term(term.map, facts)
        _check_scoped_term(term.argument, facts)
    elseif term isa PairTerm
        _check_qualification(facts, term.first_qualification, "first pair component")
        _check_qualification(facts, term.second_qualification, "second pair component")
        _check_scoped_term(term.product, facts)
        _check_scoped_term(term.first, facts)
        _check_scoped_term(term.second, facts)
    elseif term isa FormalMapSymbol
        _check_scoped_term(term.source_set, facts)
        _check_scoped_term(term.actual_domain, facts)
        _check_scoped_term(term.target_set, facts)
    elseif term isa FormalRelationSymbol
        _check_scoped_term(term.left_set, facts)
        _check_scoped_term(term.right_set, facts)
    elseif term isa ProductSetTerm
        _check_scoped_term(term.left_set, facts)
        _check_scoped_term(term.right_set, facts)
    end
    return nothing
end

function _check_scoped_formula(formula::FormalFormula, facts)
    check(term) = _check_scoped_term(term, facts)
    if formula isa MembershipFormula
        check(formula.element); check(formula.set)
    elseif formula isa SubsetFormula
        check(formula.subset); check(formula.ambient)
    elseif formula isa ElementEqualityFormula
        check(formula.context); check(formula.left); check(formula.right)
    elseif formula isa RelationFormula
        check(formula.relation); check(formula.left); check(formula.right)
    elseif formula isa AndFormula || formula isa OrFormula
        _check_scoped_formula(formula.left, facts)
        _check_scoped_formula(formula.right, facts)
    elseif formula isa ImpliesFormula
        _check_scoped_formula(formula.antecedent, facts)
        _check_scoped_formula(formula.consequent, facts)
    elseif formula isa ForAllInFormula || formula isa ExistsInFormula
        check(formula.domain)
        shifted = Tuple(_shift_formula(fact, 1, 0) for fact in facts)
        local_fact = membership_formula(BoundVariableTerm(0, formula.binder_kind),
            _shift_term(formula.domain, 1, 0))
        _check_scoped_formula(formula.body, (local_fact, shifted...))
    end
    return nothing
end

function _validate_canonical_formations(node::_FormalIRNode, context)
    facts = _formation_facts(context)
    if node isa FormalTerm
        _check_scoped_term(node, facts)
    else
        _check_scoped_formula(node, facts)
    end
    return node
end

"""A bundle of propositions stating that contextual equality is an equivalence."""
struct SetoidLawFormulas
    context::FormalTerm
    reflexive::FormalFormula
    symmetric::FormalFormula
    transitive::FormalFormula
end

"""Build reflexivity, symmetry, and transitivity propositions for `=_X`."""
function setoid_law_formulas(context::FormalTerm)
    _require_kind(context, SetKind, "setoid context")
    reflexive = forall_in(context; name=:x) do x
        element_equality_formula(context, x, x)
    end
    symmetric = forall_in(context; name=:x) do x
        forall_in(context; name=:y) do y
            implies_formula(element_equality_formula(context, x, y),
                element_equality_formula(context, y, x))
        end
    end
    transitive = forall_in(context; name=:x) do x
        forall_in(context; name=:y) do y
            forall_in(context; name=:z) do z
                implies_formula(and_formula(
                    element_equality_formula(context, x, y),
                    element_equality_formula(context, y, z)),
                    element_equality_formula(context, x, z))
            end
        end
    end
    return SetoidLawFormulas(context, reflexive, symmetric, transitive)
end

"""State that a formal map respects contextual equality on its actual domain."""
function map_respectfulness_formula(map::FormalMapSymbol)
    return forall_in(map.actual_domain; name=:x) do x
        forall_in(map.actual_domain; name=:x′) do x′
            implies_formula(element_equality_formula(map.actual_domain, x, x′),
                element_equality_formula(map.target_set,
                    apply_term(map, x), apply_term(map, x′)))
        end
    end
end

"""State that membership in `subset` is invariant under equality in `ambient`."""
function subset_respectfulness_formula(subset::FormalTerm, ambient::FormalTerm)
    _require_kind(subset, SetKind, "subset")
    _require_kind(ambient, SetKind, "ambient set")
    return forall_in(ambient; name=:x) do x
        forall_in(ambient; name=:x′) do x′
            implies_formula(element_equality_formula(ambient, x, x′),
                iff_formula(membership_formula(x, subset),
                    membership_formula(x′, subset)))
        end
    end
end

"""State that a formal relation respects equality in both endpoint contexts."""
function relation_respectfulness_formula(relation::FormalRelationSymbol)
    return forall_in(relation.left_set; name=:x) do x
        forall_in(relation.left_set; name=:x′) do x′
            forall_in(relation.right_set; name=:y) do y
                forall_in(relation.right_set; name=:y′) do y′
                    implies_formula(and_formula(
                        element_equality_formula(relation.left_set, x, x′),
                        element_equality_formula(relation.right_set, y, y′)),
                        iff_formula(relation_formula(relation, x, y),
                            relation_formula(relation, x′, y′)))
                end
            end
        end
    end
end

"""Query contextual element equivalence. The generic runtime answer is conservative."""
equal_in(a, b, context) = Judgment(Unknown; provenance=
    "no contextual element-equality provider for this context")

function equal_in(a::EquivalenceClass, b::EquivalenceClass, Q::QuotientSet)
    left_membership = membership(a, Q)
    right_membership = membership(b, Q)
    if is_denied(left_membership) || is_denied(right_membership) ||
            is_not_applicable(left_membership) || is_not_applicable(right_membership)
        return Judgment(NotApplicable; provenance=
            "quotient equality requires both classes to belong to the requested quotient")
    elseif is_unknown(left_membership) || is_unknown(right_membership)
        return Judgment(Unknown; provenance=
            "quotient class membership in the requested context is unresolved")
    end
    return _under_assumptions(same_class(a, b), left_membership, right_membership)
end
