# Algebra Phase 3B — General Commutative Ring Localization S⁻¹R.
#
# Constructs S⁻¹R = (R × S) / ~ for any commutative unital ring R and multiplicative
# set S ⊆ R:
# - For complete finite R and complete finite S: builds exact equivalence classes,
#   quotient RingRoleBindings, verifies representative independence across ALL class
#   members, verifies ring axioms on S⁻¹R, constructs canonical homomorphism ι : R → S⁻¹R,
#   and computes exact ker(ι) = {a ∈ R : ∃s ∈ S, s·a = 0}.
# - Handles zero-divisor denominators, non-injective canonical maps, and 0 ∈ S (zero ring).
# - Strictly binds elements to their LocalizedRing fingerprint so elements from distinct
#   localizations can never be silently mixed.

"""
    LocalizedRing

Effective localization `S⁻¹R` of a commutative unital ring `R` at a multiplicative set `S`.
"""
struct LocalizedRing
    base_bindings::RingRoleBindings
    mset::MultiplicativeSet
    is_finite_quotient::Bool
    quotient_bindings::Union{Nothing, RingRoleBindings}
    equivalence_classes::Union{Nothing, Vector{EquivalenceClass}}
    class_representatives::Union{Nothing, Vector{Tuple{Any, Any}}}
    canonical_map_fn::Function
    kernel_elements::Union{Nothing, Vector{Any}}
    is_canonical_injective::Union{Bool, Nothing}
    is_zero_ring::Union{Bool, Nothing}
    equiv_evidence::RingPropertyEvidence
    rep_independence_evidence::RingPropertyEvidence
    ring_axioms_evidence::RingPropertyEvidence
    fingerprint::UInt64
    name::String
end

"""
    LocalizedElement

An element `a/s ∈ S⁻¹R` carrying the identity of its parent `LocalizedRing`.
Arithmetic (`+`, `-`, `*`, `==`) strictly refuses to mix elements from distinct localizations.
"""
struct LocalizedElement
    loc::LocalizedRing
    num::Any
    den::Any
    class_index::Union{Nothing, Int}
end

function Base.show(io::IO, x::LocalizedElement)
    if x.class_index !== nothing
        print(io, "[$(x.num)/$(x.den)]_$(x.loc.name)")
    else
        print(io, "($(x.num)/$(x.den))_$(x.loc.name)")
    end
end

function _find_loc_class_index(L::LocalizedRing, a, s)::Int
    L.is_finite_quotient && L.equivalence_classes !== nothing ||
        throw(ArgumentError("LocalizedRing $(L.name) is not a finite quotient localization"))
    for c in L.equivalence_classes
        rep = c.representative
        if check_fraction_equivalence(L.mset, a, s, rep[1], rep[2]).equiv == :EQUAL
            return c.class_index
        end
    end
    throw(ErrorException("Pair ($(repr(a)), $(repr(s))) did not match any equivalence class in $(L.name)"))
end

"""
    fraction(L::LocalizedRing, a, s) -> LocalizedElement

Construct the element `a/s ∈ L = S⁻¹R`, strictly validating `a ∈ R` and `s ∈ S`
(`:MEMBER`; `:NOT_MEMBER` and `:UNKNOWN` are both rejected).
"""
function fraction(L::LocalizedRing, a, s)::LocalizedElement
    R = L.base_bindings
    R.carrier.is_valid_element(a) ||
        throw(ArgumentError("Numerator $(repr(a)) is not a valid element of $(R.ring_name)"))
    mem = is_in_multiplicative_set(L.mset, s)
    mem == :MEMBER ||
        throw(ArgumentError("Denominator $(repr(s)) does not have verified membership in $(L.mset.name) (status=$(mem))"))
    cidx = L.is_finite_quotient ? _find_loc_class_index(L, a, s) : nothing
    return LocalizedElement(L, a, s, cidx)
end

"""
    canonical_map(L::LocalizedRing, a) -> LocalizedElement

Apply the canonical ring homomorphism `ι : R → S⁻¹R`, `ι(a) = a/1`.
"""
canonical_map(L::LocalizedRing, a)::LocalizedElement = fraction(L, a, L.base_bindings.one_val)

"""
    invert_denominator(L::LocalizedRing, s) -> LocalizedElement

Return the multiplicative inverse `1/s ∈ S⁻¹R` of `ι(s) = s/1` for `s ∈ S`.
"""
invert_denominator(L::LocalizedRing, s)::LocalizedElement = fraction(L, L.base_bindings.one_val, s)

function _check_same_loc(x::LocalizedElement, y::LocalizedElement)
    x.loc.fingerprint == y.loc.fingerprint ||
        throw(ArgumentError("Cannot mix localized elements from distinct localizations '$(x.loc.name)' and '$(y.loc.name)'"))
end

"""
    localized_equal(x::LocalizedElement, y::LocalizedElement) -> Symbol

Decide mathematical equality `x = y` in `S⁻¹R`, returning `:EQUAL`, `:NOT_EQUAL`, or `:UNKNOWN`.
"""
function localized_equal(x::LocalizedElement, y::LocalizedElement)::Symbol
    _check_same_loc(x, y)
    if x.class_index !== nothing && y.class_index !== nothing
        return x.class_index == y.class_index ? :EQUAL : :NOT_EQUAL
    end
    return check_fraction_equivalence(x.loc.mset, x.num, x.den, y.num, y.den).equiv
end

function Base.:(==)(x::LocalizedElement, y::LocalizedElement)::Bool
    _check_same_loc(x, y)
    d = localized_equal(x, y)
    d == :UNKNOWN && throw(ErrorException("Equality undecided between $(x) and $(y)"))
    return d == :EQUAL
end

function Base.:+(x::LocalizedElement, y::LocalizedElement)::LocalizedElement
    _check_same_loc(x, y)
    L = x.loc
    R = L.base_bindings
    num = _r_add(R, _r_mul(R, x.num, y.den), _r_mul(R, y.num, x.den))
    den = _r_mul(R, x.den, y.den)
    return fraction(L, num, den)
end

function Base.:-(x::LocalizedElement)::LocalizedElement
    L = x.loc
    R = L.base_bindings
    return fraction(L, _r_neg(R, x.num), x.den)
end

Base.:-(x::LocalizedElement, y::LocalizedElement)::LocalizedElement = x + (-y)

function Base.:*(x::LocalizedElement, y::LocalizedElement)::LocalizedElement
    _check_same_loc(x, y)
    L = x.loc
    R = L.base_bindings
    num = _r_mul(R, x.num, y.num)
    den = _r_mul(R, x.den, y.den)
    return fraction(L, num, den)
end

"""
    localize(b::RingRoleBindings, S::MultiplicativeSet;
        allow_zero_in_S=true, name=nothing, budget=200_000) -> LocalizedRing

Construct the general localization `S⁻¹R` of commutative unital ring `b` at multiplicative set `S`.
"""
function localize(
        b::RingRoleBindings,
        S::MultiplicativeSet;
        allow_zero_in_S::Bool = true,
        name::Union{Nothing, String} = nothing,
        budget::Int = 200_000)::LocalizedRing
    S.bindings.fingerprint == b.fingerprint ||
        throw(ArgumentError("Multiplicative set '$(S.name)' is bound to a different ring than '$(b.ring_name)'"))
    b.has_one ||
        throw(ArgumentError("Localization requires a unital ring; '$(b.ring_name)' has has_one=false"))
    S.evidence.status in (:VERIFIED, :UNKNOWN) ||
        throw(ArgumentError("Multiplicative set '$(S.name)' is not valid (status=$(S.evidence.status): $(S.evidence.explanation))"))
    if !allow_zero_in_S && S.evidence.contains_zero === true
        throw(ArgumentError("Multiplicative set '$(S.name)' contains 0 and allow_zero_in_S=false (mathematically this yields the zero ring)"))
    end

    lname = name === nothing ? "$(S.name)⁻¹$(b.ring_name)" : name
    loc_fp = hash((:LocalizedRing, b.fingerprint, S.fingerprint, lname))

    # Non-finite / incomplete path: return symbolic/effective fraction localization without fabricating finite quotient
    if !_r_is_complete_decidable(b) || !S.is_complete_enumeration || S.elements === nothing
        unk(prop, msg) = RingPropertyEvidence(prop, :UNKNOWN, :unknown, lname, nothing, msg, loc_fp)
        L_holder = Ref{Any}(nothing)
        cmap = a -> fraction(L_holder[]::LocalizedRing, a, b.one_val)
        L = LocalizedRing(b, S, false, nothing, nothing, nothing, cmap, nothing, nothing,
            S.evidence.contains_zero === true ? true : nothing,
            unk(:localization_equivalence, "Base ring or multiplicative set is not completely finite."),
            unk(:localization_rep_independence, "Representative independence holds mathematically by ring axioms; not exhaustively checked on infinite set."),
            unk(:ring_axioms, "Infinite localization ring axioms not exhaustively checked."),
            loc_fp, lname)
        L_holder[] = L
        return L
    end

    # Complete finite commutative unital ring verification
    ax_ev = verify_finite_ring_axioms(b; budget=budget)
    ax_ev.status == :VERIFIED ||
        throw(ArgumentError("Base ring '$(b.ring_name)' failed finite ring axioms: $(ax_ev.explanation)"))
    # Verify commutativity (general localization here is for commutative rings)
    for x in b.carrier.elements, y in b.carrier.elements
        if _r_eq(b, _r_mul(b, x, y), _r_mul(b, y, x)) != :EQUAL
            throw(ArgumentError("General localization requires a commutative ring; '$(b.ring_name)' is noncommutative on ($(repr(x)), $(repr(y)))"))
        end
    end

    # 1. Verify equivalence relation on R × S
    eq_ev = verify_localization_equivalence_relation(S; budget=budget)
    eq_ev.status == :VERIFIED ||
        throw(ErrorException("Localization equivalence relation verification failed: $(eq_ev.explanation)"))

    # 2. Construct all fraction representatives R × S and partition into exact equivalence classes
    pairs = Tuple{Any, Any}[(a, s) for a in b.carrier.elements for s in S.elements]
    n_pairs = length(pairs)
    classes = EquivalenceClass[]
    class_reps = Tuple{Any, Any}[]
    assigned = falses(n_pairs)
    pair_to_class = Vector{Int}(undef, n_pairs)

    for i in 1:n_pairs
        assigned[i] && continue
        cidx = length(classes) + 1
        members = Any[pairs[i]]
        assigned[i] = true
        pair_to_class[i] = cidx
        for j in (i+1):n_pairs
            if !assigned[j]
                if check_fraction_equivalence(S, pairs[i][1], pairs[i][2], pairs[j][1], pairs[j][2]; budget=budget).equiv == :EQUAL
                    push!(members, pairs[j])
                    assigned[j] = true
                    pair_to_class[j] = cidx
                end
            end
        end
        push!(classes, EquivalenceClass(pairs[i], members, cidx))
        push!(class_reps, pairs[i])
    end

    n_cls = length(classes)
    # Helper to find class index for any (a, s)
    function _lookup_pair(a, s)::Int
        for c in classes
            r = c.representative
            if check_fraction_equivalence(S, a, s, r[1], r[2]; budget=budget).equiv == :EQUAL
                return c.class_index
            end
        end
        throw(ErrorException("Pair ($(repr(a)), $(repr(s))) not found in localization classes"))
    end

    # 3. Compute quotient operations AND verify representative independence across ALL class members
    add_tbl = Matrix{Int}(undef, n_cls, n_cls)
    mul_tbl = Matrix{Int}(undef, n_cls, n_cls)
    neg_tbl = Vector{Int}(undef, n_cls)

    steps = 0
    for ci in 1:n_cls
        r1 = classes[ci].representative
        neg_val = _lookup_pair(_r_neg(b, r1[1]), r1[2])
        neg_tbl[ci] = neg_val
        for m1 in classes[ci].members
            steps += 1
            if _lookup_pair(_r_neg(b, m1[1]), m1[2]) != neg_val
                throw(ErrorException("Negation failed representative independence in $(lname)"))
            end
        end
        for cj in 1:n_cls
            r2 = classes[cj].representative
            add_val = _lookup_pair(_r_add(b, _r_mul(b, r1[1], r2[2]), _r_mul(b, r2[1], r1[2])), _r_mul(b, r1[2], r2[2]))
            mul_val = _lookup_pair(_r_mul(b, r1[1], r2[1]), _r_mul(b, r1[2], r2[2]))
            add_tbl[ci, cj] = add_val
            mul_tbl[ci, cj] = mul_val
            # Exhaustive representative independence check across all pairs of class members
            for m1 in classes[ci].members, m2 in classes[cj].members
                steps += 1
                if steps > budget
                    throw(ErrorException("Budget ($(budget)) exhausted verifying representative independence in $(lname)"))
                end
                a_check = _lookup_pair(_r_add(b, _r_mul(b, m1[1], m2[2]), _r_mul(b, m2[1], m1[2])), _r_mul(b, m1[2], m2[2]))
                m_check = _lookup_pair(_r_mul(b, m1[1], m2[1]), _r_mul(b, m1[2], m2[2]))
                if a_check != add_val || m_check != mul_val
                    throw(ErrorException("Fraction operations failed representative independence in $(lname)"))
                end
            end
        end
    end

    rep_ind_ev = RingPropertyEvidence(:localization_rep_independence, :VERIFIED, :finite_model_verified,
        "all $(n_pairs) pairs across $(n_cls) equivalence classes in $(lname)",
        (classes = n_cls, pairs = n_pairs, checks = steps),
        "Verified representative independence of +, *, and - across all member pairs in all $(n_cls) classes.",
        loc_fp)

    # 4. Build genuine RingRoleBindings for S⁻¹R
    zero_cls = _lookup_pair(b.zero_val, b.one_val)
    one_cls  = _lookup_pair(b.one_val, b.one_val)
    t_loc = TheorySnapshot(SemanticSetCore())
    t_loc, L_car = algebraic_carrier(t_loc, "loc.$(loc_fp).S", lname)
    t_loc, L_add_op = binary_operation(t_loc, L_car, "loc.$(loc_fp).add", "+")
    t_loc, L_mul_op = binary_operation(t_loc, L_car, "loc.$(loc_fp).mul", "*")
    t_loc, L_neg_op = unary_operation(t_loc, L_car, L_car, "loc.$(loc_fp).neg", "-")

    cls_elems = collect(1:n_cls)
    ec_loc = finite_carrier_representation(t_loc, L_car, cls_elems;
        eq_decider=(x, y) -> x == y ? :EQUAL : :NOT_EQUAL)
    eff_add = freeze_operation_callback(t_loc, L_add_op, [ec_loc, ec_loc], ec_loc, (x, y) -> add_tbl[x, y])
    eff_mul = freeze_operation_callback(t_loc, L_mul_op, [ec_loc, ec_loc], ec_loc, (x, y) -> mul_tbl[x, y])
    eff_neg = freeze_operation_callback(t_loc, L_neg_op, [ec_loc], ec_loc, x -> neg_tbl[x])
    q_bindings = ring_role_bindings(ec_loc, eff_add, eff_mul, zero_cls;
        neg_op=eff_neg, one_val=one_cls, has_one=true, ring_name=lname)

    # 5. Verify ring axioms on S⁻¹R
    loc_ax_ev = verify_finite_ring_axioms(q_bindings; budget=budget)
    loc_ax_ev.status == :VERIFIED ||
        throw(ErrorException("Constructed localization $(lname) failed ring axioms: $(loc_ax_ev.explanation)"))

    # 6. Compute canonical homomorphism kernel ker(ι) = {a ∈ R : ∃s ∈ S, s·a = 0}
    ker = Any[]
    for a in b.carrier.elements
        if _lookup_pair(a, b.one_val) == zero_cls
            push!(ker, a)
        end
    end
    is_inj = (length(ker) == 1 && _r_eq(b, ker[1], b.zero_val) == :EQUAL)
    is_zero = (n_cls == 1)

    L_holder = Ref{Any}(nothing)
    cmap = a -> fraction(L_holder[]::LocalizedRing, a, b.one_val)
    L = LocalizedRing(b, S, true, q_bindings, classes, class_reps, cmap, ker, is_inj, is_zero,
        eq_ev, rep_ind_ev, loc_ax_ev, loc_fp, lname)
    L_holder[] = L
    return L
end

"""
    verify_localization(L::LocalizedRing; budget=200_000) -> RingPropertyEvidence

Independent verifier for a finite `LocalizedRing`: re-checks multiplicative set `S`,
equivalence relation, quotient operations, canonical homomorphism `ι : R → S⁻¹R`
(preservation of `+`, `*`, `1` and invertibility of `ι(s)` via `1/s` for every `s ∈ S`),
and exact kernel `ker(ι) = {a ∈ R : ∃s ∈ S, s·a = 0}`.
"""
function verify_localization(L::LocalizedRing; budget::Int = 200_000)::RingPropertyEvidence
    R = L.base_bindings
    S = L.mset
    S.bindings.fingerprint == R.fingerprint ||
        return RingPropertyEvidence(:localization_verification, :REFUTED, :finite_model_verified,
            L.name, nothing, "Multiplicative set ring fingerprint mismatch.", L.fingerprint)

    if !L.is_finite_quotient || L.quotient_bindings === nothing
        return RingPropertyEvidence(:localization_verification, :UNKNOWN, :unknown,
            L.name, nothing, "Cannot exhaustively verify non-finite localization $(L.name).", L.fingerprint)
    end

    # Re-verify S
    s_ev = verify_multiplicative_set(R, S.elements; origin=S.evidence.origin, budget=budget)
    s_ev.status == :VERIFIED ||
        return RingPropertyEvidence(:localization_verification, :REFUTED, :finite_model_verified,
            L.name, s_ev.witness, "Multiplicative set re-verification failed: $(s_ev.explanation)", L.fingerprint)

    # Re-verify quotient ring axioms
    q_ev = verify_finite_ring_axioms(L.quotient_bindings; budget=budget)
    q_ev.status == :VERIFIED ||
        return RingPropertyEvidence(:localization_verification, :REFUTED, :finite_model_verified,
            L.name, q_ev.witness, "Quotient ring axioms failed: $(q_ev.explanation)", L.fingerprint)

    # Verify canonical map ι : R → S⁻¹R is a unital ring homomorphism
    one_loc = canonical_map(L, R.one_val)
    zero_loc = canonical_map(L, R.zero_val)
    for a in R.carrier.elements, b_el in R.carrier.elements
        if canonical_map(L, _r_add(R, a, b_el)) != (canonical_map(L, a) + canonical_map(L, b_el))
            return RingPropertyEvidence(:localization_verification, :REFUTED, :finite_model_verified,
                L.name, (a, b_el), "Canonical map failed additive preservation.", L.fingerprint)
        end
        if canonical_map(L, _r_mul(R, a, b_el)) != (canonical_map(L, a) * canonical_map(L, b_el))
            return RingPropertyEvidence(:localization_verification, :REFUTED, :finite_model_verified,
                L.name, (a, b_el), "Canonical map failed multiplicative preservation.", L.fingerprint)
        end
    end

    # Verify ∀s ∈ S, ι(s) * (1/s) = 1 in S⁻¹R
    for s in S.elements
        is_el = canonical_map(L, s)
        inv_s = invert_denominator(L, s)
        if (is_el * inv_s) != one_loc || (inv_s * is_el) != one_loc
            return RingPropertyEvidence(:localization_verification, :REFUTED, :finite_model_verified,
                L.name, s, "ι($(repr(s))) is not inverted by 1/$(repr(s)) in $(L.name).", L.fingerprint)
        end
    end

    # Independently recompute kernel via {a ∈ R : ∃s ∈ S, s·a = 0} and compare with L.kernel_elements
    recomputed_ker = Any[a for a in R.carrier.elements if any(s -> _r_eq(R, _r_mul(R, s, a), R.zero_val) == :EQUAL, S.elements)]
    for a in R.carrier.elements
        in_ker_def = (_r_in_list(R, a, recomputed_ker) == :MEMBER)
        in_ker_map = (canonical_map(L, a) == zero_loc)
        in_ker_rec = (_r_in_list(R, a, L.kernel_elements) == :MEMBER)
        if !(in_ker_def == in_ker_map == in_ker_rec)
            return RingPropertyEvidence(:localization_verification, :REFUTED, :finite_model_verified,
                L.name, a, "Kernel mismatch on element $(repr(a)).", L.fingerprint)
        end
    end

    return RingPropertyEvidence(:localization_verification, :VERIFIED, :finite_model_verified,
        "complete finite localization $(L.name) (|S⁻¹R|=$(length(L.equivalence_classes)))",
        (order = length(L.equivalence_classes), kernel_size = length(recomputed_ker), injective = L.is_canonical_injective),
        "Independently verified S, ring axioms on S⁻¹R, canonical unital homomorphism ι, invertibility of ι(S), and exact ker(ι).",
        L.fingerprint)
end

"""
    verify_localization_isomorphism(L::LocalizedRing, target::RingRoleBindings,
        class_to_target::Function; budget=200_000) -> RingPropertyEvidence

Independently verify that `class_to_target(cls_index)` is a genuine unital ring
isomorphism `S⁻¹R ≅ target` (bijection + preserves `+`, `*`, `0`, `1`).
"""
function verify_localization_isomorphism(
        L::LocalizedRing,
        target::RingRoleBindings,
        class_to_target::Function;
        budget::Int = 200_000)::RingPropertyEvidence
    L.is_finite_quotient && L.quotient_bindings !== nothing ||
        return RingPropertyEvidence(:localization_isomorphism, :UNKNOWN, :unknown,
            "$(L.name) ≅ $(target.ring_name)", nothing, "Requires finite quotient localization.", L.fingerprint)
    _r_is_complete_decidable(target) ||
        return RingPropertyEvidence(:localization_isomorphism, :UNKNOWN, :unknown,
            "$(L.name) ≅ $(target.ring_name)", nothing, "Target ring must be complete finite.", L.fingerprint)

    qb = L.quotient_bindings
    elems_L = qb.carrier.elements
    elems_T = target.carrier.elements
    if length(elems_L) != length(elems_T)
        return RingPropertyEvidence(:localization_isomorphism, :REFUTED, :finite_model_verified,
            "$(L.name) ≅ $(target.ring_name)", (order_L=length(elems_L), order_T=length(elems_T)),
            "Cardinality mismatch: |$(L.name)|=$(length(elems_L)) ≠ |$(target.ring_name)|=$(length(elems_T)).",
            L.fingerprint)
    end

    # Compute images and verify validity + injectivity (hence bijectivity on equal finite sets)
    imgs = Any[]
    for x in elems_L
        y = class_to_target(x)
        target.carrier.is_valid_element(y) ||
            return RingPropertyEvidence(:localization_isomorphism, :REFUTED, :finite_model_verified,
                "$(L.name) ≅ $(target.ring_name)", (x=x, y=y), "Map image $(repr(y)) is not valid in target.", L.fingerprint)
        if any(z -> _r_eq(target, y, z) == :EQUAL, imgs)
            return RingPropertyEvidence(:localization_isomorphism, :REFUTED, :finite_model_verified,
                "$(L.name) ≅ $(target.ring_name)", (x=x, y=y), "Map is not injective.", L.fingerprint)
        end
        push!(imgs, y)
    end

    # Preserve 0 and 1
    if _r_eq(target, class_to_target(qb.zero_val), target.zero_val) != :EQUAL
        return RingPropertyEvidence(:localization_isomorphism, :REFUTED, :finite_model_verified,
            "$(L.name) ≅ $(target.ring_name)", :zero, "Map does not preserve 0.", L.fingerprint)
    end
    if target.has_one && _r_eq(target, class_to_target(qb.one_val), target.one_val) != :EQUAL
        return RingPropertyEvidence(:localization_isomorphism, :REFUTED, :finite_model_verified,
            "$(L.name) ≅ $(target.ring_name)", :one, "Map does not preserve 1.", L.fingerprint)
    end

    # Preserve + and *
    for x in elems_L, y in elems_L
        fx = class_to_target(x); fy = class_to_target(y)
        if _r_eq(target, class_to_target(_r_add(qb, x, y)), _r_add(target, fx, fy)) != :EQUAL
            return RingPropertyEvidence(:localization_isomorphism, :REFUTED, :finite_model_verified,
                "$(L.name) ≅ $(target.ring_name)", (op=:add, x=x, y=y), "Map does not preserve addition.", L.fingerprint)
        end
        if _r_eq(target, class_to_target(_r_mul(qb, x, y)), _r_mul(target, fx, fy)) != :EQUAL
            return RingPropertyEvidence(:localization_isomorphism, :REFUTED, :finite_model_verified,
                "$(L.name) ≅ $(target.ring_name)", (op=:mul, x=x, y=y), "Map does not preserve multiplication.", L.fingerprint)
        end
    end

    return RingPropertyEvidence(:localization_isomorphism, :VERIFIED, :finite_model_verified,
        "$(L.name) ≅ $(target.ring_name) (order $(length(elems_L)))",
        (order = length(elems_L),),
        "Verified bijective unital ring isomorphism $(L.name) ≅ $(target.ring_name).",
        L.fingerprint)
end
