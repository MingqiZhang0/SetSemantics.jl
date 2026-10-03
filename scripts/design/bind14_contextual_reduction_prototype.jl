"""Disposable design prototype for source-retaining, context-indexed reduction.

This file models the proposed private recipes against the real v0.2.1 base IR.
It is design evidence only; it is not included by the package and is not a
production implementation or qualification owner.
"""

using SetSemantics
using Test

const SS = SetSemantics

struct _ProtoFrame
    identity::Any                 # exact nominal token, or `nothing` for a BV frame
    kind::SS.FormalKind
end

struct _ProtoReductionEnvironment
    frames::Tuple                 # innermost first; constructed by the test traversal
    gamma::SS.FormationContext
end

struct _ProtoScopedMapApplication <: SS.FormalTerm
    producer::SS.FormalTerm       # complete Identity/Composite/Formal map source
    argument::SS.FormalTerm
    requirement::SS.MembershipFormula
    kind::SS.FormalKind
end

struct _ProtoFullTargetPreimage <: SS._ScopedRecipeSet
    producer::SS.FormalTerm
    subset::SS.FormalTerm
end

struct _ProtoScopedMembership <: SS.FormalFormula
    element::SS.FormalTerm
    set::SS.FormalTerm
    requirement::SS.MembershipFormula
end

SS.formal_kind(term::_ProtoScopedMapApplication) = term.kind
Base.copy(term::_ProtoScopedMapApplication) = term
Base.copy(term::_ProtoFullTargetPreimage) = term
Base.copy(term::_ProtoScopedMembership) = term
Base.deepcopy_internal(term::_ProtoScopedMapApplication, ::IdDict) = term
Base.deepcopy_internal(term::_ProtoFullTargetPreimage, ::IdDict) = term
Base.deepcopy_internal(term::_ProtoScopedMembership, ::IdDict) = term

function _proto_caps!(result, node)
    if node isa _ProtoScopedMapApplication
        _proto_caps!(result, node.producer)
        _proto_caps!(result, node.argument)
        _proto_caps!(result, node.requirement)
    elseif node isa _ProtoFullTargetPreimage
        _proto_caps!(result, node.producer)
        _proto_caps!(result, node.subset)
    elseif node isa _ProtoScopedMembership
        _proto_caps!(result, node.element)
        _proto_caps!(result, node.set)
        _proto_caps!(result, node.requirement)
    elseif node isa SS.FormalTerm
        found = Any[]
        SS._collect_free_term!(found, node, 0, ())
        for value in found
            value isa SS._SurfaceVariableTerm || continue
            any(existing -> existing.identity === value.identity, result) ||
                push!(result, value)
        end
    elseif node isa SS.FormalFormula
        found = Any[]
        SS._collect_free_formula!(found, node, 0, ())
        for value in found
            value isa SS._SurfaceVariableTerm || continue
            any(existing -> existing.identity === value.identity, result) ||
                push!(result, value)
        end
    end
    return result
end

_proto_captures(node) = Tuple(_proto_caps!(Any[], node))
_proto_tokens(env) = Tuple(frame.identity for frame in env.frames)
_proto_kinds(env) = Tuple(frame.kind for frame in env.frames)

function _proto_has_open_bv(node::SS.FormalTerm)
    return any(variable -> variable isa Tuple && length(variable) == 3 &&
        variable[1] === :bound, SS.free_variables(node))
end

function _proto_require_captures(node, env)
    for capture in _proto_captures(node)
        any(frame -> frame.identity === capture.identity, env.frames) ||
            throw(ArgumentError("prototype: source capture has no exact owner frame"))
    end
    return nothing
end

function _proto_gamma(env)
    tokens = _proto_tokens(env)
    facts = Tuple(SS._canonicalize_formula(fact, tokens, env.gamma)
        for fact in env.gamma.facts)
    return SS.FormationContext(facts)
end

function _proto_canonical_source(term::SS.FormalTerm, env, gamma)
    canonical = SS._canonicalize_term(term, _proto_tokens(env), env.gamma)
    SS._check_bound_term_kinds(canonical, _proto_kinds(env))
    SS._validate_canonical_formations(canonical, gamma)
    return canonical
end

function _proto_map_application(producer::SS.FormalTerm,
        argument::SS.FormalTerm; context::SS.FormationContext=SS.FormationContext())
    signature = SS._formal_map_signature(producer)
    SS.formal_kind(argument) === signature.argument_kind || throw(ArgumentError(
        "prototype: map argument kind mismatch"))
    required = SS.membership_formula(argument, signature.domain)
    recipe = _ProtoScopedMapApplication(producer, argument, required,
        signature.result_kind)
    # The public helper does not have Δ. Retain nominal captures and open BVs;
    # a zero nominal-capture count does not establish coordinate validity.
    (isempty(_proto_captures(recipe)) && !_proto_has_open_bv(producer) &&
        !_proto_has_open_bv(argument)) || return recipe
    return _proto_lower_map_application(recipe,
        _ProtoReductionEnvironment((), context))
end

function _proto_substitute_term(recipe::_ProtoScopedMapApplication,
        target::SS.FormalTerm, replacement::SS.FormalTerm)
    producer = SS.substitute_term(recipe.producer, target, replacement)
    argument = SS.substitute_term(recipe.argument, target, replacement)
    requirement = SS.substitute_term(recipe.requirement, target, replacement)
    # Rebuild source syntax only. This transformation carries no current Δ or Γ.
    return _ProtoScopedMapApplication(producer, argument, requirement, recipe.kind)
end

function _proto_lower_map_application(recipe::_ProtoScopedMapApplication, env)
    # Check the complete pre-reduction tree before lowering its argument.
    _proto_require_captures(recipe, env)
    gamma = _proto_gamma(env)
    producer = _proto_canonical_source(recipe.producer, env, gamma)
    argument = recipe.argument isa _ProtoScopedMapApplication ?
        _proto_lower_map_application(recipe.argument, env) :
        _proto_canonical_source(recipe.argument, env, gamma)
    signature = SS._formal_map_signature(producer)
    required = SS.membership_formula(argument, signature.domain)
    facts = SS._available_formation_facts(gamma, argument)
    SS._check_qualification(facts, required, "prototype map application")
    if producer isa SS.IdentityMapTerm
        return argument
    end
    return SS.map_apply_term(producer, argument; context=gamma)
end

function _proto_full_preimage(producer::SS.FormalTerm, subset::SS.FormalTerm;
        context::SS.FormationContext=SS.FormationContext())
    signature = SS._formal_map_signature(producer)
    SS._require_semantic_subset_of(subset, signature.target, signature.result_kind)
    recipe = _ProtoFullTargetPreimage(producer, subset)
    (isempty(_proto_captures(recipe)) && !_proto_has_open_bv(producer) &&
        !_proto_has_open_bv(subset)) || return recipe
    return _proto_lower_full_preimage(recipe,
        _ProtoReductionEnvironment((), context))
end

function _proto_lower_full_preimage(recipe::_ProtoFullTargetPreimage, env)
    _proto_require_captures(recipe, env)
    gamma = _proto_gamma(env)
    producer = _proto_canonical_source(recipe.producer, env, gamma)
    subset = _proto_canonical_source(recipe.subset, env, gamma)
    signature = SS._formal_map_signature(producer)
    SS._ir_equal(subset, signature.target) || throw(ArgumentError(
        "prototype full-target recipe received a non-full target"))
    return SS.ComprehensionSetTerm(signature.domain, signature.argument_kind,
        SS._phase_g_top_formula(), SS._SET_CALCULUS_SEAL)
end

function _proto_membership(element::SS.FormalTerm, set::SS.FormalTerm;
        context::SS.FormationContext=SS.FormationContext())
    requirement = SS.membership_formula(element, SS._phase_f_ambient(set))
    recipe = _ProtoScopedMembership(element, set, requirement)
    (isempty(_proto_captures(recipe)) && !_proto_has_open_bv(element) &&
        !_proto_has_open_bv(set)) || return recipe
    gamma = SS._available_formation_facts(context, element, set)
    return SS.set_membership_formula(element, set; context=SS.FormationContext(gamma))
end

function _proto_lower_membership(recipe::_ProtoScopedMembership, env)
    _proto_require_captures(recipe, env)
    gamma = _proto_gamma(env)
    element = _proto_canonical_source(recipe.element, env, gamma)
    set = _proto_canonical_source(recipe.set, env, gamma)
    required = SS.membership_formula(element, SS._phase_f_ambient(set))
    SS._ir_equal(required, SS._canonicalize_formula(recipe.requirement,
        _proto_tokens(env), env.gamma)) || throw(ArgumentError(
        "prototype membership requirement changed with its source"))
    facts = SS._available_formation_facts(gamma, element, set)
    SS._check_qualification(facts, required, "prototype bounded membership")
    return SS.set_membership_formula(element, set; context=SS.FormationContext(facts))
end

function _proto_wire(node)
    io = IOBuffer()
    SS._wformal(io, node)
    return take!(io)
end

function _proto_set_digest_bytes(node)
    canonical = SS.canonicalize(node)
    return (_proto_wire(canonical), SS.semantic_digest(canonical))
end

@testset "BIND14 contextual reduction design prototype" begin
    D = SS.ParameterTerm("bind14.prototype.D", SS.SetKind)
    T = SS.ParameterTerm("bind14.prototype.T", SS.SetKind)
    U = SS.ParameterTerm("bind14.prototype.U", SS.SetKind)
    p = SS.ParameterTerm("bind14.prototype.p", SS.ObjectKind)

    # P1: ground identity is still immediate and has existing canonical identity.
    ground_gamma = SS.FormationContext(SS.membership_formula(p, D))
    ground_id = _proto_map_application(SS.identity_map(D), p; context=ground_gamma)
    @test ground_id == p
    @test _proto_set_digest_bytes(ground_id) == _proto_set_digest_bytes(p)

    # A live nominal carrier is captured exactly; Gamma alone does not lower it.
    saved = Ref{Any}()
    SS.forall_in(D; name=:X, kind=SS.SetKind) do X, ctx
        live_gamma = SS.extend_formation_context(ctx, SS.membership_formula(p, X))
        idX = SS.identity_map(X)
        id_recipe = _proto_map_application(idX, p; context=live_gamma)
        @test id_recipe isa _ProtoScopedMapApplication
        @test !SS.is_portable(id_recipe)
        env = _ProtoReductionEnvironment((_ProtoFrame(X.identity, SS.SetKind),),
            live_gamma)
        @test _proto_lower_map_application(id_recipe, env) == p

        # Candidate B also retains a composite producer with an identity child.
        after = SS.formal_total_map("bind14.prototype.after-live", X, T)
        composite_live = SS.compose_maps(after, idX)
        composite_recipe = _proto_map_application(composite_live, p;
            context=live_gamma)
        @test composite_recipe isa _ProtoScopedMapApplication
        @test _proto_lower_map_application(composite_recipe, env) isa SS.MapApplicationTerm

        # P7: an explicit de Bruijn coordinate is checked against its owned kind frame.
        bv0 = SS.BoundVariableTerm(0, SS.ObjectKind)
        bv_gamma = SS.FormationContext(SS.membership_formula(bv0, D))
        bv_recipe = _proto_map_application(SS.identity_map(D), bv0; context=bv_gamma)
        bv_env = _ProtoReductionEnvironment((_ProtoFrame(nothing, SS.ObjectKind),),
            bv_gamma)
        @test _proto_lower_map_application(bv_recipe, bv_env) == bv0

        # The same open-coordinate rule applies to source-erasing set/formula paths.
        bv_set = SS.BoundVariableTerm(0, SS.SetKind)
        bv_map = SS.formal_total_map("bind14.prototype.bv-map", bv_set, T)
        bv_preimage = _proto_full_preimage(bv_map, T)
        @test bv_preimage isa _ProtoFullTargetPreimage
        @test _proto_lower_full_preimage(bv_preimage,
            _ProtoReductionEnvironment((_ProtoFrame(nothing, SS.SetKind),),
                SS.FormationContext())) isa SS.ComprehensionSetTerm
        bv_member_gamma = SS.FormationContext(SS.membership_formula(p, bv_set))
        bv_membership = _proto_membership(p, SS.empty_set(bv_set);
            context=bv_member_gamma)
        @test bv_membership isa _ProtoScopedMembership
        @test _proto_lower_membership(bv_membership,
            _ProtoReductionEnvironment((_ProtoFrame(nothing, SS.SetKind),),
                bv_member_gamma)) isa SS.BottomFormula

        # P10: full-target preimage retains the complete dependent producer until Δ.
        f = SS.formal_total_map("bind14.prototype.f", T, X)
        preimage = _proto_full_preimage(f, X)
        @test preimage isa _ProtoFullTargetPreimage
        lowered_preimage = _proto_lower_full_preimage(preimage,
            _ProtoReductionEnvironment((_ProtoFrame(X.identity, SS.SetKind),), ctx))
        @test lowered_preimage isa SS.ComprehensionSetTerm
        @test SS.is_portable(lowered_preimage)

        # P16: EmptySet membership keeps both element and nominal set ambient.
        empty = SS.empty_set(X)
        member_gamma = SS.extend_formation_context(ctx,
            SS.membership_formula(p, X))
        member_recipe = _proto_membership(p, empty; context=member_gamma)
        @test member_recipe isa _ProtoScopedMembership
        @test _proto_lower_membership(member_recipe,
            _ProtoReductionEnvironment((_ProtoFrame(X.identity, SS.SetKind),),
                member_gamma)) isa SS.BottomFormula

        # Boolean membership delegation reaches the same source-retention gate.
        boolean_empty = SS.union_set(X, SS.empty_set(X), SS.empty_set(X))
        boolean_recipe = _proto_membership(p, boolean_empty; context=member_gamma)
        @test boolean_recipe isa _ProtoScopedMembership
        @test _proto_lower_membership(boolean_recipe,
            _ProtoReductionEnvironment((_ProtoFrame(X.identity, SS.SetKind),),
                member_gamma)) isa SS.OrFormula

        # Relation-expression dispatch is a control: identity truth retains X in
        # the equality context, so the existing formula stays session-local.
        relation_formula = SS.relation_holds_formula(SS.identity_relation(X), p, p;
            context=member_gamma)
        @test relation_formula isa SS.ElementEqualityFormula
        @test !SS.is_portable(relation_formula)

        # P18: nested identity source is recursively retained and lowers inner-first
        # only after the complete exact-capture check.
        inner = _proto_map_application(idX, p; context=member_gamma)
        outer = _proto_map_application(idX, inner; context=member_gamma)
        @test outer isa _ProtoScopedMapApplication
        @test _proto_lower_map_application(outer,
            _ProtoReductionEnvironment((_ProtoFrame(X.identity, SS.SetKind),),
                member_gamma)) == p

        # P8: copies preserve exact opaque token identity and deferred state.
        @test copy(preimage) === preimage
        @test deepcopy(preimage) === preimage
        @test copy(id_recipe) === id_recipe
        @test deepcopy(id_recipe) === id_recipe
        saved[] = (X, ctx, id_recipe, preimage, member_recipe, f, member_gamma)
        SS.MembershipFormula(X, D)
    end
X, oldctx, expired_id, expired_preimage, expired_member, f, expired_member_gamma = saved[]

    # P3/P4: expired source stays nonportable and old Gamma cannot recreate Δ.
    @test !SS.is_portable(expired_id)
    @test_throws ArgumentError _proto_lower_map_application(expired_id,
        _ProtoReductionEnvironment((), oldctx))
    @test_throws ArgumentError _proto_lower_full_preimage(expired_preimage,
        _ProtoReductionEnvironment((), oldctx))
    @test_throws ArgumentError _proto_lower_membership(expired_member,
        _ProtoReductionEnvironment((), expired_member_gamma))

    # P5/P6: equal display names and different display names both use foreign tokens.
    for foreign_name in (:X, :Y)
        @test_throws ArgumentError SS.forall_in(D; name=foreign_name,
                kind=SS.SetKind) do foreign, foreign_ctx
            env = _ProtoReductionEnvironment((_ProtoFrame(foreign.identity,
                SS.SetKind),), foreign_ctx)
            _proto_lower_map_application(expired_id, env)
            SS.MembershipFormula(foreign, D)
        end
    end

    # P9: ground full-target preimage retains canonical bytes and digest.
    ground_map = SS.formal_total_map("bind14.prototype.g", D, T)
    actual_preimage = SS.map_preimage_set(ground_map, T)
    proto_preimage = _proto_full_preimage(ground_map, T)
    @test proto_preimage == actual_preimage
    @test _proto_set_digest_bytes(proto_preimage) == _proto_set_digest_bytes(actual_preimage)

    # P12: ordinary non-full preimage remains source-retaining as before.
    nonfull = SS.map_preimage_set(f, SS.empty_set(X))
    @test !SS.is_portable(nonfull)
    @test_throws ArgumentError SS.canonicalize(nonfull)

    # P13/P14: composite intermediate and partial declared source survive in map.
    partial = SS.formal_map("bind14.prototype.partial", X, T, U)
    composite = SS.compose_maps(SS.formal_total_map("bind14.prototype.after", X, T), f)
    for source_map in (partial, composite)
        recipe = _proto_full_preimage(source_map, SS.map_target(source_map))
        @test recipe isa _ProtoFullTargetPreimage
        @test_throws ArgumentError _proto_lower_full_preimage(recipe,
            _ProtoReductionEnvironment((), oldctx))
    end

    # P15/P17: ground EmptySet reduces; nominal ambient cannot disappear on saved Γ.
    @test _proto_membership(p, SS.empty_set(D); context=ground_gamma) isa SS.BottomFormula
    @test expired_member.requirement isa SS.MembershipFormula

    # Formal-map control and composite-with-identity control.
    formal = SS.formal_total_map("bind14.prototype.h", D, T)
    formal_app = _proto_map_application(formal, p; context=ground_gamma)
    @test formal_app isa SS.MapApplicationTerm
    composite_ground = SS.compose_maps(formal, SS.identity_map(D))
    composite_app = _proto_map_application(composite_ground, p; context=ground_gamma)
    @test composite_app isa SS.MapApplicationTerm

    # P19/P20/P21/P22: structural and formation readiness is independent of captures.
    a = SS.ParameterTerm("bind14.prototype.a", SS.ObjectKind)
    map_a = SS.formal_total_map("bind14.prototype.map-a", T, U)
    a_fact = SS.FormationContext(SS.membership_formula(a, T))
    child = SS.apply_term(map_a, a; context=a_fact)
    @test_throws ArgumentError _proto_map_application(SS.identity_map(U), child)
    ready_child = _proto_map_application(SS.identity_map(U), child; context=a_fact)
    @test ready_child == child
    missing_fact_recipe = _ProtoScopedMapApplication(SS.identity_map(D), p,
        SS.membership_formula(p, D), SS.ObjectKind)
    @test isempty(_proto_captures(missing_fact_recipe))
    @test_throws ArgumentError _proto_lower_map_application(missing_fact_recipe,
        _ProtoReductionEnvironment((), SS.FormationContext()))

    # P22: substitution can remove the only nominal capture, but the rebuilt
    # requirement is still syntax and cannot authorize reduction by itself.
    substitution_gamma = Ref{Any}()
    SS.forall_in(D; name=:z, kind=SS.ObjectKind) do z, zctx
        open_recipe = _proto_map_application(SS.identity_map(D), z; context=zctx)
        closed_recipe = _proto_substitute_term(open_recipe, z, p)
        @test !isempty(_proto_captures(open_recipe))
        @test isempty(_proto_captures(closed_recipe))
        @test closed_recipe.requirement == SS.membership_formula(p, D)
        @test_throws ArgumentError _proto_lower_map_application(closed_recipe,
            _ProtoReductionEnvironment((), SS.FormationContext()))
        SS.MembershipFormula(z, D)
    end

    # P23: a structural child cannot be hidden by an identity reduction.
    malformed_child = SS.apply_term(map_a, a; context=a_fact)
    @test_throws ArgumentError _proto_map_application(SS.identity_map(U), malformed_child)

    # P24: the three source-erasure surfaces share the same exact-frame gate.
    @test expired_id.producer isa SS.IdentityMapTerm
    @test expired_preimage.producer isa SS.FormalMapSymbol
    @test expired_member.set isa SS.EmptySetTerm
end
