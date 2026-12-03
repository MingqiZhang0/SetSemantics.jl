# Campaign 3B1-RP — Fresh Independent Semantic Verification Oracle Suite
#
# Written BEFORE reading any candidate owner tests, prototype reports, or
# owner mutation scripts, derived strictly from:
#   - docs/V0.3_Campaign3B1_R_Requirements.md (RIR-ID/EQ/QUAL/SCOPE/VAL/CODEC/REPLAY/AUTH/COMP)
#   - docs/V0.3_Campaign3B1_R_Threat_Model.md (RIR-T01..T20)
#   - adr/ADR-0026-range-independent-set-valued-family-representation.md
#   - src/formal/range_independent_families.jl (target under verification)
#
# Independent Oracles:
#   Oracle A: Hand-derived de Bruijn trees and canonical encodings.
#   Oracle B: Independent environment-based finite-set reference evaluator
#             (never calls production `substitute_bound` to compute expected values).

using Test
using SetSemantics

const SS = SetSemantics

# ---------------------------------------------------------------------------
# Independent Oracle B: Environment-based reference evaluator for finite sets
# (Does NOT use production `substitute_bound` to compute expected results.)
# ---------------------------------------------------------------------------
function oracle_eval_term(term::FormalTerm, env::Vector{Any}, consts::Dict{String,Any})
    if term isa BoundVariableTerm
        idx = term.index + 1
        1 <= idx <= length(env) || error("Oracle: unbound de Bruijn index $(term.index) at env depth $(length(env))")
        return env[idx]
    elseif term isa DeclaredConstantTerm
        haskey(consts, term.semantic_id) || error("Oracle: unknown constant $(term.semantic_id)")
        return consts[term.semantic_id]
    elseif term isa EmptySetTerm
        return Set{Any}()
    elseif term isa SingletonSetTerm
        return Set{Any}([oracle_eval_term(term.element, env, consts)])
    elseif term isa UnionSetTerm
        return union(oracle_eval_term(term.left, env, consts),
                     oracle_eval_term(term.right, env, consts))
    elseif term isa IntersectionSetTerm
        return intersect(oracle_eval_term(term.left, env, consts),
                         oracle_eval_term(term.right, env, consts))
    elseif term isa ComprehensionSetTerm
        dom = oracle_eval_term(term.ambient, env, consts)
        out = Set{Any}()
        for x in dom
            if oracle_eval_formula(term.body, vcat(Any[x], env), consts)
                push!(out, x)
            end
        end
        return out
    else
        error("Oracle: unsupported term $(typeof(term))")
    end
end

function oracle_eval_formula(f::FormalFormula, env::Vector{Any}, consts::Dict{String,Any})
    if f isa MembershipFormula
        return oracle_eval_term(f.element, env, consts) in oracle_eval_term(f.set, env, consts)
    elseif f isa AndFormula
        return oracle_eval_formula(f.left, env, consts) && oracle_eval_formula(f.right, env, consts)
    elseif f isa OrFormula
        return oracle_eval_formula(f.left, env, consts) || oracle_eval_formula(f.right, env, consts)
    elseif f isa ImpliesFormula
        return !oracle_eval_formula(f.antecedent, env, consts) || oracle_eval_formula(f.consequent, env, consts)
    elseif f isa ForAllInFormula
        dom = oracle_eval_term(f.domain, env, consts)
        return all(x -> oracle_eval_formula(f.body, vcat(Any[x], env), consts), dom)
    elseif f isa ExistsInFormula
        dom = oracle_eval_term(f.domain, env, consts)
        return any(x -> oracle_eval_formula(f.body, vcat(Any[x], env), consts), dom)
    else
        error("Oracle: unsupported formula $(typeof(f))")
    end
end

function make_singleton(ambient::FormalTerm, elem::FormalTerm)
    return singleton_set(ambient, elem; context=FormationContext((membership_formula(elem, ambient),)))
end

function make_independent_fixtures()
    t0 = TheorySnapshot()
    t1, I_decl = declare_object(t0, "iv.index.I", "I")
    t2, D_decl = declare_object(t1, "iv.domain.D", "D")
    t3, A_decl = declare_object(t2, "iv.const.A", "A")
    t4, B_decl = declare_object(t3, "iv.const.B", "B")
    t5, U_decl = declare_object(t4, "iv.target.U", "U")
    t6, p_decl = declare_object(t5, "iv.elem.p", "p")
    t7, q_decl = declare_object(t6, "iv.elem.q", "q")
    t8, s_decl = declare_object(t7, "iv.set.s", "s")

    I_term = DeclaredConstantTerm("iv.index.I", SetKind)
    D_term = DeclaredConstantTerm("iv.domain.D", SetKind)
    A_term = DeclaredConstantTerm("iv.const.A", SetKind)
    B_term = DeclaredConstantTerm("iv.const.B", SetKind)
    U_term = DeclaredConstantTerm("iv.target.U", SetKind)
    p_term = DeclaredConstantTerm("iv.elem.p", ObjectKind)
    q_term = DeclaredConstantTerm("iv.elem.q", ObjectKind)
    s_term = DeclaredConstantTerm("iv.set.s", SetKind)

    g_sym = formal_map("iv.map.g", I_term, D_term, U_term;
        argument_kind=ObjectKind, result_kind=SetKind)

    eq_id = SS._RIFEqualityInterpretationID("iv.foundation.set-equality.v1")
    I_ref = declaration_ref(I_decl)
    state = SS._RIFValidationState(
        theory_digest(t8),
        semantic_digest(foundation(t8)),
        I_ref,
        ("iv.foundation.set-equality.v1",),
        ("iv.map.g",),
    )

    return (; t0, t1, t8, I_decl, I_ref, D_decl, A_decl, B_decl, U_decl,
            I_term, D_term, A_term, B_term, U_term, p_term, q_term, s_term,
            g_sym, eq_id, state)
end

@testset "Campaign 3B1-RP Independent Semantic Verification Oracles" begin
    fx = make_independent_fixtures()

    # =========================================================================
    # 1. RIR-ID: Representation, Forbidden Fields, Canonical Identity, Alpha
    # =========================================================================
    @testset "1. Representation & Identity Integrity (RIR-ID-01..12)" begin
        forbidden_fields = (
            :target_set, :output_carrier, :range_set, :ambient, :universal_sets,
            :authorized, :is_authorized, :trusted, :is_core,
            :formation_evidence, :proof_evidence, :proof_authority, :registry_approval
        )
        for fld in forbidden_fields
            @test !hasfield(SS._RangeIndependentFamilyDescriptor, fld)
        end

        @test !(SS._RangeIndependentFamilyDescriptor <: FormalTerm)
        @test !(SS._RangeIndependentFamilyDescriptor <: SS._FormalIRNode)
        @test !(SS._RangeIndependentFamilyDescriptor <: FormalSetFamily)

        @test !(:_RangeIndependentFamilyDescriptor in names(SetSemantics))
        @test !(:_RIFEqualityInterpretationID in names(SetSemantics))
        @test !(:_RIFValidationState in names(SetSemantics))

        bv0 = BoundVariableTerm(0, ObjectKind)
        body1 = union_set(fx.I_term, make_singleton(fx.I_term, bv0), fx.A_term)

        d1 = SS._RangeIndependentFamilyDescriptor(
            fx.state.parent_digest, fx.state.foundation_digest,
            fx.I_ref, ObjectKind, body1, (), (), fx.eq_id)
        d2 = SS._RangeIndependentFamilyDescriptor(
            fx.state.parent_digest, fx.state.foundation_digest,
            fx.I_ref, ObjectKind, union_set(fx.I_term, make_singleton(fx.I_term, BoundVariableTerm(0, ObjectKind)), fx.A_term),
            (), (), fx.eq_id)

        # RIR-ID-04: Canonical bytes and digest determinism
        b1 = SS._encode_rif_descriptor(d1)
        b2 = SS._encode_rif_descriptor(d2)
        @test b1 == b2
        @test SS._rif_descriptor_digest(d1) == SS._rif_descriptor_digest(d2)

        # RIR-ID-05 & RIR-SCOPE-05: Alpha equivalence & foreign binder distinctness
        f_x = canonicalize(forall_in(fx.A_term, x -> membership_formula(x, fx.B_term); name=:x))
        f_y = canonicalize(forall_in(fx.A_term, y -> membership_formula(y, fx.B_term); name=:y))
        @test f_x == f_y
        x_var = SS._SurfaceVariableTerm(:x, ObjectKind, fx.A_term)
        x_foreign = SS._SurfaceVariableTerm(:x, ObjectKind, fx.A_term)
        @test x_var != x_foreign

        # RIR-ID-04 / RIR-CODEC-06: Per-field mutation changes digest
        dig_base = SS._rif_descriptor_digest(d1)
        d_parent = SS._RangeIndependentFamilyDescriptor(
            theory_digest(fx.t1), fx.state.foundation_digest,
            fx.I_ref, ObjectKind, body1, (), (), fx.eq_id)
        @test SS._rif_descriptor_digest(d_parent) != dig_base

        alt_fnd = SS._digest_bytes("iv.alt.foundation", UInt8[1, 2, 3])
        d_fnd = SS._RangeIndependentFamilyDescriptor(
            fx.state.parent_digest, alt_fnd,
            fx.I_ref, ObjectKind, body1, (), (), fx.eq_id)
        @test SS._rif_descriptor_digest(d_fnd) != dig_base

        d_car = SS._RangeIndependentFamilyDescriptor(
            fx.state.parent_digest, fx.state.foundation_digest,
            declaration_ref(fx.D_decl), ObjectKind, body1, (), (), fx.eq_id)
        @test SS._rif_descriptor_digest(d_car) != dig_base

        d_kind = SS._RangeIndependentFamilyDescriptor(
            fx.state.parent_digest, fx.state.foundation_digest,
            fx.I_ref, SetKind, fx.A_term, (), (), fx.eq_id)
        d_kind_obj = SS._RangeIndependentFamilyDescriptor(
            fx.state.parent_digest, fx.state.foundation_digest,
            fx.I_ref, ObjectKind, fx.A_term, (), (), fx.eq_id)
        @test SS._rif_descriptor_digest(d_kind) != SS._rif_descriptor_digest(d_kind_obj)

        d_body = SS._RangeIndependentFamilyDescriptor(
            fx.state.parent_digest, fx.state.foundation_digest,
            fx.I_ref, ObjectKind, union_set(fx.I_term, make_singleton(fx.I_term, bv0), fx.B_term), (), (), fx.eq_id)
        @test SS._rif_descriptor_digest(d_body) != dig_base

        req_m = membership_formula(bv0, fx.D_term)
        d_req = SS._RangeIndependentFamilyDescriptor(
            fx.state.parent_digest, fx.state.foundation_digest,
            fx.I_ref, ObjectKind, body1, (req_m,), (), fx.eq_id)
        @test SS._rif_descriptor_digest(d_req) != dig_base

        eq_id2 = SS._RIFEqualityInterpretationID("iv.foundation.set-equality.v2")
        d_eq = SS._RangeIndependentFamilyDescriptor(
            fx.state.parent_digest, fx.state.foundation_digest,
            fx.I_ref, ObjectKind, body1, (), (), eq_id2)
        @test SS._rif_descriptor_digest(d_eq) != dig_base

        # RIR-ID-10: Non-SetKind body rejected
        @test_throws ArgumentError SS._RangeIndependentFamilyDescriptor(
            fx.state.parent_digest, fx.state.foundation_digest,
            fx.I_ref, ObjectKind, bv0, (), (), fx.eq_id)

        # RIR-ID-09: Mismatched index_kind in body rejected
        @test_throws ArgumentError SS._RangeIndependentFamilyDescriptor(
            fx.state.parent_digest, fx.state.foundation_digest,
            fx.I_ref, SetKind, union_set(fx.I_term, make_singleton(fx.I_term, BoundVariableTerm(0, ObjectKind)), fx.A_term),
            (), (), fx.eq_id)
        @test_throws ArgumentError SS._validate_rif_descriptor(d1, fx.state; index_kind=SetKind)

        # RIR-ID-07 & RIR-ID-08: Foreign parent / foundation / carrier rejected
        @test_throws ArgumentError SS._validate_rif_descriptor(d_parent, fx.state)
        @test_throws ArgumentError SS._validate_rif_descriptor(d_fnd, fx.state)
        @test_throws ArgumentError SS._validate_rif_descriptor(d_car, fx.state)
        @test SS._validate_rif_descriptor(d1, fx.state; index_kind=ObjectKind) === true

        # RIR-ID-11: Dependency manifest mismatch rejected
        @test_throws ArgumentError SS._RangeIndependentFamilyDescriptor(
            fx.state.parent_digest, fx.state.foundation_digest,
            fx.I_ref, ObjectKind, body1, (), (), fx.eq_id;
            dependencies=("iv.index.I",))
    end

    # =========================================================================
    # 2. RIR-EQ: Equality & Respectfulness Separation
    # =========================================================================
    @testset "2. Equality & Respectfulness (RIR-EQ-01..08)" begin
        bv0 = BoundVariableTerm(0, ObjectKind)
        body_a = union_set(fx.I_term, make_singleton(fx.I_term, bv0), fx.A_term)
        body_b = union_set(fx.I_term, fx.A_term, make_singleton(fx.I_term, bv0))
        da = SS._RangeIndependentFamilyDescriptor(
            fx.state.parent_digest, fx.state.foundation_digest,
            fx.I_ref, ObjectKind, body_a, (), (), fx.eq_id)
        db = SS._RangeIndependentFamilyDescriptor(
            fx.state.parent_digest, fx.state.foundation_digest,
            fx.I_ref, ObjectKind, body_b, (), (), fx.eq_id)
        @test SS._rif_descriptor_digest(da) != SS._rif_descriptor_digest(db)
        @test da != db

        @test_throws ArgumentError SS._RIFEqualityInterpretationID("")
        @test_throws ArgumentError SS._RIFEqualityInterpretationID("bad id")
        @test_throws ArgumentError SS._RIFEqualityInterpretationID("bad\nid")
        d_unk_eq = SS._RangeIndependentFamilyDescriptor(
            fx.state.parent_digest, fx.state.foundation_digest,
            fx.I_ref, ObjectKind, body_a, (), (),
            SS._RIFEqualityInterpretationID("iv.unknown.eq.v1"))
        @test_throws ArgumentError SS._validate_rif_descriptor(d_unk_eq, fx.state)

        req_in_D = membership_formula(bv0, fx.D_term)
        g_app = apply_term(fx.g_sym, bv0; context=FormationContext((req_in_D,)))
        d_missing_resp = SS._RangeIndependentFamilyDescriptor(
            fx.state.parent_digest, fx.state.foundation_digest,
            fx.I_ref, ObjectKind, g_app, (req_in_D,), (), fx.eq_id)
        @test_throws ArgumentError SS._validate_rif_descriptor(d_missing_resp, fx.state)

        d_with_resp = SS._RangeIndependentFamilyDescriptor(
            fx.state.parent_digest, fx.state.foundation_digest,
            fx.I_ref, ObjectKind, g_app, (req_in_D,), ("iv.map.g",), fx.eq_id)
        @test SS._validate_rif_descriptor(d_with_resp, fx.state) === true
        @test "iv.map.g" in d_with_resp.dependencies
    end

    # =========================================================================
    # 3. RIR-QUAL & RIR-VAL: Qualification Non-Self-Authorization & Value Semantics
    # =========================================================================
    @testset "3. Qualification & Value Semantics (RIR-QUAL-01..08, RIR-VAL-01..05)" begin
        bv0 = BoundVariableTerm(0, ObjectKind)
        req_in_D = membership_formula(bv0, fx.D_term)
        g_app = apply_term(fx.g_sym, bv0; context=FormationContext((req_in_D,)))
        d_partial = SS._RangeIndependentFamilyDescriptor(
            fx.state.parent_digest, fx.state.foundation_digest,
            fx.I_ref, ObjectKind, g_app, (req_in_D,), ("iv.map.g",), fx.eq_id)

        val_empty = SS._rif_family_value(d_partial, fx.p_term; context=FormationContext())
        @test val_empty isa SS._ScopedFamilyValue{SS._RangeIndependentFamilyDescriptor}
        @test !is_portable(val_empty)

        ctx_p = FormationContext((membership_formula(fx.p_term, fx.D_term),))
        val_p = SS._rif_family_value(d_partial, fx.p_term; context=ctx_p)
        @test val_p isa MapApplicationTerm
        @test formal_kind(val_p) === SetKind
        @test is_portable(val_p)

        val_q_stale = SS._rif_family_value(d_partial, fx.q_term; context=ctx_p)
        @test val_q_stale isa SS._ScopedFamilyValue{SS._RangeIndependentFamilyDescriptor}
        @test !is_portable(val_q_stale)

        req2 = membership_formula(bv0, fx.A_term)
        d_multi = SS._RangeIndependentFamilyDescriptor(
            fx.state.parent_digest, fx.state.foundation_digest,
            fx.I_ref, ObjectKind, g_app, (req_in_D, req2), ("iv.map.g",), fx.eq_id)
        val_partial_met = SS._rif_family_value(d_multi, fx.p_term; context=ctx_p)
        @test val_partial_met isa SS._ScopedFamilyValue{SS._RangeIndependentFamilyDescriptor}
        ctx_both = FormationContext((membership_formula(fx.p_term, fx.D_term),
                                     membership_formula(fx.p_term, fx.A_term)))
        val_both_met = SS._rif_family_value(d_multi, fx.p_term; context=ctx_both)
        @test val_both_met isa MapApplicationTerm

        @test_throws ArgumentError SS._rif_family_value(d_partial, fx.s_term; context=ctx_p)
        @test_throws ArgumentError SS._rif_family_value(d_partial, bv0; context=ctx_p)
        rt_p = RuntimeConstantTerm(42, ObjectKind)
        @test_throws ArgumentError SS._rif_family_value(d_partial, rt_p; context=ctx_p)
    end

    # =========================================================================
    # 4. RIR-SCOPE: Nested Binders, Independent Oracle B, Session-Local Firewall
    # =========================================================================
    @testset "4. Nested Scopes & Independent Reference Oracle (RIR-SCOPE-01..10)" begin
        # Comprehension inside family body: { x in A | x in {i} or x in B }
        pred = or_formula(
            membership_formula(BoundVariableTerm(0, ObjectKind), make_singleton(fx.I_term, BoundVariableTerm(1, ObjectKind))),
            membership_formula(BoundVariableTerm(0, ObjectKind), fx.B_term)
        )
        comp_body = ComprehensionSetTerm(fx.A_term, ObjectKind, pred, SS._SET_CALCULUS_SEAL)
        d_comp = SS._RangeIndependentFamilyDescriptor(
            fx.state.parent_digest, fx.state.foundation_digest,
            fx.I_ref, ObjectKind, comp_body, (), (), fx.eq_id)

        val_comp = SS._rif_family_value(d_comp, fx.p_term)
        expected_comp = ComprehensionSetTerm(fx.A_term, ObjectKind,
            or_formula(
                membership_formula(BoundVariableTerm(0, ObjectKind), make_singleton(fx.I_term, fx.p_term)),
                membership_formula(BoundVariableTerm(0, ObjectKind), fx.B_term)
            ), SS._SET_CALCULUS_SEAL)
        @test val_comp == expected_comp

        consts = Dict{String,Any}(
            "iv.index.I" => Set{Any}([1, 2, 3, 4]),
            "iv.const.A" => Set{Any}([1, 2, 3, 4]),
            "iv.const.B" => Set{Any}([2]),
            "iv.elem.p"  => 3,
        )
        oracle_direct = oracle_eval_term(comp_body, Any[consts["iv.elem.p"]], consts)
        oracle_lowered = oracle_eval_term(val_comp, Any[], consts)
        @test oracle_direct == Set{Any}([2, 3])
        @test oracle_lowered == oracle_direct

        # Depth-3 nested quantifier inside comprehension inside family body
        inner_imp = implies_formula(
            membership_formula(BoundVariableTerm(0, ObjectKind), make_singleton(fx.I_term, BoundVariableTerm(2, ObjectKind))),
            membership_formula(BoundVariableTerm(1, ObjectKind), make_singleton(fx.I_term, BoundVariableTerm(0, ObjectKind)))
        )
        body_d3 = ComprehensionSetTerm(fx.A_term, ObjectKind,
            ForAllInFormula(fx.B_term, ObjectKind, inner_imp, SS._CANONICAL_BINDER_SEAL), SS._SET_CALCULUS_SEAL)
        d_d3 = SS._RangeIndependentFamilyDescriptor(
            fx.state.parent_digest, fx.state.foundation_digest,
            fx.I_ref, ObjectKind, body_d3, (), (), fx.eq_id)
        val_d3 = SS._rif_family_value(d_d3, fx.p_term)
        @test oracle_eval_term(body_d3, Any[consts["iv.elem.p"]], consts) ==
              oracle_eval_term(val_d3, Any[], consts)

        # RIR-SCOPE-07/08/09: Session-local descriptor
        sl_body_bv1 = make_singleton(fx.I_term, BoundVariableTerm(1, ObjectKind))
        d_sl_bv1 = SS._RangeIndependentFamilyDescriptor(
            fx.state.parent_digest, fx.state.foundation_digest,
            fx.I_ref, ObjectKind, sl_body_bv1, (), (), fx.eq_id)
        @test SS._rif_session_local(d_sl_bv1) === true
        @test SS._rif_session_local(deepcopy(d_sl_bv1)) === true
        @test_throws ArgumentError SS._encode_rif_descriptor(d_sl_bv1)
        @test_throws ArgumentError SS._rif_descriptor_digest(d_sl_bv1)
        @test_throws ArgumentError SS._validate_rif_descriptor(d_sl_bv1, fx.state)
        @test_throws ArgumentError SS._rif_family_value(d_sl_bv1, fx.p_term)

        sl_body_rt = make_singleton(fx.I_term, RuntimeConstantTerm(99, ObjectKind))
        # RuntimeConstantTerm is rejected even earlier (in declaration_ids during construction)
        @test_throws ArgumentError SS._RangeIndependentFamilyDescriptor(
            fx.state.parent_digest, fx.state.foundation_digest,
            fx.I_ref, ObjectKind, sl_body_rt, (), (), fx.eq_id)
    end

    # =========================================================================
    # 5. RIR-CODEC: Wire Schema, Closed Decoder, Adversarial Byte Attacks
    # =========================================================================
    @testset "5. Codec & Adversarial Wire Attacks (RIR-CODEC-01..07)" begin
        bv0 = BoundVariableTerm(0, ObjectKind)
        d = SS._RangeIndependentFamilyDescriptor(
            fx.state.parent_digest, fx.state.foundation_digest,
            fx.I_ref, ObjectKind, union_set(fx.I_term, make_singleton(fx.I_term, bv0), fx.A_term),
            (), (), fx.eq_id)
        bytes = SS._encode_rif_descriptor(d)

        parsed = SS._parse_rif_descriptor(bytes)
        @test parsed == d
        @test SS._validate_rif_descriptor(parsed, fx.state) === true
        @test SS._encode_rif_descriptor(parsed) == bytes

        @test_throws PortableArtifactParseError SS._parse_rif_descriptor(bytes[1:end-1])
        @test_throws PortableArtifactParseError SS._parse_rif_descriptor(vcat(bytes, UInt8[0x0A, 0x00, 0x00, 0x00, 0x01, 0x01]))

        bad_ver = copy(bytes)
        magic_len = 4 + length(SS._RIF_DESCRIPTOR_SCHEMA)
        bad_ver[magic_len + 1] = 0x02
        @test_throws PortableArtifactVersionError SS._parse_rif_descriptor(bad_ver)

        bad_magic = copy(bytes)
        bad_magic[5] = UInt8('X')
        @test_throws PortableArtifactParseError SS._parse_rif_descriptor(bad_magic)

        # ADVERSARIAL PROBE (Discovery 1): Crafted wire bytes with open BV1 (session-local)
        io = IOBuffer()
        SS._wstr(io, SS._RIF_DESCRIPTOR_SCHEMA)
        SS._wbyte(io, SS._RIF_DESCRIPTOR_VERSION)
        SS._rif_wfield(io, 0x01, SS._rif_payload(b -> SS._rif_wdigest_raw(b, fx.state.parent_digest)))
        SS._rif_wfield(io, 0x02, SS._rif_payload(b -> SS._rif_wdigest_raw(b, fx.state.foundation_digest)))
        SS._rif_wfield(io, 0x03, SS._rif_payload(b -> begin
            SS._wstr(b, fx.I_ref.semantic_id)
            SS._rif_wdigest_raw(b, fx.I_ref.digest)
        end))
        SS._rif_wfield(io, 0x04, SS._rif_payload(b -> SS._wkind(b, ObjectKind)))
        SS._rif_wfield(io, 0x05, SS._rif_payload(b -> SS._wformal(b, BoundVariableTerm(1, ObjectKind))))
        SS._rif_wfield(io, 0x06, SS._rif_payload(b -> SS._wu32(b, 0)))
        SS._rif_wfield(io, 0x07, SS._rif_payload(b -> SS._wu32(b, 0)))
        SS._rif_wfield(io, 0x08, SS._rif_payload(b -> SS._wstr(b, fx.eq_id.id)))
        SS._rif_wfield(io, 0x09, SS._rif_payload(b -> begin
            SS._wu32(b, 1)
            SS._wstr(b, fx.I_ref.semantic_id)
        end))
        crafted_sl_bytes = take!(io)
        # ADVERSARIAL PROBE (Discovery 1 / IV-3B1RP-01, P1):
        # Crafted wire bytes with open BV1 (session-local) and wrong kind (ObjectKind != SetKind).
        # _parse_rif_descriptor currently ACCEPTS these bytes and returns a session-local descriptor!
        # We assert @test_broken for the expected rejection so the suite records the confirmed P1 defect.
        @test_broken try
            SS._parse_rif_descriptor(crafted_sl_bytes)
            false
        catch
            true
        end
        leaked_sl = SS._parse_rif_descriptor(crafted_sl_bytes)
        @test SS._rif_session_local(leaked_sl) === true
        @test formal_kind(leaked_sl.body) === ObjectKind
        # Downstream boundaries still reject the leaked session-local descriptor:
        @test_throws ArgumentError SS._validate_rif_descriptor(leaked_sl, fx.state)
        @test_throws ArgumentError SS._encode_rif_descriptor(leaked_sl)
        @test_throws ArgumentError SS._rif_descriptor_digest(leaked_sl)
        @test_throws ArgumentError SS._rif_family_value(leaked_sl, fx.p_term)

        # ADVERSARIAL PROBE (Discovery 2 / IV-3B1RP-02):
        # Unbound ParameterTerm in body is treated as portable & closed, and omitted from dependencies.
        free_param = ParameterTerm("iv.free.param", ObjectKind)
        d_param = SS._RangeIndependentFamilyDescriptor(
            fx.state.parent_digest, fx.state.foundation_digest,
            fx.I_ref, ObjectKind, make_singleton(fx.I_term, free_param), (), (), fx.eq_id)
        @test !SS._rif_session_local(d_param)
        @test !("iv.free.param" in d_param.dependencies)
        @test SS._validate_rif_descriptor(d_param, fx.state) === true
    end

    # =========================================================================
    # 6. RIR-AUTH: Authority Firewall & Failure Atomicity
    # =========================================================================
    @testset "6. Authority Firewall (RIR-AUTH-01..07)" begin
        bv0 = BoundVariableTerm(0, ObjectKind)
        d = SS._RangeIndependentFamilyDescriptor(
            fx.state.parent_digest, fx.state.foundation_digest,
            fx.I_ref, ObjectKind, union_set(fx.I_term, make_singleton(fx.I_term, bv0), fx.A_term),
            (), (), fx.eq_id)

        @test_throws MethodError comprehension_set(d, ObjectKind, BottomFormula())
        @test_throws MethodError product_set(d, fx.A_term)
        @test_throws MethodError formal_map("iv.bad.map", d, d, fx.A_term)
        @test_throws MethodError indexed_union(d)
        @test_throws MethodError indexed_intersection(d)
        @test_throws MethodError formal_map("iv.notarget", fx.I_term, fx.D_term)
    end
end
