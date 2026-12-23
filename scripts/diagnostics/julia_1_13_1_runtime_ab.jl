# Julia 1.13.0 vs 1.13.1 runtime A/B migration harness (migration-only diagnostic).
#
# Builds a fixed set of deterministic semantic fixtures from existing repo
# constructions (scripts/diagnostics/fp3b001_*.jl, scripts/hardening/bind13_*.jl,
# iv02101_ground_compatibility.jl, bind11_mutation_signature.jl, and the
# test/hardening/bind1x/fp3b001 owners) and emits byte-identical reports on both
# runtimes. The only expected cross-runtime difference is the HEADER line, which
# records VERSION and is normalized by the caller.
#
# Modes:
#   fixtures <outfile>          write one FIXTURE|... record per line (sorted by id)
#   encode <fixture_id> <file>  write canonical portable bytes (raw) for the fixture
#   decode <fixture_id> <file>  read bytes, replay, verify against local rebuild
#
# Canonical-byte caveat: there is no public per-term encoder. Canonical bytes
# are produced with the internal writer SetSemantics._wformal into an IOBuffer
# (the same path used by scripts/hardening/bind13_canonical_oracle.jl,
# bind11_mutation_signature.jl and test/hardening/bind11_normalization.jl).
# _wformal writes explicit stable tags with fixed-width big-endian integers and
# length-prefixed UTF-8 strings, so its output is deterministic by construction;
# it refuses non-portable (session-local) nodes, which matches the repo contract
# that private scoped recipes must not be encoded. Decoding uses the internal
# SetSemantics._rformal/SetSemantics._reader with ReplayLimits, the same replay
# path the hardening tests pin. Base.hash is never used.
#
# FormalSetFamily is not a _FormalIRNode, so _wformal does not cover it. Its
# canonical bytes use the same component decomposition as
# semantic_digest(::FormalSetFamily) (index_set, index_kind, ambient,
# element_kind, body): three big-endian-length-framed _wformal payloads followed
# by the two SetSemantics._wkind kind bytes. Decoding reconstructs the family
# with the sealed internal constructor.

using SetSemantics
using SHA

const SS = SetSemantics

# ---------------------------------------------------------------------------
# Fixture builders: one representative deterministic construction per id,
# mirrored from the owning scripts/tests named above.
# ---------------------------------------------------------------------------

function build_ground_forall()
    # fp3b001_compat_probe.jl C1
    L = DeclaredConstantTerm("FP3B001.C.L", SetKind)
    Sets = DeclaredConstantTerm("FP3B001.C.Sets", SetKind)
    forall_in(L; name=:a) do x, c
        forall_in(Sets; name=:b, context=c) do y
            membership_formula(y, Sets)
        end
    end
end

function build_ground_exists()
    # fp3b001_compat_probe.jl C5
    L = DeclaredConstantTerm("FP3B001.C.L", SetKind)
    Sets = DeclaredConstantTerm("FP3B001.C.Sets", SetKind)
    forall_in(L; name=:a) do x, c
        exists_in(Sets; name=:b, context=c) do y
            membership_formula(y, Sets)
        end
    end
end

function build_ground_comprehension()
    # fp3b001_compat_probe.jl C3
    Sets = DeclaredConstantTerm("FP3B001.C.Sets", SetKind)
    comprehension_set(Sets) do s
        membership_formula(s, Sets)
    end
end

function build_ground_set_family()
    # fp3b001_compat_probe.jl C4
    L = DeclaredConstantTerm("FP3B001.C.L", SetKind)
    Sets = DeclaredConstantTerm("FP3B001.C.Sets", SetKind)
    J = formal_total_map("FP3B001.C.J", L, Sets; result_kind=SetKind)
    set_family(L, Sets) do i, ic
        map_apply_term(J, i; context=ic)
    end
end

function build_ground_map_application()
    # iv02101_ground_compatibility.jl MAP_APPLICATION
    D = ParameterTerm("iv02101.compat.D", SetKind)
    E = ParameterTerm("iv02101.compat.E", SetKind)
    pE = ParameterTerm("iv02101.compat.pE", ObjectKind)
    ctx = FormationContext(membership_formula(pE, E))
    m = formal_total_map("iv02101.compat.m", E, D)
    map_apply_term(m, pE; context=ctx)
end

function build_ground_pair()
    # bind13_canonical_oracle.jl pair
    D = DeclaredConstantTerm("bind13.oracle.D", SetKind)
    T = DeclaredConstantTerm("bind13.oracle.T", SetKind)
    p = ParameterTerm("bind13.oracle.p", ObjectKind)
    q = ParameterTerm("bind13.oracle.q", ObjectKind)
    ctx = FormationContext(membership_formula(p, D), membership_formula(q, T))
    f = formal_total_map("bind13.oracle.f", D, T)
    app = apply_term(f, p; context=ctx)
    pair_term(product_set(T, T), app, q; context=ctx)
end

function build_full_target_preimage()
    # bind14_contextual_reduction.jl full-target preimage shortcut
    D = DeclaredConstantTerm("bind14.owner.D", SetKind)
    S = DeclaredConstantTerm("bind14.owner.S", SetKind)
    T = DeclaredConstantTerm("bind14.owner.T", SetKind)
    partial = formal_map("bind14.owner.partial", S, D, T)
    map_preimage_set(partial, T)
end

function build_emptyset_membership()
    # bind14_contextual_reduction.jl empty-set membership reduction
    D = DeclaredConstantTerm("bind14.owner.D", SetKind)
    p = ParameterTerm("bind14.owner.p", ObjectKind)
    ctx = FormationContext(membership_formula(p, D))
    set_membership_formula(p, empty_set(D); context=ctx)
end

function build_bind11_zero_capture()
    # bind11_normalization.jl "capture elimination restores comprehension semantics"
    D = DeclaredConstantTerm("binder.bind11.D", SetKind)
    P = ParameterTerm("binder.bind11.p", ObjectKind)
    Q = ParameterTerm("binder.bind11.q", ObjectKind)
    ctx = FormationContext(membership_formula(P, D), membership_formula(Q, D))
    captured = Ref{Any}()
    forall_in(D; name=:captured) do z, zctx
        recipe = comprehension_set(D; context=zctx) do x, xctx
            element_equality_formula(D, x, z; formation_context=xctx)
        end
        captured[] = substitute_term(recipe, z, P)
        BottomFormula()
    end
    membership = set_membership_formula(Q, captured[]; context=ctx)
    canonicalize(membership; context=ctx)
end

function build_bind12_qualification()
    # bind12_qualification_provenance.jl transformed membership requirement
    # (stays a non-portable scoped formula: exercises the NA recording path)
    D = DeclaredConstantTerm("bind12.test.domain", SetKind)
    replacement = ParameterTerm("bind12.test.unqualified", ObjectKind)
    saved = Ref{Any}()
    captured = Ref{Any}()
    forall_in(D; name=:a) do a, context
        captured[] = a
        saved[] = set_membership_formula(a, empty_set(D); context)
        BottomFormula()
    end
    substitute_term(saved[], captured[], replacement)
end

function build_bind13_structural_application()
    # bind13_structural_authority.jl contextual map derivation
    D = DeclaredConstantTerm("bind13.owner.D", SetKind)
    T = DeclaredConstantTerm("bind13.owner.T", SetKind)
    p = ParameterTerm("bind13.owner.p", ObjectKind)
    q = ParameterTerm("bind13.owner.q", ObjectKind)
    ctx = FormationContext(membership_formula(p, D), membership_formula(q, T))
    f = formal_total_map("bind13.owner.f", D, T)
    apply_term(f, p; context=ctx)
end

function build_bind14_source_retention()
    # bind14_contextual_reduction.jl live contextual map application
    # (non-portable scoped recipe: source retained, never certified)
    Universe = DeclaredConstantTerm("bind14.owner.Universe", SetKind)
    captured_app = Ref{Any}()
    forall_in(Universe; name=:A, kind=SetKind) do A, a_context
        forall_in(A; name=:x, context=a_context) do x, x_context
            app = map_apply_term(identity_map(A), x; context=x_context)
            captured_app[] = app
            set_membership_formula(app, empty_set(A); context=x_context)
        end
    end
    captured_app[]
end

function build_iv02101_deferred_family_index()
    # bind14_family_index_integration.jl _iv02101_structural_family_domain(exact)
    D = ParameterTerm("iv02101.owner.D", SetKind)
    E = ParameterTerm("iv02101.owner.E", SetKind)
    U = ParameterTerm("iv02101.owner.U", SetKind)
    point = ParameterTerm("iv02101.owner.p", ObjectKind)
    index_map = formal_total_map("iv02101.owner.index-map", E, D)
    family = set_family(D, U; index_kind=ObjectKind, element_kind=ObjectKind) do _, _
        empty_set(U)
    end
    facts = FormationContext(membership_formula(point, E))
    forall_in(E; kind=ObjectKind, context=facts) do index, current
        application = map_apply_term(index_map, index; context=current)
        retained_value = family_value(family, application; context=current)
        transformed = substitute_term(retained_value, index, point)
        forall_in(transformed; kind=ObjectKind, context=current) do _, _
            BottomFormula()
        end
    end
end

function build_fp3b001_nested_forall()
    # fp3b001_binder_domain_context.jl "nested forall over deferred map domain"
    L = DeclaredConstantTerm("fp3b001.owner.L", SetKind)
    Sets = DeclaredConstantTerm("fp3b001.owner.Sets", SetKind)
    J = formal_total_map("fp3b001.owner.J", L, Sets; result_kind=SetKind)
    forall_in(L; name=:same) do index, c
        value = map_apply_term(J, index; context=c)
        forall_in(value; name=:same, context=c) do i
            membership_formula(i, value)
        end
    end
end

function build_fp3b001_bv_comprehension()
    # fp3b001_binder_domain_context.jl "comprehension BV ambient uses shifted
    # validated domain" (positive direction, probe map over BV1)
    L = DeclaredConstantTerm("fp3b001.owner.L", SetKind)
    Sets = DeclaredConstantTerm("fp3b001.owner.Sets", SetKind)
    hc = formal_total_map("fp3b001.owner.hc",
        BoundVariableTerm(1, SetKind), L; argument_kind=SetKind)
    comp = comprehension_set(BoundVariableTerm(0, SetKind);
            name=:e, element_kind=SetKind) do e, ec
        membership_formula(map_apply_term(hc, e; context=ec), L)
    end
    forall_in(Sets; kind=SetKind, name=:a) do A, c
        forall_in(comp; kind=SetKind, name=:y, context=c) do y
            membership_formula(A, Sets)
        end
    end
end

function build_fp3b001_bv_family()
    # fp3b001_binder_domain_context.jl "family BV index ambient uses shifted
    # validated domain" (positive direction, probe map over BV1)
    Sets = DeclaredConstantTerm("fp3b001.owner.Sets", SetKind)
    hf = formal_total_map("fp3b001.owner.hf",
        BoundVariableTerm(1, SetKind), Sets;
        argument_kind=SetKind, result_kind=SetKind)
    comp_bv = comprehension_set(BoundVariableTerm(0, SetKind); name=:e,
        element_kind=SetKind) do e
        membership_formula(e, BoundVariableTerm(0, SetKind))
    end
    forall_in(Sets; kind=SetKind, name=:a) do A, c
        family = set_family(comp_bv, Sets; name=:i, index_kind=SetKind,
            element_kind=SetKind, context=c) do i, ic
            map_apply_term(hf, i; context=ic)
        end
        forall_in(indexed_union(family); kind=SetKind, name=:y, context=c) do y
            membership_formula(A, Sets)
        end
    end
end

const FIXTURE_BUILDERS = Dict{String,Function}(
    "ground_forall" => build_ground_forall,
    "ground_exists" => build_ground_exists,
    "ground_comprehension" => build_ground_comprehension,
    "ground_set_family" => build_ground_set_family,
    "ground_map_application" => build_ground_map_application,
    "ground_pair" => build_ground_pair,
    "full_target_preimage" => build_full_target_preimage,
    "emptyset_membership" => build_emptyset_membership,
    "bind11_zero_capture" => build_bind11_zero_capture,
    "bind12_qualification" => build_bind12_qualification,
    "bind13_structural_application" => build_bind13_structural_application,
    "bind14_source_retention" => build_bind14_source_retention,
    "iv02101_deferred_family_index" => build_iv02101_deferred_family_index,
    "fp3b001_nested_forall" => build_fp3b001_nested_forall,
    "fp3b001_bv_comprehension" => build_fp3b001_bv_comprehension,
    "fp3b001_bv_family" => build_fp3b001_bv_family,
)

const FIXTURE_IDS = sort!(collect(keys(FIXTURE_BUILDERS)))

build_fixture(id::AbstractString) = FIXTURE_BUILDERS[id]()

# ---------------------------------------------------------------------------
# Canonical byte encoding / decoding (internal codec path; see header comment).
# ---------------------------------------------------------------------------

function _formal_node_bytes(node)
    io = IOBuffer()
    SS._wformal(io, node)
    return take!(io)
end

function _wu64be(io::IO, n::UInt64)
    for shift in 56:-8:0
        write(io, UInt8((n >> shift) & 0xff))
    end
    return nothing
end

function _ru64be(io::IO)
    n = UInt64(0)
    for _ in 1:8
        n = (n << 8) | UInt64(read(io, UInt8))
    end
    return n
end

function canonical_bytes(node)
    if node isa FormalSetFamily
        io = IOBuffer()
        for part in (node.index_set, node.ambient, node.body)
            payload = _formal_node_bytes(part)
            _wu64be(io, UInt64(length(payload)))
            write(io, payload)
        end
        SS._wkind(io, node.index_kind)
        SS._wkind(io, node.element_kind)
        return take!(io)
    end
    return _formal_node_bytes(node)
end

function _replay_node(payload)
    return SS._rformal(SS._reader(payload, ReplayLimits()))
end

function decode_canonical(bytes::Vector{UInt8}, family::Bool)
    if !family
        return _replay_node(bytes)
    end
    io = IOBuffer(bytes)
    parts = map(1:3) do _
        n = _ru64be(io)
        _replay_node(read(io, n))
    end
    index_kind = SS._rkind(SS._reader([read(io, UInt8)], ReplayLimits()))
    element_kind = SS._rkind(SS._reader([read(io, UInt8)], ReplayLimits()))
    return FormalSetFamily(parts[1], index_kind, parts[2], element_kind,
        parts[3], SS._SET_CALCULUS_SEAL)
end

# ---------------------------------------------------------------------------
# Stable per-fixture facts (deterministic, fixed key order).
# ---------------------------------------------------------------------------

function _probe(f, fallback)
    try
        return f()
    catch
        return fallback
    end
end

function fixture_facts(node)
    closed = _probe(() -> string(is_closed(node)), "NA")
    kind = _probe(() -> string(formal_kind(node)), "NA")
    captures = _probe(() -> string(length(SS._recipe_captures(node))), "0")
    return "closed=$(closed);kind=$(kind);captures=$(captures)"
end

# ---------------------------------------------------------------------------
# Modes
# ---------------------------------------------------------------------------

function mode_fixtures(outfile::String)
    open(outfile, "w") do io
        println(io, "HEADER|julia_version=$(VERSION)|portable_format_version=$(PORTABLE_FORMAT_VERSION)")
        for id in FIXTURE_IDS
            node = build_fixture(id)
            portable = is_portable(node)
            typename = String(nameof(typeof(node)))
            if portable
                bytes = canonical_bytes(node)
                sha = bytes2hex(SHA.sha256(bytes))
                len = length(bytes)
                digest = semantic_digest(node).hex
            else
                # Repo contract: session-local scoped recipes are never encoded
                # or digested; record the NA placeholder instead.
                sha = "NA"
                len = 0
                digest = "NA"
            end
            println(io, "FIXTURE|$(id)|type=$(typename)|bytes_sha256=$(sha)|bytes_len=$(len)|digest=$(digest)|portable=$(portable)|facts=$(fixture_facts(node))")
        end
    end
    return 0
end

function mode_encode(id::String, outfile::String)
    haskey(FIXTURE_BUILDERS, id) || (println(stderr, "unknown fixture id: $(id)"); return 2)
    node = build_fixture(id)
    if !is_portable(node)
        println("CODEC|$(id)|skip_not_portable")
        return 0
    end
    bytes = canonical_bytes(node)
    write(outfile, bytes)
    println("CODEC|$(id)|encode_ok|bytes_len=$(length(bytes))")
    return 0
end

function mode_decode(id::String, infile::String)
    haskey(FIXTURE_BUILDERS, id) || (println(stderr, "unknown fixture id: $(id)"); return 2)
    node = build_fixture(id)
    if !is_portable(node)
        println("CODEC|$(id)|skip_not_portable")
        return 0
    end
    bytes = read(infile)
    decoded = decode_canonical(bytes, node isa FormalSetFamily)
    structural = decoded == node
    digest_match = semantic_digest(decoded) == semantic_digest(node)
    bytes_match = canonical_bytes(decoded) == bytes
    ok = structural && digest_match && bytes_match
    status = ok ? "decode_ok" : "decode_fail"
    println("CODEC|$(id)|$(status)|digest_match=$(digest_match)|bytes_match=$(bytes_match)")
    return ok ? 0 : 1
end

function main(args)
    if length(args) == 2 && args[1] == "fixtures"
        return mode_fixtures(args[2])
    elseif length(args) == 3 && args[1] == "encode"
        return mode_encode(args[2], args[3])
    elseif length(args) == 3 && args[1] == "decode"
        return mode_decode(args[2], args[3])
    end
    println(stderr, "usage: julia_1_13_1_runtime_ab.jl fixtures <outfile> | encode <fixture_id> <outfile> | decode <fixture_id> <infile>")
    return 2
end

exit(main(ARGS))
