using SetSemantics, Test
D = DeclaredConstantTerm("bind13.oracle.D", SetKind)
T = DeclaredConstantTerm("bind13.oracle.T", SetKind)
p = ParameterTerm("bind13.oracle.p", ObjectKind)
q = ParameterTerm("bind13.oracle.q", ObjectKind)
ctx = FormationContext(membership_formula(p, D), membership_formula(q, T))
f = formal_total_map("bind13.oracle.f", D, T)
app = apply_term(f, p; context=ctx)
pair = pair_term(product_set(T, T), app, q; context=ctx)
for term in (app, pair)
    canonicalize(term; context=ctx)
    io = IOBuffer()
    SetSemantics._wformal(io, term)
    bytes = take!(io)
    println(bytes2hex(bytes), " ", semantic_digest(term))
    decoded = SetSemantics._rformal(SetSemantics._reader(bytes, ReplayLimits()))
    @assert decoded == term
    if "--repair" in ARGS
        target = term isa PairTerm ? term.product : T
        @test_throws ArgumentError set_membership_formula(decoded, empty_set(target))
        @test set_membership_formula(decoded, empty_set(target); context=ctx) == BottomFormula()
    end
end
