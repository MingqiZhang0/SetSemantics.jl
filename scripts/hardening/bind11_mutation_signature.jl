using SetSemantics, Test
D = DeclaredConstantTerm("bind11.signature.D", SetKind)
I = DeclaredConstantTerm("bind11.signature.I", SetKind)
p = ParameterTerm("bind11.signature.p", ObjectKind)
q = ParameterTerm("bind11.signature.q", ObjectKind)
ctx = FormationContext(membership_formula(p,D), membership_formula(q,D))
recipes = Ref{Any}()
forall_in(D) do z, zctx
    c = comprehension_set(D; context=zctx) do x, xctx
        element_equality_formula(D,x,z; formation_context=xctx)
    end
    f = set_family(I,D; context=zctx) do _, ictx
        singleton_set(D,z; context=ictx)
    end
    recipes[] = (substitute_term(c,z,p), substitute_term(indexed_union(f),z,p),
        substitute_term(indexed_intersection(f),z,p))
    BottomFormula()
end
equality = element_equality_formula(D,q,p; formation_context=ctx)
existential = exists_in(I; context=ctx) do _, _
    equality
end
universal = forall_in(I; context=ctx) do _, _
    equality
end
bytes(x) = (io=IOBuffer(); SetSemantics._wformal(io,x); take!(io))
mutant = "--mutant" in ARGS
@testset "Independent BIND-11 historical statement signature" begin
    for (label, recipe, expected) in zip(("comprehension","indexed union","indexed intersection"), recipes[], (equality,existential,universal))
        actual = canonicalize(set_membership_formula(q,recipe; context=ctx); context=ctx)
        println(label, ": actual=", typeof(actual), "; oracle=", typeof(expected),
            "; equal=", actual == expected, "; bytes_equal=", bytes(actual)==bytes(expected),
            "; digest_equal=", semantic_digest(actual)==semantic_digest(expected))
        @test (actual == expected) == !mutant
        @test (bytes(actual) == bytes(expected)) == !mutant
        @test (semantic_digest(actual) == semantic_digest(expected)) == !mutant
        @test (actual isa MembershipFormula) == mutant
    end
end