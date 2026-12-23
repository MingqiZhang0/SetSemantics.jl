using Test, SetSemantics
const BP = SetSemantics
bp_observe(f) = try f() catch e; e end
bp_bytes(x) = (io=IOBuffer(); BP._wformal(io,x); take!(io))
bp_eq(D,a,b) = BP._make_element_equality(D,a,b,
    membership_formula(a,D),membership_formula(b,D))
const BP_D = DeclaredConstantTerm("binder.patch.D",SetKind)
const BP_I = DeclaredConstantTerm("binder.patch.I",SetKind)
const BP_SETS = DeclaredConstantTerm("binder.patch.Sets",SetKind)

@testset "BIND-01 valid SetKind family canonical oracle" begin
    actual = bp_observe() do
        exists_in(BP_SETS;kind=SetKind,name=:same) do U,c
            F=set_family(BP_I,U;context=c) do _; empty_set(U) end
            @test !(F isa FormalSetFamily)
            @test !is_portable(F)
            forall_in(U;context=c,name=:same) do x,xc
                set_membership_formula(x,indexed_union(F);context=xc)
            end
        end
    end
    expected=BP._make_exists_in(BP_SETS,SetKind,
        BP._make_forall_in(BoundVariableTerm(0,SetKind),ObjectKind,
            BP._make_exists_in(BP_I,ObjectKind,BottomFormula())))
    @test actual == expected
    @test actual isa ExistsInFormula && is_closed(actual) && is_portable(actual)
    @test actual isa FormalFormula && bp_bytes(actual)==bp_bytes(expected)
    intersection=exists_in(BP_SETS;kind=SetKind) do U,c
        F=set_family(BP_I,U;context=c) do _; empty_set(U) end
        forall_in(U;context=c) do x,xc
            set_membership_formula(x,indexed_intersection(F);context=xc)
        end
    end
    @test intersection==BP._make_exists_in(BP_SETS,SetKind,
        BP._make_forall_in(BoundVariableTerm(0,SetKind),ObjectKind,
            BP._make_forall_in(BP_I,ObjectKind,BottomFormula())))
end

@testset "BIND-02 exact capture lifecycle and foreign closure" begin
    counter=Ref(0); saved=Ref{Any}(); oldctx=Ref{Any}()
    actual=forall_in(BP_D;name=:same) do a,c
        F=set_family(BP_I,BP_D;context=c) do i,ic
            counter[]+=1
            singleton_set(BP_D,a;context=ic)
        end
        saved[]=F; oldctx[]=c
        @test counter[]==1
        @test !is_portable(indexed_union(F))
        @test !BP._is_core_formation_domain(indexed_union(F))
        @test_throws ArgumentError element_equality_formula(indexed_union(F),a,a;formation_context=c)
        @test all(v -> !(v isa Function || v isa FormationContext),
            (getfield(F,i) for i in 1:fieldcount(typeof(F))))
        p=ParameterTerm("binder.index",ObjectKind)
        value=family_value(F,p;context=FormationContext(membership_formula(p,BP_I)))
        @test !is_portable(value)
        @test !is_portable(set_membership_formula(a,value;context=c))
        @test !is_portable(set_family_subset_formula(F;context=c))
        @test !is_portable(set_family_respectfulness_formula(F;context=c))
        forall_in(BP_D;name=:same,context=c) do b,bc
            set_membership_formula(b,indexed_union(F);context=bc)
        end
    end
    expected=BP._make_forall_in(BP_D,ObjectKind,
        BP._make_forall_in(BP_D,ObjectKind,
            BP._make_exists_in(BP_I,ObjectKind,bp_eq(BP_D,
                BoundVariableTerm(1,ObjectKind),BoundVariableTerm(2,ObjectKind)))))
    @test actual==expected
    @test bp_bytes(actual)==bp_bytes(expected)
    @test counter[]==1
    @test canonicalize(actual)==actual
    for name in (:same,:different)
        foreign=forall_in(BP_D;name) do b,c
            set_membership_formula(b,indexed_union(saved[]);context=c)
        end
        @test !is_portable(foreign)
        @test !is_closed(foreign)
        @test_throws ArgumentError canonicalize(foreign)
        @test_throws ArgumentError canonicalize(foreign;context=oldctx[])
        @test_throws ArgumentError semantic_digest(foreign)
        @test_throws ArgumentError bp_bytes(foreign)
        cert=ProofCertificate((HypothesisNode(1),),1)
        @test !proof_accepted(check_certificate(cert;goal=foreign,
            context=ProofContext((foreign,))))
    end
    @test_throws Exception semantic_digest(saved[])
    @test_throws ArgumentError canonicalize(indexed_union(saved[]))
    array=[saved[]]
    @test array[1]==saved[] && hash(array[1])==hash(saved[])
    other=Ref{Any}()
    forall_in(BP_D;name=:same) do a,c
        other[]=set_family(i->singleton_set(BP_D,a;context=c),BP_I,BP_D;context=c)
        BottomFormula()
    end
    @test other[]!=saved[]

    # An irrelevant exited binder is not a capture; partial loss of a real one is.
    kept=Ref{Any}()
    valid=forall_in(BP_D) do a,c
        forall_in(BP_D;context=c) do temporary,tc
            kept[]=set_family(i->singleton_set(BP_D,a;context=tc),BP_I,BP_D;context=tc)
            BottomFormula()
        end
        set_membership_formula(a,indexed_union(kept[]);context=c)
    end
    @test valid==BP._make_forall_in(BP_D,ObjectKind,
        BP._make_exists_in(BP_I,ObjectKind,bp_eq(BP_D,
            BoundVariableTerm(1,ObjectKind),BoundVariableTerm(1,ObjectKind))))
    partial=forall_in(BP_D) do a,c
        forall_in(BP_D;context=c) do b,bc
            kept[]=set_family(i->finite_set(BP_D,a,b;context=bc),BP_I,BP_D;context=bc)
            BottomFormula()
        end
        set_membership_formula(a,indexed_union(kept[]);context=c)
    end
    @test_throws ArgumentError canonicalize(partial)
end

@testset "BIND-03 comprehension canonical oracle and escape" begin
    saved=Ref{Any}(); counter=Ref(0)
    actual=forall_in(BP_D) do a,c
        C=comprehension_set(BP_D;context=c) do x,xc
            counter[]+=1
            element_equality_formula(BP_D,x,a;formation_context=xc)
        end
        saved[]=C
        @test !(C isa ComprehensionSetTerm) && !is_portable(C)
        @test !is_portable(comprehension_respectfulness_formula(C))
        forall_in(BP_D;context=c) do b,bc
            set_membership_formula(b,C;context=bc)
        end
    end
    expected=BP._make_forall_in(BP_D,ObjectKind,
        BP._make_forall_in(BP_D,ObjectKind,bp_eq(BP_D,
            BoundVariableTerm(0,ObjectKind),BoundVariableTerm(1,ObjectKind))))
    @test actual==expected
    @test bp_bytes(actual)==bp_bytes(expected)
    @test counter[]==1
    foreign=forall_in(BP_D) do b,c; set_membership_formula(b,saved[];context=c) end
    @test_throws ArgumentError canonicalize(foreign)
    @test_throws ArgumentError canonicalize(saved[])
    @test_throws ArgumentError semantic_digest(saved[])
    @test_throws ArgumentError bp_bytes(saved[])
    @test !is_closed(foreign)
end

@testset "BIND-04 BIND-05 BIND-06 delegated capture owners" begin
    for (label,builder) in (("BIND-04",(z,c)->map_preimage_set(identity_map(BP_D),singleton_set(BP_D,z;context=c);context=c)),
            ("BIND-05",(z,c)->map_fiber_set(identity_map(BP_D),z;context=c)),
            ("BIND-06",(z,c)->map_image_set(identity_map(BP_D),singleton_set(BP_D,z;context=c);context=c)))
        @testset "$label" begin
            saved=Ref{Any}()
            actual=bp_observe() do
                forall_in(BP_D) do z,c
                    saved[]=builder(z,c)
                    @test !(saved[] isa ComprehensionSetTerm) && !is_portable(saved[])
                    forall_in(BP_D;context=c) do x,xc
                        set_membership_formula(x,saved[];context=xc)
                    end
                end
            end
            @test actual isa ForAllInFormula && is_closed(actual) && is_portable(actual)
            foreign=forall_in(BP_D;name=:foreign) do x,c
                set_membership_formula(x,saved[];context=c)
            end
            @test_throws ArgumentError canonicalize(foreign)
            @test_throws ArgumentError canonicalize(saved[])
        end
    end
end

@testset "PROV-14 source validation before simplifying membership" begin
    escaped=Ref{Any}()
    exists_in(BP_SETS;kind=SetKind) do U,c
        escaped[]=set_family(i->empty_set(U),BP_I,U;context=c)
        BottomFormula()
    end
    # Saved source qualification can build provisional syntax but never discharge U.
    oldambient=escaped[].ambient
    x=ParameterTerm("binder.prov14.x",ObjectKind)
    provisional=set_membership_formula(x,indexed_union(escaped[]);
        context=FormationContext(membership_formula(x,oldambient)))
    @test !is_portable(provisional)
    @test !is_closed(provisional;parameters=(x,))
    @test_throws ArgumentError canonicalize(provisional)
    @test_throws ArgumentError semantic_digest(provisional)
end

@testset "Capture-free compatibility and nested scoped recipes" begin
    F=set_family(i->empty_set(BP_D),BP_I,BP_D)
    @test F isa FormalSetFamily && is_portable(F)
    @test comprehension_set(x->BottomFormula(),BP_D) isa ComprehensionSetTerm
    @test map_range_set(identity_map(BP_D)) isa ComprehensionSetTerm
    @test relation_domain_set(identity_relation(BP_D)) isa ComprehensionSetTerm
    @test relation_range_set(identity_relation(BP_D)) isa ComprehensionSetTerm
    @test map_preimage_set(identity_map(BP_D),empty_set(BP_D)) isa ComprehensionSetTerm
    @test map_image_set(identity_map(BP_D),empty_set(BP_D)) isa ComprehensionSetTerm
    forall_in(BP_D) do unused,c
        @test set_family(i->empty_set(BP_D),BP_I,BP_D;context=c) isa FormalSetFamily
        @test comprehension_set(x->BottomFormula(),BP_D;context=c) isa ComprehensionSetTerm
        BottomFormula()
    end
    nested=forall_in(BP_D) do a,c
        F=set_family(BP_I,BP_D;context=c) do i,ic
            comprehension_set(BP_D;context=ic) do x,xc
                element_equality_formula(BP_D,x,a;formation_context=xc)
            end
        end
        set_inclusion_formula(indexed_union(F),union_set(BP_D,indexed_union(F),empty_set(BP_D)),BP_D;context=c)
    end
    @test nested isa ForAllInFormula && is_portable(nested) && is_closed(nested)
    for builder in ((U,c)->map_range_set(identity_map(U);context=c),
            (U,c)->relation_domain_set(identity_relation(U);context=c),
            (U,c)->relation_range_set(identity_relation(U);context=c))
        saved=Ref{Any}()
        result=bp_observe() do
            exists_in(BP_SETS;kind=SetKind) do U,c
                saved[]=builder(U,c)
                forall_in(U;context=c) do x,xc
                    set_membership_formula(x,saved[];context=xc)
                end
            end
        end
        @test result isa ExistsInFormula && is_portable(result) && is_closed(result)
        @test !is_portable(saved[])
        @test_throws ArgumentError canonicalize(saved[])
    end
    @test fieldnames(FormalSetFamily)==(:index_set,:index_kind,:ambient,:element_kind,:body)
    @test fieldnames(ComprehensionSetTerm)==(:ambient,:element_kind,:body,:kind)
    @test fieldnames(IndexedUnionSetTerm)==(:family,:kind)
    @test fieldnames(IndexedIntersectionSetTerm)==(:family,:kind)
end

@testset "Mixed three captures, copy, transforms, and semantic consumers" begin
    actual=exists_in(BP_SETS;kind=SetKind) do U,c
        forall_in(U;context=c) do a,ac
            forall_in(U;context=ac) do b,bc
                F=set_family(BP_I,U;context=bc) do i,ic
                    finite_set(U,a,b;context=ic)
                end
                @test length(BP._recipe_captures(F))==3
                @test copy(F)===F && deepcopy(F)===F
                S=indexed_union(F)
                @test copy(S)===S && deepcopy(S)===S
                for builder in ((s)->set_extensional_equivalence_formula(s,s,U;context=bc),
                        (s)->formal_subset_formula(s,U;context=bc),
                        (s)->proper_subset_formula(s,s,U;context=bc),
                        (s)->disjoint_formula(s,s,U;context=bc),
                        (s)->nonempty_formula(s,U;context=bc))
                    @test !is_portable(builder(S))
                end
                for transform in ((s)->shift_bound_variables(s,2),
                        (s)->substitute_bound(s,ParameterTerm("binder.unused",ObjectKind)),
                        (s)->substitute_parameter(s,"binder.absent",ParameterTerm("binder.unused",ObjectKind)),
                        (s)->substitute_term(s,ParameterTerm("binder.absent",ObjectKind),a))
                    T=transform(S)
                    @test BP._recipe_captures(T)==BP._recipe_captures(S)
                    @test !is_portable(T)
                end
                forall_in(U;context=bc) do x,xc
                    set_membership_formula(x,S;context=xc)
                end
            end
        end
    end
    U4=BoundVariableTerm(4,SetKind)
    expected=BP._make_exists_in(BP_SETS,SetKind,
        BP._make_forall_in(BoundVariableTerm(0,SetKind),ObjectKind,
            BP._make_forall_in(BoundVariableTerm(1,SetKind),ObjectKind,
                BP._make_forall_in(BoundVariableTerm(2,SetKind),ObjectKind,
                    BP._make_exists_in(BP_I,ObjectKind,OrFormula(
                        bp_eq(U4,BoundVariableTerm(1,ObjectKind),BoundVariableTerm(3,ObjectKind)),
                        bp_eq(U4,BoundVariableTerm(1,ObjectKind),BoundVariableTerm(2,ObjectKind))))))))
    @test actual==expected
    @test bp_bytes(actual)==bp_bytes(expected)
    # Canonical families whose value depends on a nominal argument must also
    # propagate it rather than publishing an unsafe open positional value.
    F=set_family(BP_D,BP_D) do i,c; singleton_set(BP_D,i;context=c) end
    saved=Ref{Any}()
    closed=forall_in(BP_D) do a,c
        saved[]=family_value(F,a;context=c)
        @test !is_portable(saved[])
        set_membership_formula(a,saved[];context=c)
    end
    @test closed==BP._make_forall_in(BP_D,ObjectKind,
        bp_eq(BP_D,BoundVariableTerm(0,ObjectKind),BoundVariableTerm(0,ObjectKind)))
    @test_throws ArgumentError canonicalize(saved[])
    foreign=forall_in(BP_D;name=:foreign) do b,c
        set_membership_formula(b,saved[];context=c)
    end
    @test !is_portable(foreign)
    @test_throws ArgumentError canonicalize(foreign)
    @test isempty(Test.detect_ambiguities(SetSemantics;recursive=true))
end


@testset "Binder provenance fixed-seed name and depth properties" begin
    state=Ref(UInt64(0xB1AD))
    function next_word!()
        value=state[]
        value ⊻= value << 13
        value ⊻= value >> 7
        value ⊻= value << 17
        state[]=value
        return value
    end
    for trial in 1:16
        name=Symbol("n",1+Int(mod(next_word!(),UInt64(1000))))
        depth=1+Int(mod(next_word!(),UInt64(4)))
        function nest(F,a,c,d)
            d==0 && return set_membership_formula(a,indexed_union(F);context=c)
            return forall_in(BP_D;name,context=c) do b,bc; nest(F,a,bc,d-1) end
        end
        actual=forall_in(BP_D;name) do a,c
            F=set_family(i->singleton_set(BP_D,a;context=c),BP_I,BP_D;context=c)
            nest(F,a,c,depth)
        end
        expected=BP._make_exists_in(BP_I,ObjectKind,bp_eq(BP_D,
            BoundVariableTerm(depth+1,ObjectKind),BoundVariableTerm(depth+1,ObjectKind)))
        for _ in 1:depth+1
            expected=BP._make_forall_in(BP_D,ObjectKind,expected)
        end
        @test actual==expected
        @test bp_bytes(actual)==bp_bytes(expected)
    end
end

@testset "Valid scoped theorem canonical fresh replay" begin
    root=TheorySnapshot(); candidate=set_candidate(root,"binder.replay.D","D",ObjectKind)
    theory,decl=declare_set(root,"binder.replay.D","D",ObjectKind,Tuple(
        assume_obligation(root,candidate,label) for (label,_) in required_obligations(root,candidate)))
    D=formal_symbol(decl)
    P=forall_in(D) do a,c
        F=set_family(i->singleton_set(D,a;context=c),D,D;context=c)
        set_membership_formula(a,indexed_union(F);context=c)
    end
    target=ImpliesFormula(P,P)
    cert=ProofCertificate((HypothesisNode(1),ImplicationIntroNode(P,1)),2)
    proof=checked_proof(theory,target,(),cert)
    child,thm=declare_theorem(theory,"binder.replay.theorem","Scoped closed theorem",target,proof)
    @test verification_class(thm)===KernelChecked
    bytes=encode_bundle(TheoryBundle(child)); replayed=replay_bundle(bytes)
    @test encode_bundle(replayed)==bytes
    @test statement(lookup(replayed.theory,declaration_ref(thm)))==target
    @test !proof_accepted(check_certificate(cert;goal=BottomFormula()))
    @test_throws ArgumentError checked_proof(TheorySnapshot(),target,(),cert)
    mktemp() do path,io
        write(io,bytes); close(io)
        code="using SetSemantics; b=read(ARGS[1]); @assert encode_bundle(replay_bundle(b))==b"
        command=`$(Base.julia_cmd()) --compile=min -O0 --compiled-modules=no --project=$(dirname(dirname(@__DIR__))) --startup-file=no -e $code $path`
        @test success(command)
    end
end

include("bind11_normalization.jl")
