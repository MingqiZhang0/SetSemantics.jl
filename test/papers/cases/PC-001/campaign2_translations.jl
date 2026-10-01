# Campaign 2 diagnostics are bounded translations, never replacement paper targets.
function bounded_union_fixture()
    J=DeclaredConstantTerm("PC001.global_index",SetKind)
    L=DeclaredConstantTerm("PC001.sg",SetKind)
    sf=DeclaredConstantTerm("PC001.sf",SetKind)
    U=DeclaredConstantTerm("PC001.explicit_U",SetKind)
    Sets=DeclaredConstantTerm("PC001.value_sets",SetKind)
    f=formal_total_map("PC001.f",J,Sets;result_kind=SetKind)
    g=formal_total_map("PC001.g",L,Sets;result_kind=SetKind)
    h=forall_in(J) do i, ic
        cover=exists_in(L;context=ic) do l, lc
            membership_formula(i,map_apply_term(g,l;context=lc))
        end
        iff_formula(membership_formula(i,sf),cover)
    end
    conclusion=forall_in(U) do x, xc
        left=exists_in_set(sf,J;context=xc) do i, ic
            membership_formula(x,map_apply_term(f,i;context=ic))
        end
        right=exists_in(L;context=xc) do l, lc
            exists_in(J;context=lc) do i, ic
                and_formula(membership_formula(i,map_apply_term(g,l;context=ic)),
                    membership_formula(x,map_apply_term(f,i;context=ic)))
            end
        end
        iff_formula(left,right)
    end
    (;J,L,sf,U,Sets,f,g,h,conclusion,target=ImpliesFormula(h,conclusion))
end

@testset "PC-001 Campaign 2 guarded and ambient alternatives" begin
    f=bounded_union_fixture()
    i,l,x=(ParameterTerm("PC001.diagnostic.$s",ObjectKind) for s in ("i","l","x"))
    ctx=FormationContext(membership_formula(i,f.J),membership_formula(l,f.L),membership_formula(x,f.U))
    gl=map_apply_term(f.g,l;context=ctx)
    # A: literal map-valued index fails even with supplied semantic membership.
    semantic_ctx=extend_formation_context(ctx,membership_formula(i,gl))
    @test_throws ArgumentError set_family(gl,f.U;context=semantic_ctx) do j,jc
        map_apply_term(f.f,j;context=jc)
    end
    @test_throws ArgumentError exists_in_set(gl,f.sf;context=ctx) do j
        membership_formula(j,gl)
    end
    # B: sf is a core global index; explicit guards avoid domain promotion.
    bmap=formal_total_map("PC001.B.f",f.sf,f.Sets;result_kind=SetKind)
    guarded=exists_in(f.sf;context=ctx) do j,jc
        and_formula(membership_formula(j,gl),
            membership_formula(x,map_apply_term(bmap,j;context=jc)))
    end
    universal=forall_in(f.sf;context=ctx) do j
        implies_formula(membership_formula(j,gl),membership_formula(j,f.sf))
    end
    @test guarded.domain == f.sf && guarded.body isa AndFormula
    @test universal.domain == f.sf && universal.body isa ImpliesFormula
    @test substitute_bound(guarded.body,i).left == membership_formula(i,gl)
    # C: explicit U permits an actual family and union, but only U-relative equality.
    family=set_family(f.J,f.U) do j,jc
        map_apply_term(f.f,j;context=jc)
    end
    value=family_value(family,i;context=ctx)
    @test value == map_apply_term(f.f,i;context=ctx)
    derived=indexed_union(family)
    @test set_membership_formula(x,derived;context=ctx) isa ExistsInFormula
    @test_throws ArgumentError comprehension_set(derived;context=ctx) do _
        BottomFormula()
    end
    @test_throws ArgumentError set_family(f.J,derived) do j,jc
        map_apply_term(f.f,j;context=jc)
    end
    @test is_closed(f.target) && is_portable(f.target)
    point=substitute_bound(f.conclusion.body,x)
    left,right=point.left.antecedent,point.left.consequent
    left_i=substitute_bound(left.body,i)
    right_l=substitute_bound(right.body,l)
    right_li=substitute_bound(right_l.body,i)
    hi=substitute_bound(f.h.body,i)
    # Independent witness/body oracles; no paper theorem authority inferred.
    @test left_i == AndFormula(membership_formula(i,f.sf),membership_formula(x,value))
    @test right_li == AndFormula(membership_formula(i,gl),membership_formula(x,value))
    nodes=Any[]; emit(n)=(push!(nodes,n);length(nodes))
    h=emit(HypothesisNode(1)); hi_root=emit(ForAllElimNode(h,i))
    # Forward H,x,left,i,left-body,l,cover-body.
    left_body=emit(HypothesisNode(5))
    member=emit(AndElimLeftNode(left_body)); xi=emit(AndElimRightNode(left_body))
    cover=emit(ImplicationElimNode(emit(AndElimLeftNode(hi_root)),member))
    gl_member=emit(HypothesisNode(7))
    pair=emit(AndIntroNode(gl_member,xi))
    inner_witness=emit(ExistsIntroNode(right_l,i,pair))
    outer_witness=emit(ExistsIntroNode(right,l,inner_witness))
    forward_i=emit(ExistsElimNode(cover,l,outer_witness))
    left_root=emit(HypothesisNode(3))
    forward=emit(ExistsElimNode(left_root,i,forward_i))
    forward=emit(ImplicationIntroNode(left,forward))
    # Reverse H,x,right,l,right-l-body,i,right-li-body.
    right_body=emit(HypothesisNode(7))
    gl_member=emit(AndElimLeftNode(right_body)); xi=emit(AndElimRightNode(right_body))
    cover_witness=emit(ExistsIntroNode(hi.left.consequent,l,gl_member))
    member=emit(ImplicationElimNode(emit(AndElimRightNode(hi_root)),cover_witness))
    pair=emit(AndIntroNode(member,xi))
    left_witness=emit(ExistsIntroNode(left,i,pair))
    inner_exists=emit(HypothesisNode(5))
    reverse_l=emit(ExistsElimNode(inner_exists,i,left_witness))
    right_root=emit(HypothesisNode(3))
    reverse=emit(ExistsElimNode(right_root,l,reverse_l))
    reverse=emit(ImplicationIntroNode(right,reverse))
    result=emit(AndIntroNode(forward,reverse))
    result=emit(ForAllIntroNode(f.conclusion,x,result))
    result=emit(ImplicationIntroNode(f.h,result))
    cert=ProofCertificate(Tuple(nodes),result)
    @test proof_accepted(check_certificate(cert;goal=f.target))
    # The successful bounded diagnostic must never become a Tier 0 exact source claim.
end
