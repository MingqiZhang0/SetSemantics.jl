using SetSemantics
D=DeclaredConstantTerm("b13.history.D",SetKind)
T=DeclaredConstantTerm("b13.history.T",SetKind)
f=formal_total_map("b13.history.f",D,T)
p=ParameterTerm("b13.history.p",ObjectKind)
saved=Ref{Any}(); captured=Ref{Any}()
forall_in(D) do a,ctx
    captured[]=a
    saved[]=apply_term(f,a;context=ctx)
    BottomFormula()
end
bad=substitute_term(saved[],captured[],p)
for (label,action) in (("raw parameter",()->set_membership_formula(p,empty_set(D))),
        ("bad canonical",()->canonicalize(bad)),
        ("bad empty membership",()->set_membership_formula(bad,empty_set(T))))
    try
        result=action()
        println(label," => RETURN ",result," portable=",is_portable(result))
    catch err
        println(label," => THROW ",sprint(showerror,err))
    end
end