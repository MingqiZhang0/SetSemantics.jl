# GEN4B Example 3: Two-Mode Fermion CAR, Normal Ordering & Number Operators
# Run with:
#   .\run_julia.ps1 --project=Algebra.jl Algebra.jl/examples/gen4b/fermion_operator_algebra.jl

using Algebra

println("=== GEN4B Example 3: Two-Mode Fermion CAR & Number Operators ===")
Q = RationalDomain()
gd1 = nc_generator("d1"; display_name="d₁", algebra_id="ex3_car2")
gd2 = nc_generator("d2"; display_name="d₂", algebra_id="ex3_car2")
gc1 = nc_generator("c1"; display_name="c₁", algebra_id="ex3_car2")
gc2 = nc_generator("c2"; display_name="c₂", algebra_id="ex3_car2")
d = [gnc_gen(Q, gd1), gnc_gen(Q, gd2)]
c = [gnc_gen(Q, gc1), gnc_gen(Q, gc2)]
I = gnc_one(Q); Z = gnc_zero(Q)

rels = NCRelation{RationalDomain, Rational{BigInt}}[]
for i in 1:2, j in 1:2
    if i == j
        push!(rels, nc_relation_eq("c$(i)_2", "c$(i)^2=0", c[i]^2, Z; source_kind=:derived_characteristic_zero))
        push!(rels, nc_relation_eq("d$(i)_2", "d$(i)^2=0", d[i]^2, Z; source_kind=:derived_characteristic_zero))
    elseif i > j
        push!(rels, nc_relation_eq("cc$(i)$(j)", "{c$(i),c$(j)}=0", nc_anticommutator(c[i], c[j]), Z))
        push!(rels, nc_relation_eq("dd$(i)$(j)", "{d$(i),d$(j)}=0", nc_anticommutator(d[i], d[j]), Z))
    end
    push!(rels, nc_relation_eq("cd$(i)$(j)", "{c$(i),d$(j)}=δ", nc_anticommutator(c[i], d[j]), i == j ? I : Z))
end

pres = presented_nc_algebra("ex3_car2", "FermionCAR2", Q, [gd1, gd2, gc1, gc2], rels)
sys = build_rewrite_system(pres, DegLexOrder([gd1, gd2, gc1, gc2]))
cert = check_confluence(sys)
println("CAR2 confluent = ", cert.is_confluent, ", critical pairs resolved = ", cert.resolved_pairs, "/", cert.total_critical_pairs)
println("Normal-ordered basis count = ", length(enumerate_irreducible_words(sys, 6)))

n1 = d[1] * c[1]; n2 = d[2] * c[2]; N = n1 + n2
println("n₁^2 = ", normal_form(sys, n1^2; cert=cert).polynomial)
println("[n₁, n₂] = ", normal_form(sys, nc_commutator(n1, n2); cert=cert).polynomial)
println("[n₁, c₁] = ", normal_form(sys, nc_commutator(n1, c[1]); cert=cert).polynomial)
println("[n₁, d₁] = ", normal_form(sys, nc_commutator(n1, d[1]); cert=cert).polynomial)
println("[N, d₁d₂] = ", normal_form(sys, nc_commutator(N, d[1] * d[2]); cert=cert).polynomial)
@assert cert.is_confluent && normal_form(sys, n1^2; cert=cert).polynomial == n1
println("Example 3 PASSED.")
