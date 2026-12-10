# GEN4B Example 4: Fermion Hamiltonian Commutators & Exact Jordan-Wigner Verification
# Run with:
#   .\run_julia.ps1 --project=Algebra.jl Algebra.jl/examples/gen4b/fermion_hamiltonian.jl

using Algebra

println("=== GEN4B Example 4: Fermion Hamiltonian & Jordan-Wigner Check ===")
SP = ScalarPolyDomain()
gd1 = nc_generator("d1"; display_name="d₁", algebra_id="ex4_ham")
gd2 = nc_generator("d2"; display_name="d₂", algebra_id="ex4_ham")
gc1 = nc_generator("c1"; display_name="c₁", algebra_id="ex4_ham")
gc2 = nc_generator("c2"; display_name="c₂", algebra_id="ex4_ham")
d = [gnc_gen(SP, gd1), gnc_gen(SP, gd2)]
c = [gnc_gen(SP, gc1), gnc_gen(SP, gc2)]
I = gnc_one(SP); Z = gnc_zero(SP)

rels = NCRelation{ScalarPolyDomain, ScalarPoly}[]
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

sys = build_rewrite_system(presented_nc_algebra("ex4_ham", "FermionHam", SP, [gd1, gd2, gc1, gc2], rels),
    DegLexOrder([gd1, gd2, gc1, gc2]))
cert = check_confluence(sys)

n1 = d[1] * c[1]; n2 = d[2] * c[2]; N = n1 + n2
ε1 = scalar_var("ε1"); ε2 = scalar_var("ε2"); t = scalar_var("t"); s = scalar_var("s")
Δ = scalar_var("Δ"); Γ = scalar_var("Γ")

H = ε1 * n1 + ε2 * n2 + t * d[1] * c[2] + s * d[2] * c[1]
H_pair = Δ * d[1] * d[2] + Γ * c[2] * c[1]

eq_NH = decide_nc_equality(sys, nc_commutator(N, H), Z; cert=cert)
nf_NHp = normal_form(sys, nc_commutator(N, H_pair); cert=cert)
nf_c1H = normal_form(sys, nc_commutator(c[1], H); cert=cert)

println("[N, H] == 0: ", eq_NH.decision, " (verified ", length(eq_NH.trace.steps), " rewrite steps)")
println("[N, H_pair] = ", nf_NHp.polynomial)
println("[c₁, H] = ", nf_c1H.polynomial)
@assert eq_NH.decision == :EQUAL && eq_NH.trace_verified
@assert nf_c1H.polynomial == ε1 * c[1] + t * c[2]
println("Example 4 PASSED.")
