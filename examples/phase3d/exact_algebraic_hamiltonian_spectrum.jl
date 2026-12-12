# Phase 3D Example: Longitudinal Exact Algebraic Hamiltonian Spectrum
#
# User Matrix H = [2 3; 3 -2] over ℚ
# → GEN4D characteristic_polynomial χ_H(λ) = λ² - 13
# → Phase 3C factorization & irreducibility
# → Phase 3D automatic field extension L = ℚ[λ]/(λ² - 13)
# → Exact algebraic eigenvalues ±α (α² = 13)
# → GEN4C/GEN4D exact eigenspaces
# → Exact diagonalization P⁻¹ H P = diag(α, -α)
#
# Plus 3×3 companion matrix C of x³ - 2 showing honest :PARTIAL_SINGLE_ROOT_EXTENSION.

using Algebra

println("=== Phase 3D Example 4: Exact Algebraic Hamiltonian Spectrum ===")

Q = RationalDomain()

# 1. 2×2 Hamiltonian H = [2 3; 3 -2]
H = [2 3; 3 -2]
sp = compute_algebraic_spectrum(H, Q; var=:λ, generator_name=:α)
@assert sp.status == :EXACT_DIAGONALIZED_OVER_EXTENSION
@assert sp.verified
@assert sp.is_splitting_complete
@assert verify_algebraic_spectrum(sp).verified

br = sp.extension_branches[1]
println("1. H = [2 3; 3 -2]:")
println("   χ_H(λ) = ", sp.charpoly)
println("   Automatic extension L = ", br.extension.name)
println("   Exact eigenvalues in L: ", br.roots_in_extension)
for es in br.eigenspaces
    println("   Eigenspace for λ = ", es.eigenvalue, ": basis = ", es.basis_vectors)
end
diag = sp.diagonalization
println("   Exact diagonalization verified: P⁻¹ H P = Λ ? ", diag.verified)
println("   Λ = ", diag.Lambda)

# 2. 3×3 Companion Matrix C of x³ - 2 (honest single-root extension, NOT splitting field!)
C = [0 0 2; 1 0 0; 0 1 0]
sp3 = compute_algebraic_spectrum(C, Q; var=:λ, generator_name=:β)
@assert sp3.status == :PARTIAL_SINGLE_ROOT_EXTENSION
@assert !sp3.is_splitting_complete
@assert sp3.verified
@assert verify_algebraic_spectrum(sp3).verified
br3 = sp3.extension_branches[1]
@assert length(br3.roots_in_extension) == 1
@assert br3.eigenspaces[1].geometric_multiplicity == 1
println("\n2. Companion matrix C of λ³ - 2:")
println("   χ_C(λ) = ", sp3.charpoly)
println("   Status: ", sp3.status, " (is_splitting_complete = ", sp3.is_splitting_complete, ")")
println("   Obtained algebraic eigenvalue: ", br3.roots_in_extension[1])
println("   Verified nonzero eigenvector: ", br3.eigenspaces[1].basis_vectors[1])
println("=== PASS ===")
