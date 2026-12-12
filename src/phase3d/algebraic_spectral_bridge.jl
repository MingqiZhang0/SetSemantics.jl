# Algebra Phase 3D — Exact Algebraic Spectral Bridge & Formal KernelChecked Field Homomorphism Theorems
#
# 1. Exact Algebraic Spectral Pipeline (Part XVIII):
#    User Matrix H over base field K
#    → GEN4D `characteristic_polynomial` & `minimal_polynomial`
#    → Phase 3C `analyze_characteristic_polynomial` (factorization + irreducibility)
#    → Phase 3D `algebraic_extension` L = K[x]/(f) for irreducible nonlinear factor f
#    → Canonical embedding ι : K → L & embedded matrix H_L
#    → Algebraic eigenvalue α = [x] (and second root -b - α for degree-2 factors!)
#    → GEN4D `exact_eigenspace(H_L, λ, D_L)` (reusing GEN4C exact linear solver)
#    → Exact diagonalization P⁻¹ H_L P = Λ when n linearly independent eigenvectors exist!
#
#    Mathematical honesty boundaries:
#    - Strictly distinguishes single-root extension K[x]/(f) (e.g. ℚ[x]/(x³-2)) from
#      a splitting field: NEVER claims a single root of an irreducible cubic gives the full spectrum!
#    - Strictly detects defective (non-diagonalizable) matrices without claiming diagonalization.
#    - Never masks nonzero exact residuals with floating-point tolerances.
#
# 2. Formal `KernelChecked` Theorems in SetSemantics (`_KERNEL_MAX_WORK` untouched):
#    - `prove_field_hom_preserves_nonzero`: any unital ring hom from a `DivisionRing` (or `Field`)
#      to a nontrivial `UnitalRing` maps every nonzero element to a nonzero element (constructive
#      injectivity core, no Excluded Middle).
#    - `prove_unital_hom_preserves_inverse_pair`: any unital ring hom maps any inverse pair
#      `(a, b)` with `a·b = 1` to `(f(a), f(b))` with `f(a)·f(b) = 1`.
#    - `prove_unital_hom_preserves_square`: any unital ring hom preserves square relations
#      `a·a = c ⇒ f(a)·f(a) = f(c)` (formal basis for quadratic extension homomorphisms).

# ---------------------------------------------------------------------------
# 1. Exact Algebraic Spectral Pipeline
# ---------------------------------------------------------------------------

"""
    algebraic_extension_from_factor(factor::UnivariatePolynomial;
        irreducibility_evidence=nothing, generator_name=:α, name=nothing) -> AlgebraicExtension

Constructs the verified field extension `L = K[x]/(factor)` directly from an
irreducible factor of a characteristic polynomial.
"""
function algebraic_extension_from_factor(
        factor::UnivariatePolynomial{D, C};
        irreducibility_evidence::Union{Nothing, IrreducibilityEvidence{D, C}} = nothing,
        generator_name::Symbol = :α,
        name::Union{Nothing, String} = nothing) where {D<:CoefficientDomain, C}
    return algebraic_extension(
        factor.ring.domain, factor;
        irreducibility_evidence=irreducibility_evidence,
        generator_name=generator_name,
        name=name
    )
end

struct AlgebraicEigenpairBranch
    factor::UnivariatePolynomial
    factor_multiplicity::Int
    extension::AlgebraicExtension
    extension_domain::AlgebraicExtensionDomain
    embedding::FieldEmbedding
    embedded_matrix::Matrix
    roots_in_extension::Vector{Any}
    eigenspaces::Vector{ExactEigenspaceResult}
    factor_splits_completely_in_extension::Bool
    status::Symbol                              # :SPLITS_IN_EXTENSION, :PARTIAL_SINGLE_ROOT_EXTENSION
    reason::String
end

struct ExactDiagonalizationResult
    domain::CoefficientDomain
    matrix::Matrix
    P::Matrix
    P_inv::Matrix
    eigenvalues::Vector{Any}
    Lambda::Matrix
    verified::Bool
    checks::Dict{Symbol, Bool}
    reason::String
end

struct AlgebraicSpectrumResult{D<:CoefficientDomain, C}
    status::Symbol                              # :EXACT_DIAGONALIZED_OVER_BASE, :EXACT_DIAGONALIZED_OVER_EXTENSION,
                                                # :EXACT_COMPLETE_DEFECTIVE, :PARTIAL_SINGLE_ROOT_EXTENSION,
                                                # :UNSUPPORTED, :INVALID_INPUT
    base_domain::D
    original_matrix::Matrix{C}
    charpoly::Union{Nothing, UnivariatePolynomial{D, C}}
    minpoly::Union{Nothing, UnivariatePolynomial{D, C}}
    factor_analysis::Union{Nothing, SpectralFactorAnalysis{D, C}}
    base_eigenspaces::Vector{ExactEigenspaceResult{D, C}}
    extension_branches::Vector{AlgebraicEigenpairBranch}
    diagonalization::Union{Nothing, ExactDiagonalizationResult}
    is_splitting_complete::Bool
    verified::Bool
    reason::String
end

function _build_exact_diagonalization(
        domain::D,
        A::Matrix{C},
        eigenvalues::Vector{Any},
        eigenvectors::Vector{Vector{C}}) where {D<:CoefficientDomain, C}
    n = size(A, 1)
    if length(eigenvectors) != n || length(eigenvalues) != n
        return nothing
    end
    P = Matrix{C}(undef, n, n)
    for j in 1:n, i in 1:n
        P[i, j] = eigenvectors[j][i]
    end
    inv_res = exact_matrix_inverse(domain, P)
    if !inv_res.invertible || inv_res.inverse === nothing
        return nothing
    end
    P_inv = inv_res.inverse
    Lambda = _exact_zero_matrix(domain, n, n)
    for j in 1:n
        Lambda[j, j] = coeff_coerce(domain, eigenvalues[j])
    end

    I_n = _exact_identity_matrix(domain, n)
    AP = _exact_matmul(domain, A, P)
    PL = _exact_matmul(domain, P, Lambda)
    sim = _exact_matmul(domain, P_inv, AP)

    checks = Dict{Symbol, Bool}(
        :P_left_inverse => (_exact_matmul(domain, P_inv, P) == I_n),
        :P_right_inverse => (_exact_matmul(domain, P, P_inv) == I_n),
        :AP_equals_PLambda => (AP == PL),
        :Pinv_A_P_equals_Lambda => (sim == Lambda),
    )
    ok = all(values(checks))
    return ExactDiagonalizationResult(
        domain, A, P, P_inv, eigenvalues, Lambda, ok, checks,
        ok ? "Exact diagonalization P⁻¹ A P = Λ verified over $(coeff_domain_name(domain))." :
             "Exact diagonalization check failed: $(checks)"
    )
end

"""
    compute_algebraic_spectrum(A::AbstractMatrix, base_domain::D;
        var=:λ, generator_name=:α) -> AlgebraicSpectrumResult{D, C}

Full exact algebraic spectral pipeline:
1. Computes `χ_A` and `m_A` via GEN4D and factors `χ_A` via Phase 3C.
2. Computes exact base-field eigenspaces for all linear factors via GEN4D `exact_eigenspace`.
3. For each irreducible nonlinear factor `f`:
   - Constructs `L = K[x]/(f)` and embeds `A` into `L` via `canonical_embedding(L)`.
   - Computes `exact_eigenspace(A_L, α, D_L)` for `α = [x]`.
   - For degree-2 factors `x² + bx + c`, also obtains the conjugate root `-b - α ∈ L`
     and computes its exact eigenspace in the SAME extension `L`!
   - For degree `>= 3` factors, honestly reports `:PARTIAL_SINGLE_ROOT_EXTENSION` unless
     all roots are found in `L` (NEVER confuses a single-root extension with a splitting field!).
4. When a single domain (either `K` or a single splitting extension `L`) supplies `n`
   linearly independent eigenvectors, constructs and independently verifies exact
   diagonalization `P⁻¹ A_L P = Λ`.
"""
function compute_algebraic_spectrum(
        A::AbstractMatrix,
        base_domain::D;
        var::Symbol = :λ,
        generator_name::Symbol = :α) where {D<:CoefficientDomain}
    C = coeff_type(base_domain)
    n, m = size(A)
    if n != m
        return AlgebraicSpectrumResult{D, C}(
            :INVALID_INPUT, base_domain, Matrix{C}(undef, 0, 0), nothing, nothing, nothing,
            ExactEigenspaceResult{D, C}[], AlgebraicEigenpairBranch[], nothing, false, false,
            "Square matrix required, got ($(n)×$(m)).")
    end
    if !coeff_is_field(base_domain)
        return AlgebraicSpectrumResult{D, C}(
            :UNSUPPORTED, base_domain, Matrix{C}(undef, 0, 0), nothing, nothing, nothing,
            ExactEigenspaceResult{D, C}[], AlgebraicEigenpairBranch[], nothing, false, false,
            "Base domain '$(coeff_domain_name(base_domain))' is not a verified field.")
    end

    Ae = Matrix{C}([coeff_coerce(base_domain, A[i, j]) for i in 1:n, j in 1:n])
    sfa = analyze_characteristic_polynomial(Ae, base_domain; var=var)
    if sfa.charpoly === nothing || sfa.factorization === nothing
        return AlgebraicSpectrumResult{D, C}(
            :UNSUPPORTED, base_domain, Ae, nothing, nothing, sfa,
            ExactEigenspaceResult{D, C}[], AlgebraicEigenpairBranch[], nothing, false, false,
            "Characteristic polynomial analysis failed: $(sfa.reason)")
    end

    mp_res = minimal_polynomial(Ae, base_domain; var=string(var))
    mp_poly = (mp_res.status == :SUCCESS && mp_res.polynomial !== nothing) ?
        from_exact_univariate_poly(sfa.charpoly.ring, mp_res.polynomial) : nothing

    # 1. Exact base-field eigenspaces
    base_es = ExactEigenspaceResult{D, C}[]
    base_eigs = Any[]
    base_vecs = Vector{C}[]
    for (lam, _) in sfa.linear_eigenvalues
        es = exact_eigenspace(Ae, lam, base_domain)
        push!(base_es, es)
        for v in es.basis_vectors
            push!(base_eigs, lam)
            push!(base_vecs, v)
        end
    end

    # 2. Nonlinear irreducible factors -> automatic field extensions
    branches = AlgebraicEigenpairBranch[]
    all_factors_split_in_their_ext = true
    fres = sfa.factorization

    for (i, (fac, mult)) in enumerate(fres.factors)
        deg = poly_degree(fac)
        deg <= 1 && continue
        ev = i <= length(fres.irreducibility_evidences) ? fres.irreducibility_evidences[i] : check_irreducibility(fac)
        if ev.status != :IRREDUCIBLE
            all_factors_split_in_their_ext = false
            continue
        end
        L = algebraic_extension_from_factor(fac; irreducibility_evidence=ev, generator_name=generator_name)
        DL = effective_coefficient_domain(L)
        emb = canonical_embedding(L; target_domain=DL)
        A_L = embed_matrix(emb, Ae)
        alpha = extension_generator(L)

        roots_L = Any[alpha]
        es_list = ExactEigenspaceResult[exact_eigenspace(A_L, alpha, DL)]

        splits_completely = false
        if deg == 2
            # Monic quadratic x^2 + b*x + c: second root in L is -b - α (Vieta's formula)
            b_coeff = poly_coeff(L.modulus, 1)
            beta = -embed_element(emb, b_coeff) - alpha
            if beta != alpha
                push!(roots_L, beta)
                push!(es_list, exact_eigenspace(A_L, beta, DL))
            end
            splits_completely = true
        else
            # Degree >= 3: K[x]/(f) guarantees ONE root α, NOT a splitting field!
            all_factors_split_in_their_ext = false
            splits_completely = false
        end

        br_status = splits_completely ? :SPLITS_IN_EXTENSION : :PARTIAL_SINGLE_ROOT_EXTENSION
        br_reason = splits_completely ?
            "Factor $(L.modulus) splits completely in $(L.name) with $(length(roots_L)) root(s)." :
            "Single-root extension $(L.name) provides 1 algebraic root $(alpha) of degree-$(deg) factor $(L.modulus); NOT a splitting field."
        push!(branches, AlgebraicEigenpairBranch(
            L.modulus, mult, L, DL, emb, A_L, roots_L, es_list,
            splits_completely, br_status, br_reason
        ))
    end

    # 3. Attempt exact diagonalization when all eigenvalues lie in a single field
    diag_res = nothing
    status = :PARTIAL_SINGLE_ROOT_EXTENSION
    splitting_complete = false

    if isempty(sfa.extension_required_factors) && fres.status == :COMPLETE_IRREDUCIBLE
        splitting_complete = true
        if length(base_vecs) == n
            diag_res = _build_exact_diagonalization(base_domain, Ae, base_eigs, base_vecs)
            status = (diag_res !== nothing && diag_res.verified) ? :EXACT_DIAGONALIZED_OVER_BASE : :EXACT_COMPLETE_DEFECTIVE
        else
            status = :EXACT_COMPLETE_DEFECTIVE
        end
    elseif length(branches) == 1 && branches[1].factor_splits_completely_in_extension && fres.status == :COMPLETE_IRREDUCIBLE
        # Single extension L contains all nonlinear roots; embed any base-field eigenvectors into L too!
        br = branches[1]
        DL = br.extension_domain
        CL = coeff_type(DL)
        emb = br.embedding
        all_eigs_L = Any[]
        all_vecs_L = Vector{CL}[]
        for k in eachindex(base_eigs)
            push!(all_eigs_L, embed_element(emb, base_eigs[k]))
            push!(all_vecs_L, embed_vector(emb, base_vecs[k]))
        end
        for es in br.eigenspaces
            for v in es.basis_vectors
                push!(all_eigs_L, es.eigenvalue)
                push!(all_vecs_L, v)
            end
        end
        splitting_complete = true
        if length(all_vecs_L) == n
            diag_res = _build_exact_diagonalization(DL, br.embedded_matrix, all_eigs_L, all_vecs_L)
            status = (diag_res !== nothing && diag_res.verified) ? :EXACT_DIAGONALIZED_OVER_EXTENSION : :EXACT_COMPLETE_DEFECTIVE
        else
            status = :EXACT_COMPLETE_DEFECTIVE
        end
    else
        status = :PARTIAL_SINGLE_ROOT_EXTENSION
        splitting_complete = false
    end

    res = AlgebraicSpectrumResult{D, C}(
        status, base_domain, Ae, sfa.charpoly, mp_poly, sfa,
        base_es, branches, diag_res, splitting_complete, false, ""
    )
    vchk = verify_algebraic_spectrum(res)
    final_reason = if status == :EXACT_DIAGONALIZED_OVER_BASE
        "Exact spectrum and diagonalization verified over base field $(coeff_domain_name(base_domain))."
    elseif status == :EXACT_DIAGONALIZED_OVER_EXTENSION
        "Exact algebraic spectrum and diagonalization P⁻¹ H P = Λ verified over $(branches[1].extension.name)."
    elseif status == :EXACT_COMPLETE_DEFECTIVE
        "All eigenvalues obtained exactly, but geometric multiplicity < n: matrix is defective (not diagonalizable)."
    else
        "Partial exact algebraic spectrum obtained ($(length(branches)) extension branch(es)); single-root extension is NOT a splitting field."
    end

    return AlgebraicSpectrumResult{D, C}(
        status, base_domain, Ae, sfa.charpoly, mp_poly, sfa,
        base_es, branches, diag_res, splitting_complete, vchk.verified, final_reason
    )
end

"""
    verify_algebraic_spectrum(res::AlgebraicSpectrumResult) -> NamedTuple

Independently verifies every component of an `AlgebraicSpectrumResult`:
1. Every base-field eigenspace satisfies `v != 0` and `A*v == λ*v`.
2. Every extension branch satisfies `verify_extension`, `verify_field_embedding`,
   `f(λ) == 0`, `v != 0`, and `A_L * v == λ * v` in exact extension arithmetic.
3. If `diagonalization !== nothing`, independently verifies `P_inv * P == I`,
   `A_L * P == P * Λ`, and `P_inv * A_L * P == Λ`.
"""
function verify_algebraic_spectrum(res::AlgebraicSpectrumResult{D, C}) where {D, C}
    checks = Dict{Symbol, Bool}()
    checks[:factorization_verified] = (res.factor_analysis !== nothing && res.factor_analysis.factorization_verified)

    # Check base eigenspaces
    base_ok = true
    for es in res.base_eigenspaces
        es.verified || (base_ok = false)
        for v in es.basis_vectors
            all(x -> coeff_iszero(res.base_domain, x), v) && (base_ok = false)
            Av = _dom_matvec(res.base_domain, res.original_matrix, v)
            lv = [coeff_mul(res.base_domain, es.eigenvalue, x) for x in v]
            _dom_vec_eq(res.base_domain, Av, lv) || (base_ok = false)
        end
    end
    checks[:base_eigenspaces_verified] = base_ok

    # Check extension branches
    br_ok = true
    for br in res.extension_branches
        verify_extension(br.extension).is_field_verified || (br_ok = false)
        verify_field_embedding(br.embedding).verified || (br_ok = false)
        DL = br.extension_domain
        for (idx, es) in enumerate(br.eigenspaces)
            lam = br.roots_in_extension[idx]
            # Check f(lam) == 0
            fval = _eval_poly_in_ext(br.factor, br.embedding, lam)
            coeff_iszero(DL, fval) || (br_ok = false)
            es.verified || (br_ok = false)
            for v in es.basis_vectors
                all(x -> coeff_iszero(DL, x), v) && (br_ok = false)
                Av = _dom_matvec(DL, br.embedded_matrix, v)
                lv = [coeff_mul(DL, lam, x) for x in v]
                _dom_vec_eq(DL, Av, lv) || (br_ok = false)
            end
        end
    end
    checks[:extension_branches_verified] = br_ok

    # Check diagonalization if present
    if res.diagonalization !== nothing
        d = res.diagonalization
        dom = d.domain
        n = size(d.matrix, 1)
        I_n = _exact_identity_matrix(dom, n)
        checks[:diagonalization_verified] =
            (_exact_matmul(dom, d.P_inv, d.P) == I_n) &&
            (_exact_matmul(dom, d.matrix, d.P) == _exact_matmul(dom, d.P, d.Lambda)) &&
            (_exact_matmul(dom, d.P_inv, _exact_matmul(dom, d.matrix, d.P)) == d.Lambda)
    end

    ok = all(values(checks))
    return (verified = ok, checks = checks,
            reason = ok ? "Independently verified algebraic spectrum." :
                          "Algebraic spectrum verification failed: $(checks)")
end

# ---------------------------------------------------------------------------
# 2. Formal KernelChecked Theorems in SetSemantics (Part XX)
# ---------------------------------------------------------------------------

"""
    field_hom_preserves_nonzero_formula(K::DivisionRing, L::UnitalRing, f_sym::FormalTerm)

Formula: `∀a ∈ K, ¬(a =_K 0_K(a)) ⇒ ¬(f(a) =_L 0_L(f(a)))`.
Constructive core of injectivity of any unital homomorphism from a field / division ring
into a nontrivial unital ring (requires NO Excluded Middle!).
"""
function field_hom_preserves_nonzero_formula(K::DivisionRing, L::UnitalRing, f_sym::FormalTerm)
    SK = algebra_carrier(K).symbol
    SL = algebra_carrier(L).symbol
    zK = zero_sym(K.unital_ring)
    zL = zero_sym(L)
    return forall_in(SK) do a, ctx_a
        fa = apply_term(f_sym, a; context=ctx_a)
        implies_formula(
            not_formula(element_equality_formula(SK, a, apply_term(zK, a; context=ctx_a); formation_context=ctx_a)),
            not_formula(element_equality_formula(SL, fa, apply_term(zL, fa; context=ctx_a); formation_context=ctx_a))
        )
    end
end

"""
    prove_field_hom_preserves_nonzero(theory, K::DivisionRing, L::UnitalRing,
        L_nontriv::AlgebraicEvidence, hom::UnitalRingHomomorphism; key, name) -> (TheorySnapshot, Theorem)

`KernelChecked` theorem: Any unital ring homomorphism `f : K → L` from a `DivisionRing`
(or `Field`) `K` into a nontrivial `UnitalRing` `L` maps every nonzero element of `K` to
a nonzero element of `L`.
"""
function prove_field_hom_preserves_nonzero(
        theory::TheorySnapshot,
        K::DivisionRing,
        L::UnitalRing,
        L_nontriv::AlgebraicEvidence,
        hom::UnitalRingHomomorphism;
        key::String = "$(operation_key(multiplicative_operation(K.unital_ring))).hom_preserves_nonzero",
        name::String = "Unital homomorphism from a DivisionRing/Field to a nontrivial ring preserves nonzero elements")
    _verify_division_ring_in_theory(theory, K, "prove_field_hom_preserves_nonzero domain")
    _verify_unital_ring_in_theory(theory, L, "prove_field_hom_preserves_nonzero codomain")
    _verify_evidence(theory, L_nontriv, nontrivial_ring_formula(L), "codomain nontriviality")
    structure_identity(hom.domain_ring) == structure_identity(K.unital_ring) ||
        throw(ArgumentError("hom.domain_ring does not match K.unital_ring"))
    structure_identity(hom.codomain_ring) == structure_identity(L) ||
        throw(ArgumentError("hom.codomain_ring does not match L"))

    # Prove 0_L * x = 0_L in L via Phase 2A theorem
    theory, add_lc_L = prove_left_cancellation(theory, L.ring.additive.group)
    theory, lz_L = prove_ring_left_zero_absorption(theory, L.ring, add_lc_L)

    SK = algebra_carrier(K).symbol
    SL = algebra_carrier(L).symbol
    f_sym = hom.ring_hom.additive_hom.map_sym
    oK = one_sym(K.unital_ring)
    zL = zero_sym(L)
    oL = one_sym(L)

    mulK = multiplicative_operation(K.unital_ring)
    PK = mulK.presentation.product_carrier.symbol
    m1K = mulK.presentation.proj1_sym; m2K = mulK.presentation.proj2_sym; opK = mulK.op_sym

    mulL = multiplicative_operation(L)
    PL = mulL.presentation.product_carrier.symbol
    m1L = mulL.presentation.proj1_sym; m2L = mulL.presentation.proj2_sym; opL = mulL.op_sym

    target = field_hom_preserves_nonzero_formula(K, L, f_sym)

    prems = (
        _premise_for(K.nonzero_inverses),                                        # 1: K nonzero inverses
        TopLevelAxiomPremise(declaration_ref(mulK.presentation.pair_exists)),    # 2: PK pair exists
        TopLevelAxiomPremise(declaration_ref(mulL.presentation.pair_exists)),    # 3: PL pair exists
        _premise_for(hom.ring_hom.preserves_multiplication),                     # 4: f preserves mul
        _premise_for(hom.preserves_one),                                         # 5: f(1_K) = 1_L
        TheoremPremise(declaration_ref(lz_L)),                                   # 6: 0_L * x = 0_L
        _premise_for(L.ring.additive.group.monoid.identity_constant),            # 7: 0_L constant
        _premise_for(L_nontriv),                                                 # 8: ¬(∀y∈L, 0_L(y)=1_L(y))
        AdmissionAssumptionPremise(algebra_carrier(L).sym_ref),                  # 9: SL sym
        AdmissionAssumptionPremise(algebra_carrier(L).trans_ref),                # 10: SL trans
        AdmissionAssumptionPremise(hom.ring_hom.additive_hom.map_resp_ref),      # 11: f respects =
    )

    bt = _CertBuilder()
    av = ParameterTerm("fhnz_a", ObjectKind)
    bv = ParameterTerm("fhnz_b", ObjectKind)
    pK = ParameterTerm("fhnz_pK", ObjectKind)
    pL = ParameterTerm("fhnz_pL", ObjectKind)
    yv = ParameterTerm("fhnz_y", ObjectKind)

    ctx = FormationContext(
        membership_formula(av, SK), membership_formula(bv, SK),
        membership_formula(pK, PK), membership_formula(pL, PL),
        membership_formula(yv, SL))

    fa = apply_term(f_sym, av; context=ctx)
    fb = apply_term(f_sym, bv; context=ctx)
    oKa = apply_term(oK, av; context=ctx)
    foKa = apply_term(f_sym, oKa; context=ctx)
    m1pK = apply_term(m1K, pK; context=ctx); m2pK = apply_term(m2K, pK; context=ctx); mulpK = apply_term(opK, pK; context=ctx)
    fm1pK = apply_term(f_sym, m1pK; context=ctx); fm2pK = apply_term(f_sym, m2pK; context=ctx); fmulpK = apply_term(f_sym, mulpK; context=ctx)
    m1pL = apply_term(m1L, pL; context=ctx); m2pL = apply_term(m2L, pL; context=ctx); mulpL = apply_term(opL, pL; context=ctx)
    zLfa = apply_term(zL, fa; context=ctx)
    zLm2pL = apply_term(zL, m2pL; context=ctx)
    zLy = apply_term(zL, yv; context=ctx)
    oLy = apply_term(oL, yv; context=ctx)

    # Bound hypothesis indices:
    # 1..11 = prems
    # 12 = a ∈ SK
    # 13 = ¬(a = 0_K(a))
    # 14 = f(a) = 0_L(f(a))
    # 15 = b ∈ SK, 16 = inv_prop(a, b)
    # 17 = pK ∈ PK, 18 = (m1K(pK) = a ∧ m2K(pK) = b)
    # 19 = pL ∈ PL, 20 = (m1L(pL) = f(a) ∧ m2L(pL) = f(b))
    # 21 = y ∈ SL

    h_sym = _hyp!(bt, 9); h_trans = _hyp!(bt, 10); h_fresp = _hyp!(bt, 11)

    # mulK(pK) = 1_K(a)
    h_pK_eqs = _hyp!(bt, 18)
    h_m1pK_a = _and_l!(bt, h_pK_eqs); h_m2pK_b = _and_r!(bt, h_pK_eqs)
    h_inv_pp = _forall_elim!(bt, _forall_elim!(bt, _hyp!(bt, 16), pK), pK)
    h_mulpK_oKa = _imp_elim!(bt, _and_l!(bt, h_inv_pp), h_pK_eqs)

    # f(mulK(pK)) = f(1_K(a)) = 1_L(y)
    h_fmulpK_foKa = _imp_elim!(bt, _forall_elim!(bt, _forall_elim!(bt, h_fresp, mulpK), oKa), h_mulpK_oKa)
    h_foKa_oLy = _forall_elim!(bt, _forall_elim!(bt, _hyp!(bt, 5), av), yv)
    h_fmulpK_oLy = _eq_trans!(bt, h_trans, fmulpK, foKa, oLy, h_fmulpK_foKa, h_foKa_oLy)

    # m1L(pL) = f(a) = f(m1K(pK)) and m2L(pL) = f(b) = f(m2K(pK))
    h_pL_eqs = _hyp!(bt, 20)
    h_m1pL_fa = _and_l!(bt, h_pL_eqs); h_m2pL_fb = _and_r!(bt, h_pL_eqs)
    h_fm1pK_fa = _imp_elim!(bt, _forall_elim!(bt, _forall_elim!(bt, h_fresp, m1pK), av), h_m1pK_a)
    h_fm2pK_fb = _imp_elim!(bt, _forall_elim!(bt, _forall_elim!(bt, h_fresp, m2pK), bv), h_m2pK_b)
    h_m1pL_fm1pK = _eq_chain!(bt, h_trans, h_sym, [(m1pL, fa, h_m1pL_fa), (fa, fm1pK, :sym, h_fm1pK_fa)])
    h_m2pL_fm2pK = _eq_chain!(bt, h_trans, h_sym, [(m2pL, fb, h_m2pL_fb), (fb, fm2pK, :sym, h_fm2pK_fb)])

    # preserves_mul: f(mulK(pK)) = mulL(pL)
    h_fmulpK_mulpL = _imp_elim!(bt, _forall_elim!(bt, _forall_elim!(bt, _hyp!(bt, 4), pK), pL),
        _and_intro!(bt, h_m1pL_fm1pK, h_m2pL_fm2pK))

    # m1L(pL) = f(a) = 0_L(f(a)) = 0_L(m2L(pL)) => mulL(pL) = 0_L(m2L(pL))
    h_zLfa_zLm2pL = _forall_elim!(bt, _forall_elim!(bt, _hyp!(bt, 7), fa), m2pL)
    h_m1pL_zLm2pL = _eq_chain!(bt, h_trans, h_sym, [
        (m1pL, fa, h_m1pL_fa),
        (fa, zLfa, _hyp!(bt, 14)),
        (zLfa, zLm2pL, h_zLfa_zLm2pL)
    ])
    h_mulpL_zLm2pL = _imp_elim!(bt, _forall_elim!(bt, _hyp!(bt, 6), pL), h_m1pL_zLm2pL)
    h_zLm2pL_zLy = _forall_elim!(bt, _forall_elim!(bt, _hyp!(bt, 7), m2pL), yv)

    # Therefore 0_L(y) = 1_L(y)
    h_zLy_oLy = _eq_chain!(bt, h_trans, h_sym, [
        (zLy, zLm2pL, :sym, h_zLm2pL_zLy),
        (zLm2pL, mulpL, :sym, h_mulpL_zLm2pL),
        (mulpL, fmulpK, :sym, h_fmulpK_mulpL),
        (fmulpK, oLy, h_fmulpK_oLy)
    ])

    # ∀y ∈ SL, 0_L(y) = 1_L(y) -> contradicts L_nontriv!
    all_zero_eq_one = forall_in(SL, y -> element_equality_formula(SL, apply_term(zL, y), apply_term(oL, y)))
    n_all_y = _forall_intro!(bt, all_zero_eq_one, yv, h_zLy_oLy)
    n_bot = _imp_elim!(bt, _hyp!(bt, 8), n_all_y)

    # Close existentials pL, pK, b
    ex_pL = _forall_elim!(bt, _forall_elim!(bt, _hyp!(bt, 3), fa), fb)
    n_pL = _exists_elim!(bt, ex_pL, pL, n_bot)

    ex_pK = _forall_elim!(bt, _forall_elim!(bt, _hyp!(bt, 2), av), bv)
    n_pK = _exists_elim!(bt, ex_pK, pK, n_pL)

    ex_b = _imp_elim!(bt, _forall_elim!(bt, _hyp!(bt, 1), av), _hyp!(bt, 13))
    n_b = _exists_elim!(bt, ex_b, bv, n_pK)

    fa_a = target
    imp_f = substitute_bound(fa_a.body, av)
    not_fa_eq = imp_f.consequent
    n_not_fa = _imp_intro!(bt, not_fa_eq.antecedent, n_b)
    n_imp = _imp_intro!(bt, imp_f.antecedent, n_not_fa)
    node = _forall_intro!(bt, fa_a, av, n_imp)

    return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(bt, node)))
end

"""
    unital_hom_preserves_inverse_pair_formula(R::UnitalRing, S::UnitalRing, f_sym::FormalTerm)

Formula:
`∀p ∈ P_{R,·}, mul_R(p) =_R 1_R(m1(p)) ⇒ ∀q ∈ P_{S,·}, (m1(q) =_S f(m1(p)) ∧ m2(q) =_S f(m2(p))) ⇒ mul_S(q) =_S 1_S(m1(q))`.
"""
function unital_hom_preserves_inverse_pair_formula(R::UnitalRing, S::UnitalRing, f_sym::FormalTerm)
    SR = algebra_carrier(R).symbol; SS = algebra_carrier(S).symbol
    mulR = multiplicative_operation(R); PR = mulR.presentation.product_carrier.symbol
    m1R = mulR.presentation.proj1_sym; m2R = mulR.presentation.proj2_sym; opR = mulR.op_sym
    mulS = multiplicative_operation(S); PS = mulS.presentation.product_carrier.symbol
    m1S = mulS.presentation.proj1_sym; m2S = mulS.presentation.proj2_sym; opS = mulS.op_sym
    oR = one_sym(R); oS = one_sym(S)

    return forall_in(PR) do p, ctx_p
        m1p = apply_term(m1R, p; context=ctx_p)
        m2p = apply_term(m2R, p; context=ctx_p)
        implies_formula(
            element_equality_formula(SR, apply_term(opR, p; context=ctx_p), apply_term(oR, m1p; context=ctx_p); formation_context=ctx_p),
            forall_in(PS; context=ctx_p) do q, ctx_q
                m1q = apply_term(m1S, q; context=ctx_q)
                m2q = apply_term(m2S, q; context=ctx_q)
                implies_formula(
                    and_formula(
                        element_equality_formula(SS, m1q, apply_term(f_sym, m1p; context=ctx_q); formation_context=ctx_q),
                        element_equality_formula(SS, m2q, apply_term(f_sym, m2p; context=ctx_q); formation_context=ctx_q)
                    ),
                    element_equality_formula(SS, apply_term(opS, q; context=ctx_q), apply_term(oS, m1q; context=ctx_q); formation_context=ctx_q)
                )
            end
        )
    end
end

"""
    prove_unital_hom_preserves_inverse_pair(theory, hom::UnitalRingHomomorphism; key, name) -> (TheorySnapshot, Theorem)

`KernelChecked` theorem: Any `UnitalRingHomomorphism` `f : R → S` preserves multiplicative
inverse pairs (`a·b = 1_R ⇒ f(a)·f(b) = 1_S`).
"""
function prove_unital_hom_preserves_inverse_pair(
        theory::TheorySnapshot,
        hom::UnitalRingHomomorphism;
        key::String = "$(operation_key(multiplicative_operation(hom.domain_ring))).hom_preserves_inv_pair",
        name::String = "UnitalRingHomomorphism preserves multiplicative inverse pairs (ab = 1 ⇒ f(a)f(b) = 1)")
    R = hom.domain_ring
    S = hom.codomain_ring
    _verify_unital_ring_in_theory(theory, R, "prove_unital_hom_preserves_inverse_pair domain")
    _verify_unital_ring_in_theory(theory, S, "prove_unital_hom_preserves_inverse_pair codomain")

    f_sym = hom.ring_hom.additive_hom.map_sym
    mulR = multiplicative_operation(R); PR = mulR.presentation.product_carrier.symbol
    m1R = mulR.presentation.proj1_sym; opR = mulR.op_sym
    mulS = multiplicative_operation(S); PS = mulS.presentation.product_carrier.symbol
    m1S = mulS.presentation.proj1_sym; opS = mulS.op_sym
    oR = one_sym(R); oS = one_sym(S)

    target = unital_hom_preserves_inverse_pair_formula(R, S, f_sym)
    prems = (
        _premise_for(hom.ring_hom.preserves_multiplication),                # 1: f preserves mul
        _premise_for(hom.preserves_one),                                    # 2: f(1_R) = 1_S
        AdmissionAssumptionPremise(hom.ring_hom.additive_hom.map_resp_ref), # 3: f respects =
        AdmissionAssumptionPremise(algebra_carrier(S).sym_ref),             # 4: SS sym
        AdmissionAssumptionPremise(algebra_carrier(S).trans_ref),           # 5: SS trans
    )

    bt = _CertBuilder()
    pv = ParameterTerm("hpip_p", ObjectKind)
    qv = ParameterTerm("hpip_q", ObjectKind)
    ctx = FormationContext(membership_formula(pv, PR), membership_formula(qv, PS))

    m1p = apply_term(m1R, pv; context=ctx)
    mulp = apply_term(opR, pv; context=ctx)
    oRm1p = apply_term(oR, m1p; context=ctx)
    fmulp = apply_term(f_sym, mulp; context=ctx)
    foRm1p = apply_term(f_sym, oRm1p; context=ctx)
    m1q = apply_term(m1S, qv; context=ctx)
    mulq = apply_term(opS, qv; context=ctx)
    oSm1q = apply_term(oS, m1q; context=ctx)

    # hyps: 1..5=prems, 6=p∈PR, 7=(mulp = oR(m1p)), 8=q∈PS, 9=(m1q=f(m1p) ∧ m2q=f(m2p))
    h_fmulp_mulq = _imp_elim!(bt, _forall_elim!(bt, _forall_elim!(bt, _hyp!(bt, 1), pv), qv), _hyp!(bt, 9))
    h_fmulp_foR = _imp_elim!(bt, _forall_elim!(bt, _forall_elim!(bt, _hyp!(bt, 3), mulp), oRm1p), _hyp!(bt, 7))
    h_foR_oS = _forall_elim!(bt, _forall_elim!(bt, _hyp!(bt, 2), m1p), m1q)
    h_mulq_oS = _eq_chain!(bt, _hyp!(bt, 5), _hyp!(bt, 4), [
        (mulq, fmulp, :sym, h_fmulp_mulq),
        (fmulp, foRm1p, h_fmulp_foR),
        (foRm1p, oSm1q, h_foR_oS)
    ])

    fa_p = target
    imp_p = substitute_bound(fa_p.body, pv)
    fa_q = imp_p.consequent
    imp_q = substitute_bound(fa_q.body, qv)

    node = _forall_intro!(bt, fa_p, pv,
        _imp_intro!(bt, imp_p.antecedent,
            _forall_intro!(bt, fa_q, qv,
                _imp_intro!(bt, imp_q.antecedent, h_mulq_oS))))

    return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(bt, node)))
end

"""
    unital_hom_preserves_square_formula(R::UnitalRing, S::UnitalRing, f_sym::FormalTerm)

Formula:
`∀a, c ∈ R, (∀p ∈ P_{R,·}, (m1(p)=a ∧ m2(p)=a) ⇒ mul_R(p)=c) ⇒ (∀q ∈ P_{S,·}, (m1(q)=f(a) ∧ m2(q)=f(a)) ⇒ mul_S(q)=f(c))`.
"""
function unital_hom_preserves_square_formula(R::UnitalRing, S::UnitalRing, f_sym::FormalTerm)
    SR = algebra_carrier(R).symbol; SS = algebra_carrier(S).symbol
    mulR = multiplicative_operation(R); PR = mulR.presentation.product_carrier.symbol
    m1R = mulR.presentation.proj1_sym; m2R = mulR.presentation.proj2_sym; opR = mulR.op_sym
    mulS = multiplicative_operation(S); PS = mulS.presentation.product_carrier.symbol
    m1S = mulS.presentation.proj1_sym; m2S = mulS.presentation.proj2_sym; opS = mulS.op_sym

    return forall_in(SR) do a, ctx_a
        forall_in(SR; context=ctx_a) do c, ctx_ac
            fa_t = apply_term(f_sym, a; context=ctx_ac)
            fc_t = apply_term(f_sym, c; context=ctx_ac)
            implies_formula(
                forall_in(PR; context=ctx_ac) do p, ctx_p
                    implies_formula(
                        and_formula(
                            element_equality_formula(SR, apply_term(m1R, p; context=ctx_p), a; formation_context=ctx_p),
                            element_equality_formula(SR, apply_term(m2R, p; context=ctx_p), a; formation_context=ctx_p)
                        ),
                        element_equality_formula(SR, apply_term(opR, p; context=ctx_p), c; formation_context=ctx_p)
                    )
                end,
                forall_in(PS; context=ctx_ac) do q, ctx_q
                    implies_formula(
                        and_formula(
                            element_equality_formula(SS, apply_term(m1S, q; context=ctx_q), fa_t; formation_context=ctx_q),
                            element_equality_formula(SS, apply_term(m2S, q; context=ctx_q), fa_t; formation_context=ctx_q)
                        ),
                        element_equality_formula(SS, apply_term(opS, q; context=ctx_q), fc_t; formation_context=ctx_q)
                    )
                end
            )
        end
    end
end

"""
    prove_unital_hom_preserves_square(theory, hom::UnitalRingHomomorphism; key, name) -> (TheorySnapshot, Theorem)

`KernelChecked` theorem: Any `UnitalRingHomomorphism` `f : R → S` preserves square relations
`a² = c ⇒ f(a)² = f(c)`.
"""
function prove_unital_hom_preserves_square(
        theory::TheorySnapshot,
        hom::UnitalRingHomomorphism;
        key::String = "$(operation_key(multiplicative_operation(hom.domain_ring))).hom_preserves_square",
        name::String = "UnitalRingHomomorphism preserves square relations (a² = c ⇒ f(a)² = f(c))")
    R = hom.domain_ring
    S = hom.codomain_ring
    _verify_unital_ring_in_theory(theory, R, "prove_unital_hom_preserves_square domain")
    _verify_unital_ring_in_theory(theory, S, "prove_unital_hom_preserves_square codomain")

    SR = algebra_carrier(R).symbol
    f_sym = hom.ring_hom.additive_hom.map_sym
    mulR = multiplicative_operation(R); PR = mulR.presentation.product_carrier.symbol
    m1R = mulR.presentation.proj1_sym; m2R = mulR.presentation.proj2_sym; opR = mulR.op_sym
    mulS = multiplicative_operation(S); PS = mulS.presentation.product_carrier.symbol
    m1S = mulS.presentation.proj1_sym; m2S = mulS.presentation.proj2_sym; opS = mulS.op_sym

    target = unital_hom_preserves_square_formula(R, S, f_sym)
    prems = (
        TopLevelAxiomPremise(declaration_ref(mulR.presentation.pair_exists)), # 1: PR pair exists
        _premise_for(hom.ring_hom.preserves_multiplication),                  # 2: f preserves mul
        AdmissionAssumptionPremise(hom.ring_hom.additive_hom.map_resp_ref),   # 3: f respects =
        AdmissionAssumptionPremise(algebra_carrier(S).sym_ref),               # 4: SS sym
        AdmissionAssumptionPremise(algebra_carrier(S).trans_ref),             # 5: SS trans
    )

    bt = _CertBuilder()
    av = ParameterTerm("hps_a", ObjectKind)
    cv = ParameterTerm("hps_c", ObjectKind)
    qv = ParameterTerm("hps_q", ObjectKind)
    pv = ParameterTerm("hps_p", ObjectKind)
    ctx = FormationContext(
        membership_formula(av, SR), membership_formula(cv, SR),
        membership_formula(qv, PS), membership_formula(pv, PR))

    fa = apply_term(f_sym, av; context=ctx)
    fc = apply_term(f_sym, cv; context=ctx)
    m1p = apply_term(m1R, pv; context=ctx); m2p = apply_term(m2R, pv; context=ctx); mulp = apply_term(opR, pv; context=ctx)
    fm1p = apply_term(f_sym, m1p; context=ctx); fm2p = apply_term(f_sym, m2p; context=ctx); fmulp = apply_term(f_sym, mulp; context=ctx)
    m1q = apply_term(m1S, qv; context=ctx); m2q = apply_term(m2S, qv; context=ctx); mulq = apply_term(opS, qv; context=ctx)

    # hyps: 1..5=prems, 6=a∈SR, 7=c∈SR, 8=(a²=c), 9=q∈PS, 10=(m1q=fa ∧ m2q=fa), 11=p∈PR, 12=(m1p=a ∧ m2p=a)
    h_sym = _hyp!(bt, 4); h_trans = _hyp!(bt, 5); h_fresp = _hyp!(bt, 3)

    h_p_eqs = _hyp!(bt, 12)
    h_m1p_a = _and_l!(bt, h_p_eqs); h_m2p_a = _and_r!(bt, h_p_eqs)
    h_mulp_c = _imp_elim!(bt, _forall_elim!(bt, _hyp!(bt, 8), pv), h_p_eqs)
    h_fmulp_fc = _imp_elim!(bt, _forall_elim!(bt, _forall_elim!(bt, h_fresp, mulp), cv), h_mulp_c)

    h_q_eqs = _hyp!(bt, 10)
    h_m1q_fa = _and_l!(bt, h_q_eqs); h_m2q_fa = _and_r!(bt, h_q_eqs)
    h_fm1p_fa = _imp_elim!(bt, _forall_elim!(bt, _forall_elim!(bt, h_fresp, m1p), av), h_m1p_a)
    h_fm2p_fa = _imp_elim!(bt, _forall_elim!(bt, _forall_elim!(bt, h_fresp, m2p), av), h_m2p_a)
    h_m1q_fm1p = _eq_chain!(bt, h_trans, h_sym, [(m1q, fa, h_m1q_fa), (fa, fm1p, :sym, h_fm1p_fa)])
    h_m2q_fm2p = _eq_chain!(bt, h_trans, h_sym, [(m2q, fa, h_m2q_fa), (fa, fm2p, :sym, h_fm2p_fa)])

    h_fmulp_mulq = _imp_elim!(bt, _forall_elim!(bt, _forall_elim!(bt, _hyp!(bt, 2), pv), qv),
        _and_intro!(bt, h_m1q_fm1p, h_m2q_fm2p))
    h_mulq_fc = _eq_chain!(bt, h_trans, h_sym, [(mulq, fmulp, :sym, h_fmulp_mulq), (fmulp, fc, h_fmulp_fc)])

    ex_p = _forall_elim!(bt, _forall_elim!(bt, _hyp!(bt, 1), av), av)
    n_p = _exists_elim!(bt, ex_p, pv, h_mulq_fc)

    fa_a = target
    fa_c = substitute_bound(fa_a.body, av)
    imp_f = substitute_bound(fa_c.body, cv)
    fa_q = imp_f.consequent
    imp_q = substitute_bound(fa_q.body, qv)

    node = _forall_intro!(bt, fa_a, av,
        _forall_intro!(bt, fa_c, cv,
            _imp_intro!(bt, imp_f.antecedent,
                _forall_intro!(bt, fa_q, qv,
                    _imp_intro!(bt, imp_q.antecedent, n_p)))))

    return declare_theorem(theory, key, name, target, checked_proof(theory, target, prems, _finish(bt, node)))
end
