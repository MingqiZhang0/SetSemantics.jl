# Algebra.jl — Long-Term Mathematical Roadmap

`Algebra.jl` aims to cover abstract algebra as broadly and rigorously as possible within the MathConstructs ecosystem, with strict mathematical definitions, genuine mathematical constructions, `KernelChecked` proofs over `SetSemantics`, and computable representations where effective algorithms exist.

## Maturity Dimensions (Non-Linear)

Every mathematical module is tracked independently across 8 dimensions:

| Dimension | Meaning |
|---|---|
| **Defined** | Formal mathematical definitions and conventions explicitly recorded |
| **Representable** | Genuine mathematical objects representable in `Algebra.jl` |
| **Qualified** | Formation and evidence verified against a `TheorySnapshot` |
| **Constructible** | Legitimate mathematical construction path (not merely assumed existence) |
| **Provable** | Representative theorems `KernelChecked` by `SetSemantics` |
| **Composable** | Participates in downstream structures and theorem chains (`TheoremPremise`) |
| **Reproducible** | Portable `TheoryBundle` in-process and fresh-process replay |
| **Computable** | Effective algorithms for appropriate concrete representations |

---

## Domain Tracks & Mathematical Dependencies

### Track A — Universal Algebra
- **Scope**: Multi-sorted operation signatures, nullary/unary/binary/$n$-ary operations, term algebras, identities, conditional identities, congruences, subalgebras, direct products, free algebras, varieties, Fundamental Homomorphism Theorem, Birkhoff HSP Theorem, equational logic.
- **Dependencies**: `SetSemantics` (setoids, total maps, product presentations). Quotients/congruences and free term algebras require `SetTheory` quotient-set & inductive/comprehension carrier support.
- **Phase 1B Status**: Multi-sorted `OperationSignature`, `SingletonCarrier`/`NullaryOperation`, `UnaryOperation`, `BinaryOperation`, `HeterogeneousBinaryOperation`, `TernaryOperation`, `AlgTerm` + `elaborate_term_equation`, and equational chain proof helper (`_eq_chain!`, `_op_congruence!`) established.
- **Phase 2C Status**: Generic multi-sorted finite generated subalgebras (`generate_subalgebra`, `verify_generated_subalgebra`), generated subgroups/subrings/submodules/ideals, generated congruences & quotient realization (`generate_congruence`, `realize_generated_quotient`), effective free monoids/term algebras/associative algebras, finite free objects, ST1+ST2 universal product pairing (`KernelChecked`), and presentation homomorphisms bridging GEN4B–GEN4D established. Full `Pkg.test()` regression **958/958 PASS** (`9m29.8s`). Infinite inductive free carriers documented in `docs/adr/ADR-001-infinite-free-objects-foundation-boundary.md`.

### Track B — Basic Algebra & Group Theory
- **Scope**: Magma, Quasigroup, Loop, Semigroup, Monoid, Group, AbelianGroup, Subgroup, NormalSubgroup, Coset, QuotientGroup, Isomorphism Theorems (1st/2nd/3rd), Group Actions, Free Groups, Cyclic Groups, Finite Groups, Sylow Theory, Group Extensions, Structure of Finitely Generated Abelian Groups.
- **Dependencies**: Track A (operations & terms). `QuotientGroup` and `Coset` depend on `SetTheory` quotient-set and subset-comprehension carrier formation.
- **Phase 1B Status**: `Magma`, `Semigroup`, `Monoid` (nonempty), `Group`, `AbelianGroup`, `GroupHomomorphism`, `GroupIsomorphism`, `SubgroupStructure` (via injective inclusion). 11 `KernelChecked` theorems including left/right cancellation, double/identity/product inverse, abelian product inverse, homomorphism identity/inverse/composition/identity-hom, and one-step subgroup identity criterion.

### Track C — Ring Theory & Field Theory
- **Scope**: Semiring, Ring (unital vs. non-unital explicitly distinguished), CommutativeRing, IntegralDomain, DivisionRing, Field (explicit $0 \neq 1$ / apartness), Ideals, Quotient Rings, Localization, Polynomial Rings, Field Extensions, Finite Fields, Splitting Fields, Galois Theory.
- **Dependencies**: Track B (`AbelianGroup` + `Monoid` on shared carrier) + Track A (distributivity over two operations). Quotient rings and localization depend on `SetTheory` quotients.
- **Phase 1B Status**: Ring stress test verified (shared carrier `R`, additive `AbelianGroup` + multiplicative `Monoid`, `left_distributivity_formula`, `right_distributivity_formula`, mixed nested term `a · (b + c)`).
- **Phase 3A Status**: Ring-theoretic property contracts & constructive logic boundary (`RingPropertyEvidence`, `RingRoleBindings`, `CONSTRUCTIVE_LOGIC_IMPLICATIONS`), units & effective unit groups (`check_unit`, `construct_unit_group`, `verify_unit_group`), explicit-direction left/right zero divisors, nilpotents, idempotents, ring centers, generic finite ring analysis (`inspect_ring_properties`, `finite_integral_domain_to_field`, `analyze_quotient_ring`), `KernelChecked` theorems (`prove_one_is_unit`, `prove_unit_inverse_uniqueness`, `prove_unit_predicate_compatibility`, `prove_center_predicate_compatibility`, `prove_disjunctive_nzd_implies_negated`, `prove_division_ring_nonzero_right_cancellation`, `prove_unital_hom_preserves_units`), and GEN4C linear-solver bridge (`VerifiedFiniteFieldDomain`, `solve_linear_system_over_ring`) established. Full `Pkg.test()` regression **1083/1083 PASS** (`11m45.2s`). SetSemantics ST0 `ImpliesFormula` gap recorded in `docs/ADR_ST0_ImpliesFormula_BoundedSeparation.md`.
- **Phase 3B Status**: Resolved SetSemantics ST0 `ImpliesFormula` bounded-separation bug (`539c14286f4a0842d6399911b91d1147a3d43ff2`, full SS `Pkg.test()` PASS) and recovered Phase 3A formal unit/center carriers (`construct_formal_unit_carrier`, `construct_formal_center_carrier`). Established multiplicative sets (`MultiplicativeSet`, `generate_multiplicative_set`, `unit_multiplicative_set`, `nonzero_multiplicative_set`), general commutative ring localization (`localize`, `check_fraction_equivalence` with zero-divisor witnesses, `verify_localization`, `verify_localization_isomorphism`), universal property (`induce_localization_homomorphism`), fraction fields (`construct_fraction_field`, exact `BigInt` `Frac(ℤ)` bridged to GEN4B `RationalDomain` & GEN4C), specific localizations (`ℤ[1/2]`, local ring `ℤ_(5)`), prime/maximal ideals with constructive inverse witnesses (`check_prime_ideal`, `check_maximal_ideal`, `enumerate_finite_ideals`), residue fields (`construct_residue_field` bridged to GEN4C), ideal extension/contraction & prime correspondence, `KernelChecked` theorems (`prove_localization_equiv_reflexive`, `prove_localization_equiv_symmetric`, `prove_prime_complement_mul_closed`), and ST0+ST1 formal product carrier bridge (`construct_formal_localization_product_carrier`). Full `Pkg.test()` regression **1246/1246 PASS** (`30m47.1s`). See `docs/Phase3B_Report.md`.
- **Phase 3C Status**: Established generic `CoefficientDomain` traits (`coeff_equal`, `coeff_is_integral_domain`, `coeff_is_finite`, `coeff_order` vs. `coeff_characteristic`, `VerifiedRingDomain`, `EffectiveFractionFieldDomain`), commutative univariate & multivariate polynomial rings (`UnivariatePolynomialRing`, `MultivariatePolynomialRing`, genuine `PolynomialVariable` identities, formal vs. function distinction, zero-divisor rings `(ℤ/4ℤ)[x]`, lossless bridges to GEN4D `ExactUnivariatePoly` and GEN4A `ScalarPoly`), property-driven polynomial division & integer pseudo-division (`poly_divrem_verified`, `poly_pseudo_divrem`), unified Euclidean domains (`ℤ` and `K[x]`) with extended GCD & Bézout verification, effective principal ideals & `ℤ[x]` non-PID counterexample `(2, x)`, integer content/primitive part & Gauss's Lemma bridge, characteristic-0 and positive-characteristic square-free decomposition (Frobenius `p`-th roots), generic finite-field Rabin irreducibility & DDF/EDF factorization, rational/integer factorization (`x⁴+4`, Eisenstein, honest `:PARTIAL`/`:UNKNOWN` boundary), polynomial quotient rings `K[x]/(f)` with modular inverses, rational function fields `K(x)` & `K(x₁,...,x_n)` bridged to `RationalFunctionDomain <: CoefficientDomain` & GEN4C exact linear solving, exact symbolic Resolvent `G(z)=(zI-H)⁻¹` & parametric `G(z, t)=(zI-H(t))⁻¹`, GEN4D spectral bridge (`analyze_characteristic_polynomial`, `verify_minpoly_divides_charpoly`), 3 `KernelChecked` divisibility theorems (`prove_divides_reflexive`, `prove_divides_zero`, `prove_divides_sum`), and post-freeze user-defined `𝔽₄` generativity experiment (0 production lines added). Full `Pkg.test()` regression **1418/1418 PASS** (`13m14.8s`). See `docs/Phase3C_Report.md`.
- **Phase 3D Status (Phase 3 Complete)**: Established general finite simple algebraic field extensions `K[x]/(f)` (`AlgebraicExtension`, `AlgebraicExtensionElement`, `AlgebraicExtensionDomain <: CoefficientDomain`) reusing Phase 3C `PolynomialQuotientRing` and `extended_gcd`, anti-forgery `verify_irreducibility_evidence`, strict separation of `:VERIFIED_FIELD_EXTENSION` vs. `:CONDITIONAL_ASSUMED_IRREDUCIBLE` and degree-1 triviality, verified Bézout inversion (`ext_inv_verified`), verified base-field embeddings (`FieldEmbedding`, `canonical_embedding`, `compose_embeddings`), power bases & coordinates linked to GEN4D `EffectiveLinearSpace`, recursive extension towers (`ExtensionTower`, `𝔽₂ ⊆ 𝔽₄ ⊆ 𝔽₁₆`, product bases & flattened coordinates), generic relative minimal polynomials (`algebraic_minimal_polynomial` via GEN4C), induced extension homomorphisms & exhaustive finite-field isomorphism (`𝔽₄[y]/(y²+y+ω) ≅ 𝔽₂[z]/(z⁴+z+1)`), absolute/relative Frobenius & conjugate orbits, separability & imperfect-field inseparability (`x² - t` in `𝔽₂(t)[x]`), generic multiplication-matrix `field_trace` & `field_norm` (reusing GEN4D), lossless `QuadraticFieldElement` bridge & root-selected numeric embeddings, full engine reuse (Phase 3C, GEN4B, GEN4C), longitudinal exact algebraic spectral pipeline & exact diagonalization (`compute_algebraic_spectrum`, `H = [2 3; 3 -2]`, plus honest `:PARTIAL_SINGLE_ROOT_EXTENSION` on `x³ - 2`), 3 new `KernelChecked` field-homomorphism theorems (`prove_field_hom_preserves_nonzero`, `prove_unital_hom_preserves_inverse_pair`, `prove_unital_hom_preserves_square`), and strict post-freeze unknown-field generativity (`Custom 𝔽₃ → 𝔽₂₇`, 0 production edits). Full `Pkg.test()` regression **1571/1571 PASS** (`14m42.6s`). See `docs/Phase3D_Report.md`. Ready to resume **Phase 4 (Modules, Vector Spaces, Bases, Duality & Linear Maps)**.

### Track D — Lattice Theory & Order-Related Algebras
- **Scope**: Posets, Semilattices, Lattices, Distributive Lattices, Bounded Lattices, Boolean Algebras, Heyting Algebras, Complete Lattices.
- **Dependencies**: Future `OrderTheory` package (or shared order-relation contract) + Track A. Can progress in parallel with Track C once order relations are defined.

### Track E — Module Theory & Abstract Linear Algebra
- **Scope**: Left/Right Modules over Rings, Submodules, Quotient Modules, Free/Projective/Injective Modules, Vector Spaces over Fields, Linear Maps, Basis, Dimension, Direct Sums, Direct Products, Dual Spaces, Linear Operators (`H : D(H) ⊆ H_space → H_space`).
- **Dependencies**: Track C (Rings/Fields) + Track A (`HeterogeneousBinaryOperation` for $R \times M \to M$).
- **Phase 1B Status**: `HeterogeneousBinaryOperation` ($R \times M \to M$) and nested action term elaboration `(a · b) * v = a * (b * v)` verified.

### Track F — Multilinear & Advanced Algebras
- **Scope**: Tensor Products, Tensor Algebra, Symmetric Algebra, Exterior Algebra, Associative Algebras, Lie Algebras, Jordan Algebras, Clifford Algebras, Graded Algebras, Superalgebras, Hopf Algebras.
- **Dependencies**: Track E (Modules/Vector Spaces) + Track C + `SetTheory` quotients (for tensor/symmetric/exterior constructions).

### Track G — Representation Theory & Homological Algebra
- **Scope**: Group Representations, Algebra Representations, Irreducibility, Characters, Induced Representations, Chain Complexes, Exact Sequences, Homology, Cohomology, `Ext`, `Tor`.
- **Dependencies**: Track B, Track E, and future `CategoryTheory` package (abelian categories, functors, natural transformations).

### Track H — Exact Algebraic Computation
- **Scope**: Finite group algorithms, polynomial arithmetic & factorization, finite field arithmetic, Gröbner bases, exact linear algebra, symbolic rewriting backed by `KernelChecked` certificates.
- **Dependencies**: Parallelizable with Tracks B–E for concrete effective representations; never replaces abstract proof authority.

---

## SetTheory / SetSemantics Gaps Identified
1. **Subset Comprehension Carriers (`{x ∈ S | P(x)}`)**: Needed for automatic `Subgroup`, `Submodule`, and `Ideal` carrier construction without manual carrier + inclusion admission.
2. **Quotient Setoid Carriers (`S / ~`)**: Needed for `QuotientGroup`, `QuotientRing`, `QuotientModule`, `TensorProduct`, and free term quotients.
3. **Direct Product Carriers (`A × B` as `SetDeclaration`)**: Currently handled cleanly via explicit `ProductPresentation` / `HeterogeneousProductPresentation` axioms; native Cartesian product `SetDeclaration`s (e.g. Tag 10) will eventually eliminate presentation axioms.
4. **Canonical Map Composition & Restriction Constructors**: Currently handled via explicit `map_composition_formula` and `SubgroupStructure` inclusion axioms.
