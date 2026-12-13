using Test
using SetSemantics
using Algebra

@testset "Algebra.jl Phase 1B" begin
    include("formation.jl")
    include("universal_ops_and_terms.jl")
    include("group_theorems.jl")
    include("phase2a.jl")
    include("gen0_generativity.jl")
    include("gen1_compositional.jl")
    include("gen2_construction.jl")
    include("gen2b_recursive_construction.jl")
    include("st0_bounded_separation_integration.jl")
    include("test_st1_cartesian_product.jl")
    include("test_st2_compositional_morphisms.jl")
    include("test_st3_universal_quotient.jl")
    include("test_phase2b_quotients_and_isomorphism.jl")
    include("test_gen3a_binder_correctness.jl")
    include("test_gen3a_definitional_and_reflection.jl")
    include("test_gen4a_computation.jl")
    include("test_gen4b_noncommutative_symbolics.jl")
    include("test_gen4c_equation_solving.jl")
    include("test_gen4d_spectral_computation.jl")
    include("test_phase2c.jl")
    include("test_phase3a.jl")
    include("test_phase3b.jl")
    include("test_phase3c.jl")
    include("test_phase3d.jl")
    include("test_phase4a.jl")
    include("test_phase4b.jl")
    include("test_phase4c.jl")
    include("oracle_and_replay.jl")
end
