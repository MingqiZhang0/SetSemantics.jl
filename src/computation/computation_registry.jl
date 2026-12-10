# GEN4A: Default Strategy Registry.

function default_strategy_registry()::StrategyRegistry
    reg = StrategyRegistry()
    register_strategy!(reg, STRATEGY_GENERIC_TERM_EVAL)
    register_strategy!(reg, STRATEGY_ASSOCIATIVE_BINARY_POWER)
    register_strategy!(reg, STRATEGY_LINEAR_REPEATED_POWER)
    register_strategy!(reg, STRATEGY_FINITE_EQUIV_CLASSES)
    register_strategy!(reg, STRATEGY_FINITE_QUOTIENT)
    register_strategy!(reg, STRATEGY_SYMBOLIC_REDUCTION)
    return reg
end
