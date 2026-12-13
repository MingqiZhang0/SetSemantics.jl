# Algebra Phase 4C — Post-Freeze P1 Generality Experiment:
# User-Defined Euclidean Domain: Gaussian Integers ℤ[i]
#
# User provides ONLY the domain arithmetic & exact BigInt rounding division in
# this example script — ZERO production code changes!

using Algebra

println("=== Phase 4C Post-Freeze P1 Experiment: Gaussian Integers ℤ[i] ===")

struct GaussianInt
    re::BigInt
    im::BigInt
end

Base.:(==)(x::GaussianInt, y::GaussianInt) = x.re == y.re && x.im == y.im
g_add(x::GaussianInt, y::GaussianInt) = GaussianInt(x.re + y.re, x.im + y.im)
g_sub(x::GaussianInt, y::GaussianInt) = GaussianInt(x.re - y.re, x.im - y.im)
g_neg(x::GaussianInt) = GaussianInt(-x.re, -x.im)
g_mul(x::GaussianInt, y::GaussianInt) = GaussianInt(x.re * y.re - x.im * y.im, x.re * y.im + x.im * y.re)
g_norm(x::GaussianInt) = x.re^2 + x.im^2

# Exact BigInt nearest-integer rounding for num / den (den > 0), tie rounds away from 0
function exact_round_div(num::BigInt, den::BigInt)::BigInt
    q, r = divrem(num, den)
    if 2 * abs(r) >= den
        return num >= 0 ? q + 1 : q - 1
    end
    return q
end

function g_divrem(a::GaussianInt, b::GaussianInt)
    nb = g_norm(b)
    # a * conj(b) = (a.re*b.re + a.im*b.im) + (a.im*b.re - a.re*b.im) i
    re_num = a.re * b.re + a.im * b.im
    im_num = a.im * b.re - a.re * b.im
    q = GaussianInt(exact_round_div(re_num, nb), exact_round_div(im_num, nb))
    r = g_sub(a, g_mul(q, b))
    return (q, r)
end

# Canonical first-quadrant associate: re > 0, im >= 0
function g_normalize_unit(x::GaussianInt)
    (x.re == 0 && x.im == 0) && return (GaussianInt(1, 0), x)
    u = GaussianInt(1, 0)
    cur = x
    for _ in 1:4
        if cur.re > 0 && cur.im >= 0
            return (u, cur)
        end
        # multiply by i = (0, 1)
        u = g_mul(u, GaussianInt(0, 1))
        cur = g_mul(cur, GaussianInt(0, 1))
    end
    error("Unreachable")
end

ed_zi = EuclideanDomainContract{GaussianInt}(
    "ℤ[i]",
    hash((:UserDefined, :GaussianIntegers)),
    true,
    "N(a+bi) = a^2 + b^2",
    "first-quadrant (re > 0, im >= 0)",
    GaussianInt(0, 0),
    GaussianInt(1, 0),
    x -> x.re == 0 && x.im == 0,
    ==, g_add, g_sub, g_mul, g_neg, g_norm, g_divrem, g_normalize_unit
)

Zi = effective_euclidean_domain(
    ed_zi;
    is_unit_fn = x -> g_norm(x) == 1,
    unit_inv_fn = x -> g_norm(x) == 1 ? GaussianInt(x.re, -x.im) : throw(ArgumentError("Not a unit in ℤ[i]")),
    is_valid_fn = x -> x isa GaussianInt,
    coerce_fn = x -> x isa GaussianInt ? x : GaussianInt(BigInt(x), BigInt(0)),
    format_fn = x -> "$(x.re)+$(x.im)i",
    has_canonical_normalization = true
)

# 1. Generic SNF on diag(2+i, 2-i) -> diag(1, 5)
A = ring_diag_matrix(Zi, [GaussianInt(2, 1), GaussianInt(2, -1)])
snf = smith_normal_form(A)
@assert snf.status == :VERIFIED
@assert verify_smith_normal_form(snf).verified
@assert snf.invariant_factors == [GaussianInt(1, 0), GaussianInt(5, 0)]

# 2. Linear equations over ℤ[i]: (1+i)z = 1 (inconsistent) vs (1+i)z = 1+i (z = 1)
A_eq = ring_matrix(Zi, reshape([GaussianInt(1, 1)], 1, 1))
sol_no = solve_pid_linear_system(A_eq, [GaussianInt(1, 0)])
@assert sol_no.status == :INCONSISTENT
@assert verify_pid_linear_solution(sol_no).verified

sol_yes = solve_pid_linear_system(A_eq, [GaussianInt(1, 1)])
@assert sol_yes.status == :SOLVED
@assert sol_yes.particular == [GaussianInt(1, 0)]
@assert verify_pid_linear_solution(sol_yes).verified

println("Verified ℤ[i] SNF diag(2+i, 2-i) -> diag(1, 5) and linear equations with ZERO production changes! PASS!")
