# Untrusted proof-certificate builder helpers for Algebra.jl.
# Every certificate emitted here is verified by SetSemantics.checked_proof (KernelChecked).

mutable struct _CertBuilder
    nodes::Vector{Any}
end

_CertBuilder() = _CertBuilder(Any[])

function _emit!(b::_CertBuilder, node)
    push!(b.nodes, node)
    return length(b.nodes)
end

_hyp!(b::_CertBuilder, idx::Int) = _emit!(b, HypothesisNode(idx))
_and_intro!(b::_CertBuilder, l::Int, r::Int) = _emit!(b, AndIntroNode(l, r))
_and_l!(b::_CertBuilder, idx::Int) = _emit!(b, AndElimLeftNode(idx))
_and_r!(b::_CertBuilder, idx::Int) = _emit!(b, AndElimRightNode(idx))
_imp_intro!(b::_CertBuilder, ant::FormalFormula, body::Int) = _emit!(b, ImplicationIntroNode(ant, body))
_imp_elim!(b::_CertBuilder, imp::Int, ant::Int) = _emit!(b, ImplicationElimNode(imp, ant))
_forall_intro!(b::_CertBuilder, f::FormalFormula, p::ParameterTerm, body::Int) = _emit!(b, ForAllIntroNode(f, p, body))
_forall_elim!(b::_CertBuilder, fa::Int, term::FormalTerm) = _emit!(b, ForAllElimNode(fa, term))
_exists_intro!(b::_CertBuilder, f::FormalFormula, witness::FormalTerm, body::Int) = _emit!(b, ExistsIntroNode(f, witness, body))
_exists_elim!(b::_CertBuilder, ex::Int, witness::ParameterTerm, body::Int) = _emit!(b, ExistsElimNode(ex, witness, body))

function _finish(b::_CertBuilder, root::Int)
    return ProofCertificate(Tuple(b.nodes), root)
end

# Setoid equality helpers (using hypothesis indices for refl, sym, trans)
function _eq_refl!(b::_CertBuilder, refl_node::Int, x::FormalTerm)
    return _forall_elim!(b, refl_node, x)
end

function _eq_sym!(b::_CertBuilder, sym_node::Int, x::FormalTerm, y::FormalTerm, eq_xy::Int)
    s1 = _forall_elim!(b, sym_node, x)
    s2 = _forall_elim!(b, s1, y)
    return _imp_elim!(b, s2, eq_xy)
end

function _eq_trans!(b::_CertBuilder, trans_node::Int, x::FormalTerm, y::FormalTerm, z::FormalTerm, eq_xy::Int, eq_yz::Int)
    t1 = _forall_elim!(b, trans_node, x)
    t2 = _forall_elim!(b, t1, y)
    t3 = _forall_elim!(b, t2, z)
    conj = _and_intro!(b, eq_xy, eq_yz)
    return _imp_elim!(b, t3, conj)
end

function _map_resp!(b::_CertBuilder, resp_node::Int, x::FormalTerm, y::FormalTerm, eq_xy::Int)
    r1 = _forall_elim!(b, resp_node, x)
    r2 = _forall_elim!(b, r1, y)
    return _imp_elim!(b, r2, eq_xy)
end

# ---------------------------------------------------------------------------
# Stage ALG-U4: Equational Chain Proof Generator Helpers (untrusted; output
# is always verified by SetSemantics.checked_proof -> KernelChecked).
# ---------------------------------------------------------------------------

"""
    _eq_chain!(b::_CertBuilder, trans_node::Int, sym_node::Int, steps) -> Int

Build a transitivity/symmetry chain of setoid equalities.
Each element of `steps` is either:
- `(t_from, t_to, eq_node)` proving `t_from =_S t_to`, or
- `(t_from, t_to, :sym, eq_node)` where `eq_node` proves `t_to =_S t_from` (automatically inverted).
Returns the node index proving `first(steps)[1] =_S last(steps)[2]`.
"""
function _eq_chain!(b::_CertBuilder, trans_node::Int, sym_node::Int, steps)
    isempty(steps) && throw(ArgumentError("_eq_chain! requires at least one step"))
    non_trivial = [s for s in steps if s[1] != s[2]]
    active = isempty(non_trivial) ? [steps[1]] : non_trivial
    function _resolve(step)
        if length(step) == 3
            return step[1], step[2], step[3]
        elseif length(step) == 4 && step[3] === :sym
            return step[1], step[2], _eq_sym!(b, sym_node, step[2], step[1], step[4])
        else
            throw(ArgumentError("Invalid _eq_chain! step specification"))
        end
    end
    t_start, t_cur, acc = _resolve(active[1])
    for i in 2:length(active)
        t_from, t_next, step_node = _resolve(active[i])
        acc = _eq_trans!(b, trans_node, t_start, t_cur, t_next, acc, step_node)
        t_cur = t_next
    end
    return acc
end

"""
    _op_congruence!(b::_CertBuilder, uniq_node::Int, mu_resp_node::Int,
        p::FormalTerm, q::FormalTerm, eq_p1::Int, eq_p2::Int) -> Int

Prove `mu(p) =_S mu(q)` from `p1(p) =_S p1(q)` and `p2(p) =_S p2(q)` via
product presentation uniqueness (`p =_P q`) and operation respectfulness.
"""
function _op_congruence!(b::_CertBuilder, uniq_node::Int, mu_resp_node::Int,
        p::FormalTerm, q::FormalTerm, eq_p1::Int, eq_p2::Int)
    p_eq_q = _imp_elim!(b, _forall_elim!(b, _forall_elim!(b, uniq_node, p), q), _and_intro!(b, eq_p1, eq_p2))
    return _map_resp!(b, mu_resp_node, p, q, p_eq_q)
end

function _premise_for(ev::Axiom)
    return TopLevelAxiomPremise(declaration_ref(ev))
end

function _premise_for(ev::Theorem)
    return TheoremPremise(declaration_ref(ev))
end
