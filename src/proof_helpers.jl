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
