# NON-PRODUCTION / EXPERIMENTAL / DESIGN PROTOTYPE / NOT PUBLIC API — Campaign 3B1 R design evidence.
# Range-independent set-valued family descriptor ("RIR-FamilyDescriptor") design prototype.
# Self-contained: canonical de Bruijn AST, wire codec, admission registry, value extraction,
# independent evaluation oracle, nominal cross-check reference. Stdlib only; no SetSemantics import.
# Contract: docs/V0.3_Campaign3B1_R_Requirements.md (requirement IDs cited per testset).
module Campaign3B1RIRPrototype
using Test, SHA, TOML

# ---------------------------------------------------------------- AST (de Bruijn, kinded)
# Term kinds: :SetKind, :ObjKind (index elements), :FamKind (toy family kind).
# Term tags: :const(id) :bv(n, 0-based de Bruijn) :apply(schema,arg) :union(a,b)
#            :compr(domain,pred) binds BV0 in pred; :fam(carrier,ikind,body) binds BV0 in body;
#            :fval(fam,idx); :capture(name) unresolved nominal capture (session-local only).
# Formula tags: :mem(x,A) :idxeq(a,b) (index setoid ~I) :forall/:exists(domain,f) bind BV0; :and(a,b).
struct Term
    tag::Symbol
    kind::Symbol
    id::String
    n::Int
    k2::Symbol   # secondary kind: :fam index kind; :none otherwise
    args::Vector{Any}
end
struct Formula
    tag::Symbol
    args::Vector{Any}
end
Base.:(==)(a::Term,b::Term)=a.tag==b.tag && a.kind==b.kind && a.id==b.id &&
    a.n==b.n && a.k2==b.k2 && a.args==b.args
Base.hash(t::Term,h::UInt)=hash(t.args,hash(t.k2,hash(t.n,hash(t.id,hash(t.kind,hash(t.tag,hash(:Term,h)))))))
Base.:(==)(a::Formula,b::Formula)=a.tag==b.tag && a.args==b.args
Base.hash(f::Formula,h::UInt)=hash(f.args,hash(f.tag,hash(:Formula,h)))

tconst(id,kind)=Term(:const,kind,id,0,:none,Any[])
tbv(k,kind)=Term(:bv,kind,"",k,:none,Any[])
tcapture(name,kind)=Term(:capture,kind,name,0,:none,Any[])
tapply(schema,arg)=Term(:apply,:SetKind,schema,0,:none,Any[arg])
tunion(a,b)=Term(:union,:SetKind,"",0,:none,Any[a,b])
tcompr(dom,pred)=Term(:compr,:SetKind,"",0,:none,Any[dom,pred])
tfam(carrier,ikind,body)=Term(:fam,:FamKind,carrier,0,ikind,Any[body])
tfval(fam,idx)=Term(:fval,:SetKind,"",0,:none,Any[fam,idx])
fmem(x,A)=Formula(:mem,Any[x,A])
fidxeq(a,b)=Formula(:idxeq,Any[a,b])
fall(d,f)=Formula(:forall,Any[d,f])
fexists(d,f)=Formula(:exists,Any[d,f])
fand(a,b)=Formula(:and,Any[a,b])

walk(f,t::Term)=(f(t); foreach(a->walk(f,a),t.args))
walk(f,x::Formula)=(f(x); foreach(a->walk(f,a),x.args))

struct SchemaSig   # registry-declared schema function signature
    arg_kind::Symbol
    result_kind::Symbol
    qual_target::Union{Nothing,String}  # membership prerequisite arg ∈ target (RIR-QUAL-06)
    requires_respectfulness::Bool       # RIR-EQ-07/08
end

# Kind checker under explicit binder scope (scope[1] = innermost binder kind). RIR-QUAL-01.
function kindcheck(t::Term,scope::Vector{Symbol},schemas)::Symbol
    if t.tag===:const; t.kind
    elseif t.tag===:capture; throw(ArgumentError("unresolved surface capture"))
    elseif t.tag===:bv
        0 <= t.n < length(scope) || throw(ArgumentError("open bound variable"))
        scope[t.n+1]==t.kind || throw(ArgumentError("bound variable kind mismatch"))
        t.kind
    elseif t.tag===:apply
        sig=get(schemas,t.id,nothing)
        sig===nothing && throw(ArgumentError("unknown schema function"))
        kindcheck(t.args[1],scope,schemas)==sig.arg_kind || throw(ArgumentError("schema argument kind"))
        sig.result_kind
    elseif t.tag===:union
        kindcheck(t.args[1],scope,schemas)==:SetKind && kindcheck(t.args[2],scope,schemas)==:SetKind ||
            throw(ArgumentError("union kind"))
        :SetKind
    elseif t.tag===:compr
        kindcheck(t.args[1],scope,schemas)==:SetKind || throw(ArgumentError("comprehension domain kind"))
        fcheck(t.args[2],pushfirst!(copy(scope),:ObjKind),schemas)
        :SetKind
    elseif t.tag===:fam
        kindcheck(t.args[1],pushfirst!(copy(scope),t.k2),schemas)==:SetKind ||
            throw(ArgumentError("family body kind"))   # RIR-ID-10
        :FamKind
    elseif t.tag===:fval
        kindcheck(t.args[1],scope,schemas)==:FamKind || throw(ArgumentError("family value of non-family"))
        kindcheck(t.args[2],scope,schemas)==t.args[1].k2 || throw(ArgumentError("family index kind"))
        :SetKind
    else; throw(ArgumentError("unknown term node"))
    end
end
function fcheck(f::Formula,scope::Vector{Symbol},schemas)
    if f.tag===:mem
        kindcheck(f.args[1],scope,schemas) in (:SetKind,:ObjKind) || throw(ArgumentError("member kind"))
        kindcheck(f.args[2],scope,schemas)==:SetKind || throw(ArgumentError("membership right kind"))
    elseif f.tag===:idxeq
        kindcheck(f.args[1],scope,schemas)==kindcheck(f.args[2],scope,schemas) ||
            throw(ArgumentError("index equality kind"))
    elseif f.tag===:forall || f.tag===:exists
        kindcheck(f.args[1],scope,schemas)==:SetKind || throw(ArgumentError("quantifier domain kind"))
        fcheck(f.args[2],pushfirst!(copy(scope),:ObjKind),schemas)
    elseif f.tag===:and
        fcheck(f.args[1],scope,schemas); fcheck(f.args[2],scope,schemas)
    else; throw(ArgumentError("unknown formula node"))
    end
    nothing
end

function free_bvs(x,c::Int=0)
    s=Set{Int}()
    if x isa Term
        if x.tag===:bv; x.n>=c && push!(s,x.n-c)
        elseif x.tag===:compr; union!(s,free_bvs(x.args[1],c),free_bvs(x.args[2],c+1))
        elseif x.tag===:fam; union!(s,free_bvs(x.args[1],c+1))
        else; for a in x.args; union!(s,free_bvs(a,c)); end
        end
    else
        if x.tag===:forall || x.tag===:exists
            union!(s,free_bvs(x.args[1],c),free_bvs(x.args[2],c+1))
        else; for a in x.args; union!(s,free_bvs(a,c)); end
        end
    end
    s
end
has_capture(x)=(found=false; walk(n->(n isa Term && n.tag===:capture && (found=true)),x); found)

# shift(x,d,cutoff): free indices >= cutoff raised by d.
function shift(x,d::Int,c::Int=0)
    if x isa Term
        x.tag===:bv && return x.n>=c ? tbv(x.n+d,x.kind) : x
        x.tag===:compr && return tcompr(shift(x.args[1],d,c),shift(x.args[2],d,c+1))
        x.tag===:fam && return tfam(x.id,x.k2,shift(x.args[1],d,c+1))
        Term(x.tag,x.kind,x.id,x.n,x.k2,Any[shift(a,d,c) for a in x.args])
    else
        (x.tag===:forall || x.tag===:exists) &&
            return Formula(x.tag,Any[shift(x.args[1],d,c),shift(x.args[2],d,c+1)])
        Formula(x.tag,Any[shift(a,d,c) for a in x.args])
    end
end
# Capture-avoiding de Bruijn substitution of BV j by r (binder-removing; higher free
# indices decrement). onhit selects the replacement transport; the :noshift/:doubleshift
# modes exist ONLY as design mutants caught by the oracle (RIR-SCOPE-02/03).
function subst(x,j::Int,r::Term,c::Int=0;onhit=(rr,cc)->shift(rr,cc,0))
    if x isa Term
        if x.tag===:bv
            x.n==j+c && return onhit(r,c)
            x.n>j+c && return tbv(x.n-1,x.kind)
            return x
        elseif x.tag===:compr
            return tcompr(subst(x.args[1],j,r,c;onhit),subst(x.args[2],j,r,c+1;onhit))
        elseif x.tag===:fam
            return tfam(x.id,x.k2,subst(x.args[1],j,r,c+1;onhit))
        end
        Term(x.tag,x.kind,x.id,x.n,x.k2,Any[subst(a,j,r,c;onhit) for a in x.args])
    else
        (x.tag===:forall || x.tag===:exists) &&
            return Formula(x.tag,Any[subst(x.args[1],j,r,c;onhit),subst(x.args[2],j,r,c+1;onhit)])
        Formula(x.tag,Any[subst(a,j,r,c;onhit) for a in x.args])
    end
end
subst_noshift(x,j,r)=subst(x,j,r;onhit=(rr,cc)->rr)              # MUTANT: missing shift
subst_doubleshift(x,j,r)=subst(x,j,r;onhit=(rr,cc)->shift(rr,2cc,0))  # MUTANT: double shift

# ------------------------------------------------- nominal reference implementation (oracle side)
# Named-variable AST with capture-avoiding substitution via freshening; lowered to de Bruijn.
struct NExpr
    tag::Symbol
    kind::Symbol
    name::String   # variable / binder display name
    id::String     # const id / schema id / fam carrier id
    k2::Symbol     # fam index kind
    args::Vector{Any}
end
nvar(name,kind)=NExpr(:nvar,kind,name,"",:none,Any[])
Base.:(==)(a::NExpr,b::NExpr)=a.tag==b.tag && a.kind==b.kind && a.name==b.name &&
    a.id==b.id && a.k2==b.k2 && a.args==b.args
Base.hash(t::NExpr,h::UInt)=hash(t.args,hash(t.k2,hash(t.id,hash(t.name,hash(t.kind,hash(t.tag,hash(:NExpr,h)))))))
nconst(id,kind)=NExpr(:const,kind,"",id,:none,Any[])
napply(s,a)=NExpr(:apply,:SetKind,"",s,:none,Any[a])
nunion(a,b)=NExpr(:union,:SetKind,"","",:none,Any[a,b])
ncompr(d,v,p)=NExpr(:compr,:SetKind,v,"",:none,Any[d,p])
nfam(c,ik,v,b)=NExpr(:fam,:FamKind,v,c,ik,Any[b])
nmem(x,A)=NExpr(:mem,:none,"","",:none,Any[x,A])
nforall(d,v,f)=NExpr(:forall,:none,v,"",:none,Any[d,f])
bound_child(t::NExpr,i)=t.tag===:fam ? i==1 : (t.tag in (:compr,:forall,:exists) && i==2)
binder_kind(t::NExpr)=t.tag===:fam ? t.k2 : :ObjKind
function n_free(t::NExpr,bound=Set{String}())
    t.tag===:nvar && return t.name in bound ? Set{String}() : Set((t.name,))
    s=Set{String}()
    for (i,a) in enumerate(t.args)
        bb=bound_child(t,i) ? union(bound,(t.name,)) : bound
        union!(s,n_free(a,bb))
    end
    s
end
function freshname(base,avoid)
    cand=base
    while cand in avoid; cand*="′"; end
    cand
end
function n_subst(t::NExpr,v::String,r::NExpr)
    t.tag===:nvar && return t.name==v ? r : t
    args=Any[]; newname=t.name
    for (i,a) in enumerate(t.args)
        if !bound_child(t,i)
            push!(args,n_subst(a,v,r))
        else
            b=t.name
            if b==v
                push!(args,a)                       # shadowed: foreign binder stays distinct
            elseif b in n_free(r)                 # capture-avoiding freshening (RIR-SCOPE-04)
                b′=freshname(b,union(n_free(r),n_free(a),Set((v,))))
                newname=b′
                push!(args,n_subst(n_subst(a,b,NExpr(:nvar,binder_kind(t),b′,"",:none,Any[])),v,r))
            else
                push!(args,n_subst(a,v,r))
            end
        end
    end
    NExpr(t.tag,t.kind,newname,t.id,t.k2,args)
end
function lower(t::NExpr,scope::Vector{String}=String[])
    pos(name)=(i=findlast(==(name),scope); i===nothing && throw(ArgumentError("unbound nominal variable")); length(scope)-i)
    if t.tag===:nvar; tbv(pos(t.name),t.kind)
    elseif t.tag===:const; tconst(t.id,t.kind)
    elseif t.tag===:apply; tapply(t.id,lower(t.args[1],scope))
    elseif t.tag===:union; tunion(lower(t.args[1],scope),lower(t.args[2],scope))
    elseif t.tag===:compr; tcompr(lower(t.args[1],scope),lower(t.args[2],[scope...,t.name]))
    elseif t.tag===:fam; tfam(t.id,t.k2,lower(t.args[1],[scope...,t.name]))
    elseif t.tag===:mem; fmem(lower(t.args[1],scope),lower(t.args[2],scope))
    elseif t.tag===:forall; fall(lower(t.args[1],scope),lower(t.args[2],[scope...,t.name]))
    else; throw(ArgumentError("nominal node not in reference subset"))
    end
end

# ---------------------------------------------------------------- descriptor (RIR-ID-01..12)
struct Qualification   # requirement entry, never evidence (RIR-QUAL-02)
    kind::Symbol          # :membership | :respectfulness
    subject::Term         # term over BV0 (the bound index)
    target::String        # domain id (membership) or schema id (respectfulness)
end
struct Descriptor      # exactly the RIR-ID-01 fields; no output target, no authority bits
    schema_tag::String
    schema_version::UInt16
    parent_identity::String
    foundation_identity::String
    index_carrier::String
    index_kind::Symbol
    body::Term            # SetKind, closed under BV0
    qualifications::Vector{Qualification}
    equality_interpretation::String
    dependencies::Vector{String}
end
const SCHEMA_TAG="setsemantics.rir-family"
const SCHEMA_VERSION=UInt16(1)

function collect_deps(x)
    s=Set{String}()
    walk(x) do n
        n isa Term || return
        n.tag===:const && push!(s,n.id)
        n.tag===:apply && push!(s,"schema:"*n.id)
        n.tag===:fam && push!(s,"carrier:"*n.id)
    end
    s
end
dep_for_target(q::Qualification)=q.kind===:respectfulness ? "schema:"*q.target : q.target
function computed_deps(body,quals)
    s=collect_deps(body)
    for q in quals
        union!(s,collect_deps(q.subject)); push!(s,dep_for_target(q))
    end
    sort!(collect(s))
end
schema_uses(x)=(s=Set{String}(); walk(n->(n isa Term && n.tag===:apply && push!(s,n.id)),x); s)

# Closedness classes (RIR-SCOPE-07/08): session-local iff the body or a qualification
# subject carries an open BV beyond the implicit binder or an unresolved nominal capture.
session_local(body,quals)=any(>=(1),free_bvs(body)) || has_capture(body) ||
    any(q->any(>=(1),free_bvs(q.subject)) || has_capture(q.subject),quals)
is_session_local(d::Descriptor)=session_local(d.body,d.qualifications)
is_closed(d::Descriptor)=!is_session_local(d)

function Descriptor(parent,foundation,carrier,ikind,body,quals,equality,deps,schemas)
    isempty(equality) && throw(ArgumentError("equality interpretation required"))   # RIR-EQ-05
    if session_local(body,quals)   # session-local: syntax only; admission/encode/digest reject
        stored=deps===nothing ? String[] : sort!(collect(deps))
        return Descriptor(SCHEMA_TAG,SCHEMA_VERSION,parent,foundation,carrier,ikind,body,quals,equality,stored)
    end
    kindcheck(body,Symbol[ikind],schemas)==:SetKind ||
        throw(ArgumentError("family body must be SetKind under the binder scope"))  # RIR-ID-10/QUAL-01
    for q in quals; kindcheck(q.subject,Symbol[ikind],schemas); end
    computed=computed_deps(body,quals)
    deps===nothing || sort!(collect(deps))==computed ||
        throw(ArgumentError("dependency manifest incomplete"))                      # RIR-ID-11
    Descriptor(SCHEMA_TAG,SCHEMA_VERSION,parent,foundation,carrier,ikind,body,quals,equality,computed)
end

# ---------------------------------------------------------------- wire codec (RIR-CODEC)
const KIND_BYTES=Dict(:SetKind=>0x00,:ObjKind=>0x01,:FamKind=>0x02)
const BYTE_KINDS=Dict(v=>k for (k,v) in KIND_BYTES)
const QUAL_BYTES=Dict(:membership=>0x01,:respectfulness=>0x02)
const BYTE_QUALS=Dict(v=>k for (k,v) in QUAL_BYTES)
function write_tlv(io,tag::UInt8,payload)
    write(io,tag); write(io,hton(UInt32(length(payload)))); write(io,payload)
end
function read_tlv(io)
    eof(io) && throw(ArgumentError("truncated wire: missing field"))   # RIR-CODEC-03
    bytesavailable(io)<5 && throw(ArgumentError("truncated wire: field header"))
    tag=read(io,UInt8); len=Int(ntoh(read(io,UInt32)))
    bytesavailable(io)<len && throw(ArgumentError("truncated wire: field payload"))
    (tag,read(io,len))
end
expect_field(io,tag)=((t,p)=read_tlv(io);
    t===tag || throw(ArgumentError("missing/out-of-order/unknown wire field")); p)
write_str(io,s)=(write(io,hton(UInt32(sizeof(s)))); write(io,s))
read_str(io)=(len=Int(ntoh(read(io,UInt32))); String(read(io,len)))
kind_byte(io)=(b=read(io,UInt8); get(BYTE_KINDS,b,nothing)===nothing ?
    throw(ArgumentError("unknown kind byte")) : BYTE_KINDS[b])

function emit_term(io,t::Term)
    p=IOBuffer()
    if t.tag===:const
        write(p,KIND_BYTES[t.kind]); write(p,t.id); write_tlv(io,0x20,take!(p))
    elseif t.tag===:bv
        write(p,KIND_BYTES[t.kind]); write(p,hton(UInt32(t.n))); write_tlv(io,0x21,take!(p))
    elseif t.tag===:apply
        write_str(p,t.id); emit_term(p,t.args[1]); write_tlv(io,0x22,take!(p))
    elseif t.tag===:union
        emit_term(p,t.args[1]); emit_term(p,t.args[2]); write_tlv(io,0x23,take!(p))
    elseif t.tag===:compr
        emit_term(p,t.args[1]); emit_formula(p,t.args[2]); write_tlv(io,0x24,take!(p))
    elseif t.tag===:fam
        write_str(p,t.id); write(p,KIND_BYTES[t.k2]); emit_term(p,t.args[1]); write_tlv(io,0x25,take!(p))
    elseif t.tag===:fval
        emit_term(p,t.args[1]); emit_term(p,t.args[2]); write_tlv(io,0x26,take!(p))
    elseif t.tag===:capture
        throw(ArgumentError("nominal capture has no wire form"))   # RIR-CODEC-07
    else; throw(ArgumentError("unknown term node"))
    end
end
function emit_formula(io,f::Formula)
    p=IOBuffer()
    if f.tag===:mem; emit_term(p,f.args[1]); emit_term(p,f.args[2]); write_tlv(io,0x40,take!(p))
    elseif f.tag===:idxeq; emit_term(p,f.args[1]); emit_term(p,f.args[2]); write_tlv(io,0x41,take!(p))
    elseif f.tag===:forall
        emit_term(p,f.args[1]); emit_formula(p,f.args[2]); write_tlv(io,0x42,take!(p))
    elseif f.tag===:exists
        emit_term(p,f.args[1]); emit_formula(p,f.args[2]); write_tlv(io,0x43,take!(p))
    elseif f.tag===:and; emit_formula(p,f.args[1]); emit_formula(p,f.args[2]); write_tlv(io,0x44,take!(p))
    else; throw(ArgumentError("unknown formula node"))
    end
end
function parse_term(bytes::Vector{UInt8})
    io=IOBuffer(bytes); t,p=read_tlv(io); node=parse_term_node(t,p)
    eof(io) || throw(ArgumentError("trailing bytes in term")); node
end
read_subterm(io)=((t,p)=read_tlv(io); parse_term_node(t,p))
read_subformula(io)=((t,p)=read_tlv(io); parse_formula_node(t,p))
function parse_term_node(tag,payload)
    io=IOBuffer(payload)
    node=nothing
    if tag===0x20
        k=kind_byte(io); node=tconst(String(read(io)),k)
    elseif tag===0x21
        k=kind_byte(io); n=Int(ntoh(read(io,UInt32))); node=tbv(n,k)
    elseif tag===0x22
        sid=read_str(io); node=tapply(sid,read_subterm(io))
    elseif tag===0x23; node=tunion(read_subterm(io),read_subterm(io))
    elseif tag===0x24; node=tcompr(read_subterm(io),read_subformula(io))
    elseif tag===0x25
        carrier=read_str(io); ik=kind_byte(io); node=tfam(carrier,ik,read_subterm(io))
    elseif tag===0x26; node=tfval(read_subterm(io),read_subterm(io))
    else; throw(ArgumentError("unknown wire tag (no authority/target fields exist)"))  # RIR-CODEC-02/03
    end
    eof(io) || throw(ArgumentError("trailing bytes in term node")); node
end
function parse_formula_node(tag,payload)
    io=IOBuffer(payload)
    node=nothing
    if tag===0x40; node=fmem(read_subterm(io),read_subterm(io))
    elseif tag===0x41; node=fidxeq(read_subterm(io),read_subterm(io))
    elseif tag===0x42; node=fall(read_subterm(io),read_subformula(io))
    elseif tag===0x43; node=fexists(read_subterm(io),read_subformula(io))
    elseif tag===0x44; node=fand(read_subformula(io),read_subformula(io))
    else; throw(ArgumentError("unknown wire tag"))
    end
    eof(io) || throw(ArgumentError("trailing bytes in formula node")); node
end
function encode_fields(schema_tag,schema_version,parent,foundation,carrier,ikind,body,quals,equality,deps)
    io=IOBuffer()
    write_tlv(io,0x01,Vector{UInt8}(codeunits(schema_tag)))
    v=IOBuffer(); write(v,hton(schema_version)); write_tlv(io,0x02,take!(v))
    write_tlv(io,0x03,Vector{UInt8}(codeunits(parent)))
    write_tlv(io,0x04,Vector{UInt8}(codeunits(foundation)))
    write_tlv(io,0x05,Vector{UInt8}(codeunits(carrier)))
    write_tlv(io,0x06,UInt8[KIND_BYTES[ikind]])
    b=IOBuffer(); emit_term(b,body); write_tlv(io,0x07,take!(b))
    q=IOBuffer(); write(q,hton(UInt32(length(quals))))
    for qual in quals
        qp=IOBuffer(); write(qp,QUAL_BYTES[qual.kind]); write_str(qp,qual.target)
        emit_term(qp,qual.subject); write_tlv(q,0x30,take!(qp))
    end
    write_tlv(io,0x08,take!(q))
    write_tlv(io,0x09,Vector{UInt8}(codeunits(equality)))
    d=IOBuffer(); write(d,hton(UInt32(length(deps)))); foreach(dep->write_str(d,dep),deps)
    write_tlv(io,0x0A,take!(d))
    take!(io)
end
function encode(d::Descriptor)
    is_session_local(d) &&
        throw(ArgumentError("session-local descriptor has no wire form"))  # RIR-CODEC-07/SCOPE-08
    encode_fields(d.schema_tag,d.schema_version,d.parent_identity,d.foundation_identity,
        d.index_carrier,d.index_kind,d.body,d.qualifications,d.equality_interpretation,d.dependencies)
end
Base.copy(d::Descriptor)=Descriptor(d.schema_tag,d.schema_version,d.parent_identity,
    d.foundation_identity,d.index_carrier,d.index_kind,d.body,copy(d.qualifications),
    d.equality_interpretation,copy(d.dependencies))
digest(d::Descriptor)=bytes2hex(sha256(encode(d)))   # RIR-ID-04
function decode_descriptor(bytes::Vector{UInt8},schemas)
    io=IOBuffer(bytes)
    tag=String(expect_field(io,0x01))
    tag==SCHEMA_TAG || throw(ArgumentError("wrong schema tag"))          # RIR-CODEC-03
    ver=expect_field(io,0x02); length(ver)==2 || throw(ArgumentError("bad version field"))
    version=ntoh(read(IOBuffer(ver),UInt16))
    version==SCHEMA_VERSION || throw(ArgumentError("unknown schema version"))  # RIR-ID-12
    parent=String(expect_field(io,0x03)); foundation=String(expect_field(io,0x04))
    carrier=String(expect_field(io,0x05))
    kb=expect_field(io,0x06); length(kb)==1 || throw(ArgumentError("bad kind field"))
    get(BYTE_KINDS,kb[1],nothing)===nothing && throw(ArgumentError("unknown kind byte"))
    ikind=BYTE_KINDS[kb[1]]
    body=parse_term(expect_field(io,0x07))
    qio=IOBuffer(expect_field(io,0x08)); nq=Int(ntoh(read(qio,UInt32)))
    quals=Qualification[]
    for _ in 1:nq
        t,p=read_tlv(qio); t===0x30 || throw(ArgumentError("unknown qualification tag"))
        pio=IOBuffer(p); qb=read(pio,UInt8)
        get(BYTE_QUALS,qb,nothing)===nothing && throw(ArgumentError("unknown qualification kind"))
        target=read_str(pio); subject=read_subterm(pio)
        eof(pio) || throw(ArgumentError("trailing bytes in qualification"))
        push!(quals,Qualification(BYTE_QUALS[qb],subject,target))
    end
    eof(qio) || throw(ArgumentError("trailing bytes in qualifications"))
    equality=String(expect_field(io,0x09))
    dio=IOBuffer(expect_field(io,0x0A)); nd=Int(ntoh(read(dio,UInt32)))
    deps=[read_str(dio) for _ in 1:nd]
    eof(dio) || throw(ArgumentError("trailing bytes in dependencies"))
    eof(io) || throw(ArgumentError("trailing bytes after descriptor"))   # RIR-CODEC-03
    # Decode reconstructs syntax only (RIR-CODEC-04); the constructor revalidates kinds
    # and recomputes the dependency manifest (RIR-ID-11). Authority is separate: admit().
    Descriptor(parent,foundation,carrier,ikind,body,quals,equality,deps,schemas)
end

# ---------------------------------------------------------------- registry / admission
struct Registry   # externally supplied; replay mints no authority (RIR-REPLAY-03)
    parents::Set{String}
    foundations::Set{String}
    index_carriers::Dict{String,Symbol}
    equality_interpretations::Set{String}
    external_ids::Set{String}
    schemas::Dict{String,SchemaSig}
end
registry_state(r)=join(sort!([join(sort!(collect(r.parents)),","),
    join(sort!(collect(r.foundations)),","),
    join(sort!(["$k=>$v" for (k,v) in r.index_carriers]),","),
    join(sort!(collect(r.equality_interpretations)),","),
    join(sort!(collect(r.external_ids)),","),
    join(sort!(["$k=>$(v.arg_kind)/$(v.result_kind)/$(v.qual_target)/$(v.requires_respectfulness)"
        for (k,v) in r.schemas]),",")]),"|")
has_qual(d,kind,target)=any(q->q.kind===kind && q.target==target,d.qualifications)
function admit(d::Descriptor,r::Registry)   # pure; failure mutates nothing (RIR-AUTH-07)
    is_session_local(d) && throw(ArgumentError("session-local descriptor at admission"))
    d.parent_identity in r.parents || throw(ArgumentError("foreign parent identity"))   # RIR-ID-07
    d.foundation_identity in r.foundations || throw(ArgumentError("foreign foundation identity"))
    haskey(r.index_carriers,d.index_carrier) ||
        throw(ArgumentError("unadmitted index carrier"))                                # RIR-ID-08
    r.index_carriers[d.index_carrier]==d.index_kind ||
        throw(ArgumentError("index kind mismatch"))                                     # RIR-ID-09
    d.equality_interpretation in r.equality_interpretations ||
        throw(ArgumentError("unknown equality interpretation"))                         # RIR-EQ-05
    kindcheck(d.body,Symbol[d.index_kind],r.schemas)==:SetKind ||
        throw(ArgumentError("body ill-formed under binder scope"))                      # RIR-QUAL-01/03
    for q in d.qualifications; kindcheck(q.subject,Symbol[d.index_kind],r.schemas); end
    for dep in d.dependencies
        if startswith(dep,"schema:")
            haskey(r.schemas,dep[8:end]) || throw(ArgumentError("unknown schema dependency"))
        elseif startswith(dep,"carrier:")
            haskey(r.index_carriers,dep[9:end]) || throw(ArgumentError("foreign carrier dependency"))
        else
            dep in r.external_ids || throw(ArgumentError("foreign/unknown dependency")) # e.g. Sets-universe
        end
    end
    for s in schema_uses(d.body)
        sig=r.schemas[s]
        sig.qual_target!==nothing && !has_qual(d,:membership,sig.qual_target) &&
            throw(ArgumentError("partial schema qualification missing from manifest"))  # RIR-QUAL-06
        sig.requires_respectfulness && !has_qual(d,:respectfulness,s) &&
            throw(ArgumentError("respectfulness requirement missing from manifest"))    # RIR-EQ-08(a)
    end
    true
end

# ---------------------------------------------------------------- value semantics (RIR-VAL)
struct DeferredRecipe   # session-local value recipe (RIR-VAL-02b/04, RIR-QUAL-05)
    descriptor::Descriptor
    index::Term
    unmet::Vector{Tuple{Symbol,Term,String}}
    met::Vector{Tuple{Symbol,Term,String}}
end
encode(::DeferredRecipe)=throw(ArgumentError("deferred recipe is session-local: no wire form"))
digest(::DeferredRecipe)=throw(ArgumentError("deferred recipe is session-local: no digest"))
function value(d::Descriptor,p::Term;current_facts=Set{Tuple{Symbol,Term,String}}(),schemas)
    is_session_local(d) && throw(ArgumentError("session-local descriptor has no values"))
    isempty(free_bvs(p)) || throw(ArgumentError("open index term"))
    kindcheck(p,Symbol[],schemas)==d.index_kind ||
        throw(ArgumentError("index kind at evaluation"))                    # RIR-VAL-05
    lowered=subst(d.body,0,p)                                               # RIR-VAL-01
    reqs=[(q.kind,subst(q.subject,0,p),q.target) for q in d.qualifications] # RIR-QUAL-07 transport
    unmet=[rq for rq in reqs if !(rq in current_facts)]
    met=[rq for rq in reqs if rq in current_facts]
    isempty(unmet) && return lowered                       # READY: canonical SetKind term
    DeferredRecipe(d,p,unmet,met)                          # DEFERRED: session-local recipe
end
function lower_recipe(rc::DeferredRecipe;current_facts)
    all(rq->rq in current_facts,rc.unmet) ||
        throw(ArgumentError("unmet requirements: stale qualification"))     # RIR-QUAL-08
    subst(rc.descriptor.body,0,rc.index)
end
struct SavedContext; facts; end   # saved environment mints no authority (RIR-SCOPE-10)
with_saved_context(d,::SavedContext)=d

# ---------------------------------------------------------------- firewall (RIR-AUTH)
formation_domain(::Descriptor)=throw(ArgumentError("family descriptor is not carrier authority")) # RIR-AUTH-01
collect_all_values(::Descriptor)=throw(ArgumentError(
    "unsupported operation: the descriptor does not create the range set {f(i)}"))   # RIR-AUTH-04

# ---------------------------------------------------------------- concrete evaluation oracle
# Independent interpreter: Const via env, schema functions via fns, Fam/FVal via closures.
# Makes shift errors observable as wrong evaluated sets (RIR-SCOPE-02/03).
function oeval(x,env,fns,rel,stack)
    if x isa Term
        if x.tag===:const; env[x.id]
        elseif x.tag===:bv; stack[end-x.n]
        elseif x.tag===:apply; fns[x.id](oeval(x.args[1],env,fns,rel,stack))
        elseif x.tag===:union; union(oeval(x.args[1],env,fns,rel,stack),oeval(x.args[2],env,fns,rel,stack))
        elseif x.tag===:compr
            dom=oeval(x.args[1],env,fns,rel,stack)
            Set(y for y in dom if oeval(x.args[2],env,fns,rel,[stack...,y]))
        elseif x.tag===:fam; (i->oeval(x.args[1],env,fns,rel,[stack...,i]))
        elseif x.tag===:fval; oeval(x.args[1],env,fns,rel,stack)(oeval(x.args[2],env,fns,rel,stack))
        else; throw(ArgumentError("oracle: unknown term node"))
        end
    else
        if x.tag===:mem; oeval(x.args[1],env,fns,rel,stack) in oeval(x.args[2],env,fns,rel,stack)
        elseif x.tag===:idxeq; rel(oeval(x.args[1],env,fns,rel,stack),oeval(x.args[2],env,fns,rel,stack))
        elseif x.tag===:forall
            all(y->oeval(x.args[2],env,fns,rel,[stack...,y]),oeval(x.args[1],env,fns,rel,stack))
        elseif x.tag===:exists
            any(y->oeval(x.args[2],env,fns,rel,[stack...,y]),oeval(x.args[1],env,fns,rel,stack))
        elseif x.tag===:and; oeval(x.args[1],env,fns,rel,stack) && oeval(x.args[2],env,fns,rel,stack)
        else; throw(ArgumentError("oracle: unknown formula node"))
        end
    end
end

# ---------------------------------------------------------------- respectfulness (RIR-EQ-07/08)
struct TrustedFixtureEvidence   # clearly-marked design fixture, NOT production authority
    schema::String
    note::String
    TrustedFixtureEvidence(schema,note)=occursin("TRUSTED-FIXTURE",note) ?
        new(schema,note) : throw(ArgumentError("evidence must be marked TRUSTED-FIXTURE"))
end
function treat_as_functional(d::Descriptor,r::Registry,env,fns,rel,carrier_elements;evidence=nothing)
    admit(d,r)
    used=[s for s in schema_uses(d.body) if r.schemas[s].requires_respectfulness]
    isempty(used) && return true
    evidence===nothing &&
        throw(ArgumentError("respectfulness evidence required (admission does not certify)")) # (b)
    evidence isa TrustedFixtureEvidence ||
        throw(ArgumentError("unprovenanced respectfulness evidence"))
    for s in used
        evidence.schema==s || throw(ArgumentError("evidence scope mismatch"))
    end
    for i in carrier_elements, j in carrier_elements   # concrete counterexample check (d)
        rel(i,j) || continue
        oeval(d.body,env,fns,rel,Any[i])==oeval(d.body,env,fns,rel,Any[j]) ||
            throw(ArgumentError("respectfulness counterexample: family is not functional"))
    end
    true
end

# ---------------------------------------------------------------- fixtures
const SCHEMAS=Dict{String,SchemaSig}(
    "f"=>SchemaSig(:ObjKind,:SetKind,nothing,false),
    "sing"=>SchemaSig(:ObjKind,:SetKind,nothing,false),
    "q"=>SchemaSig(:ObjKind,:SetKind,"D",false),   # partial: arg ∈ D (RIR-QUAL-06)
    "h"=>SchemaSig(:ObjKind,:SetKind,nothing,true),  # respectful fixture: h(i)={i%2}
    "g"=>SchemaSig(:ObjKind,:SetKind,nothing,true))  # parity-violating fixture: g(i)={i}
const EQUALITY="foundation.set-equality.v1"
mkdesc(body;parent="T0",foundation="FND0",carrier="I",ikind=:ObjKind,
    quals=Qualification[],eq=EQUALITY,deps=nothing)=
    Descriptor(parent,foundation,carrier,ikind,body,quals,eq,deps,SCHEMAS)
function base_registry()
    Registry(Set(["T0"]),Set(["FND0"]),Dict("I"=>:ObjKind,"J"=>:ObjKind,"K"=>:SetKind),
        Set([EQUALITY,"foundation.set-equality.v2"]),
        Set(["A","B","D","E","c0","c1","i0","i1","i2","i3"]),SCHEMAS)
end
function fixtures()
    bv0=tbv(0,:ObjKind)
    reg=base_registry()
    env=Dict{String,Any}("A"=>Set([1,2]),"B"=>Set([2,3]),"D"=>Set([0,1,2]),"E"=>Set([1,2]),
        "c0"=>0,"c1"=>1,"i0"=>0,"i1"=>1,"i2"=>2,"i3"=>3)
    fns=Dict{String,Any}("f"=>i->Set([i,i+10]),"sing"=>i->Set([i]),"q"=>i->Set([i,99]),
        "h"=>i->Set([mod(i,2)]),"g"=>i->Set([i]))
    rel=(a,b)->a isa Integer && b isa Integer && mod(a,2)==mod(b,2)   # ~I: parity on 0..3
    d_const=mkdesc(tconst("A",:SetKind))
    d_dep=mkdesc(tapply("f",bv0))
    d_nested=mkdesc(tfval(tfam("J",:ObjKind,tunion(tconst("A",:SetKind),tapply("sing",bv0))),bv0))
    d_union=mkdesc(tunion(tconst("A",:SetKind),tconst("B",:SetKind)))
    d_qual=mkdesc(tapply("q",bv0);quals=[Qualification(:membership,bv0,"D")])
    d_resp_h=mkdesc(tapply("h",bv0);quals=[Qualification(:respectfulness,tapply("h",bv0),"h")])
    d_resp_g=mkdesc(tapply("g",bv0);quals=[Qualification(:respectfulness,tapply("g",bv0),"g")])
    d_dirty=mkdesc(tunion(tconst("A",:SetKind),tbv(1,:SetKind)))   # open BV1: session-local
    d_capture=mkdesc(tunion(tconst("A",:SetKind),tcapture("surf",:SetKind)))  # session-local
    (;reg,env,fns,rel,d_const,d_dep,d_nested,d_union,d_qual,d_resp_h,d_resp_g,d_dirty,d_capture)
end

# ---------------------------------------------------------------- assertion families
function count_ts(ts)
    p=getfield(ts,:n_passed); t=p
    for r in ts.results
        if r isa Test.Result; t+=1
        elseif r isa Test.AbstractTestSet
            a,b=count_ts(r); p+=a; t+=b
        end
    end
    (p,t)
end
function run_family(name,body)
    try
        ts=@testset "$name" begin; body(); end
        p,t=count_ts(ts); println("FAMILY $name $p/$t"); (p,t,true)
    catch e
        e isa Test.TestSetException || rethrow()
        tot=e.pass+e.fail+e.error+e.broken
        println("FAMILY $name $(e.pass)/$tot FAIL"); (e.pass,tot,false)
    end
end

function fam_ast()
    fx=fixtures(); S=SCHEMAS
    @test kindcheck(fx.d_dep.body,Symbol[:ObjKind],S)==:SetKind              # RIR-ID-10
    @test_throws ArgumentError kindcheck(tbv(1,:ObjKind),Symbol[:ObjKind],S) # open BV / scope leak
    @test_throws ArgumentError mkdesc(bv_wrong_kind())                       # body kind != SetKind
    @test_throws ArgumentError kindcheck(tapply("f",tconst("A",:SetKind)),Symbol[],S)
    @test_throws ArgumentError kindcheck(tapply("nope",tbv(0,:ObjKind)),Symbol[:ObjKind],S)
    @test_throws ArgumentError kindcheck(tfval(tfam("J",:ObjKind,tconst("A",:SetKind)),
        tconst("A",:SetKind)),Symbol[:ObjKind],S)                            # FVal index kind
    @test free_bvs(tcompr(tconst("D",:SetKind),fmem(tbv(0,:ObjKind),
        tapply("f",tbv(1,:ObjKind)))))==Set((0,))                            # BV1 under one binder
    @test free_bvs(fx.d_nested.body)==Set((0,))
    a=lower(ncompr(nconst("D",:SetKind),"i",nmem(nvar("i",:ObjKind),nconst("A",:SetKind))))
    b=lower(ncompr(nconst("D",:SetKind),"j",nmem(nvar("j",:ObjKind),nconst("A",:SetKind))))
    @test a==b   # alpha-normalization is the de Bruijn form itself (RIR-ID-05)
    @test kindcheck(a,Symbol[:ObjKind],S)==:SetKind
end
bv_wrong_kind()=tbv(0,:ObjKind)

function fam_subst()
    fx=fixtures(); env=fx.env; fns=fx.fns; rel=fx.rel
    B=tconst("B",:SetKind)
    # Depth 1, cross-checked against the nominal reference in both directions.
    nt1=ncompr(nconst("D",:SetKind),"x",nmem(nvar("x",:ObjKind),nvar("s",:SetKind)))
    db1=tcompr(tconst("D",:SetKind),fmem(tbv(0,:ObjKind),tbv(1,:SetKind)))
    hand1=tcompr(tconst("D",:SetKind),fmem(tbv(0,:ObjKind),B))
    @test lower(nt1,["s"])==db1
    @test lower(n_subst(nt1,"s",nconst("B",:SetKind)))==subst(db1,0,B)
    @test subst(db1,0,B)==hand1
    @test oeval(subst(db1,0,B),env,fns,rel,Any[])==Set([2])
    # Depth 2 (family binder over comprehension binder).
    nt2=nfam("K",:SetKind,"u",ncompr(nconst("D",:SetKind),"x",
        nmem(nvar("x",:ObjKind),nvar("s",:SetKind))))
    db2=tfam("K",:SetKind,tcompr(tconst("D",:SetKind),fmem(tbv(0,:ObjKind),tbv(2,:SetKind))))
    @test lower(nt2,["s"])==db2
    @test lower(n_subst(nt2,"s",nconst("B",:SetKind)))==subst(db2,0,B)
    @test oeval(subst(db2,0,B),env,fns,rel,Any[])(Set([9]))==Set([2])
    # Depth 3 (family over comprehension over forall).
    nt3=nfam("K",:SetKind,"u",ncompr(nconst("D",:SetKind),"x",
        nforall(nconst("E",:SetKind),"y",nmem(nvar("y",:ObjKind),nvar("s",:SetKind)))))
    db3=tfam("K",:SetKind,tcompr(tconst("D",:SetKind),
        fall(tconst("E",:SetKind),fmem(tbv(0,:ObjKind),tbv(3,:SetKind)))))
    @test lower(nt3,["s"])==db3
    @test lower(n_subst(nt3,"s",nconst("B",:SetKind)))==subst(db3,0,B)
    @test oeval(subst(db3,0,B),env,fns,rel,Any[])(Set([9]))==Set{Int}()
    # Capture safety (RIR-SCOPE-04): binder name collides with free name of replacement.
    res=n_subst(nt1,"x",nvar("x",:SetKind))  # shadowed binder untouched
    @test res==nt1                            # foreign binder distinctness (RIR-SCOPE-05)
    cap=n_subst(nt1,"s",nvar("x",:SetKind))
    @test cap.name!="x" && "x" in n_free(cap) # freshened, not captured
    @test lower(cap,["x"])==subst(db1,0,tbv(0,:SetKind))
    # Missing-shift / double-shift mutants, observable through the oracle (RIR-SCOPE-02/03).
    X=Set([9]); W=Set([5])
    t_mut=tfam("K",:SetKind,tunion(tbv(0,:SetKind),tbv(2,:SetKind)))   # free BV1 at root
    r=tbv(0,:SetKind)
    good=subst(t_mut,1,r)
    @test lower(n_subst(nfam("K",:SetKind,"u",
        nunion(nvar("u",:SetKind),nvar("z",:SetKind))),"z",nvar("x",:SetKind)),["w","x"])==good
    @test oeval(good,env,fns,rel,Any[W,X])(Set([1]))==Set([1,9])
    @test oeval(subst_noshift(t_mut,1,r),env,fns,rel,Any[W,X])(Set([1]))==Set([1])     # wrong set
    @test oeval(subst_doubleshift(t_mut,1,r),env,fns,rel,Any[W,X])(Set([1]))==Set([1,5]) # wrong set
end

function fam_scope_matrix()   # RIR-SCOPE-01 nested binder coverage
    fx=fixtures(); reg=fx.reg; env=fx.env; fns=fx.fns; rel=fx.rel
    ev=(d,i)->oeval(d.body,env,fns,rel,Any[i])
    bv0=tbv(0,:ObjKind)
    s1=mkdesc(tapply("f",bv0))                                   # body using BV0
    @test kindcheck(s1.body,Symbol[:ObjKind],SCHEMAS)==:SetKind && ev(s1,1)==Set([1,11])
    s2=mkdesc(tcompr(tconst("D",:SetKind),fmem(bv0,tapply("f",tbv(1,:ObjKind)))))  # BV1 under 1 binder
    @test ev(s2,1)==Set([1])
    @test ev(fx.d_nested,1)==Set([1,2])                          # family nested inside family
    s4=mkdesc(tcompr(tconst("D",:SetKind),fall(tconst("E",:SetKind),
        fmem(bv0,tfval(tfam("J",:ObjKind,tapply("sing",bv0)),tbv(2,:ObjKind))))))  # family under ForallF
    @test ev(s4,1)==Set{Int}()
    s5=mkdesc(tcompr(tconst("D",:SetKind),fexists(tconst("E",:SetKind),
        fmem(bv0,tfval(tfam("J",:ObjKind,tapply("sing",bv0)),tbv(2,:ObjKind))))))  # family under ExistsF
    @test ev(s5,1)==Set([0,1,2])
    s6=mkdesc(tcompr(tconst("D",:SetKind),fall(tconst("E",:SetKind),
        fmem(bv0,tconst("A",:SetKind)))))                        # ForallF inside family body
    @test ev(s6,0)==Set([0,1,2])
    s7=mkdesc(tcompr(tconst("D",:SetKind),fexists(tconst("E",:SetKind),
        fmem(bv0,tconst("B",:SetKind)))))                        # ExistsF inside family body
    @test ev(s7,0)==Set([0,1,2])
    s8=mkdesc(tcompr(tconst("D",:SetKind),fmem(bv0,tconst("B",:SetKind))))  # Comprehension in body
    @test ev(s8,0)==Set([2])
    s9=mkdesc(tcompr(tconst("D",:SetKind),fmem(bv0,
        tfval(tfam("J",:ObjKind,tunion(tconst("A",:SetKind),tconst("B",:SetKind))),
        tbv(1,:ObjKind)))))                                      # FVal inside nested binder
    @test ev(s9,1)==Set([1,2])
    s10=mkdesc(tapply("f",bv0))                                  # Apply depending on index
    @test ev(s10,2)==Set([2,12])
    @test admit(s4,reg) && admit(s9,reg)                         # matrix members admit cleanly
end

function fam_identity()
    fx=fixtures()
    d1=mkdesc(tapply("f",tbv(0,:ObjKind))); d2=mkdesc(tapply("f",tbv(0,:ObjKind)))
    @test digest(d1)==digest(d2)                                  # RIR-ID-04
    ai=mkdesc(lower(ncompr(nconst("D",:SetKind),"i",
        nmem(nvar("i",:ObjKind),nconst("A",:SetKind)))))
    aj=mkdesc(lower(ncompr(nconst("D",:SetKind),"j",
        nmem(nvar("j",:ObjKind),nconst("A",:SetKind)))))
    @test digest(ai)==digest(aj)                                  # RIR-ID-05 display names never bind
    e1=mkdesc(tunion(tconst("A",:SetKind),tconst("B",:SetKind)))
    e2=mkdesc(tunion(tconst("B",:SetKind),tconst("A",:SetKind)))
    @test digest(e1)!=digest(e2)                                  # RIR-EQ-01/ID-06: identity != equality
    @test oeval(e1.body,fx.env,fx.fns,fx.rel,Any[0])==oeval(e2.body,fx.env,fx.fns,fx.rel,Any[0])
    base=digest(fx.d_const)                                       # RIR-CODEC-06 mutation matrix
    @test digest(mkdesc(tconst("A",:SetKind);parent="T0b"))!=base
    @test digest(mkdesc(tconst("A",:SetKind);foundation="FNDb"))!=base
    @test digest(mkdesc(tconst("A",:SetKind);carrier="J"))!=base
    @test digest(mkdesc(tconst("A",:SetKind);ikind=:SetKind))!=base
    @test digest(mkdesc(tconst("B",:SetKind)))!=base
    @test digest(mkdesc(tconst("A",:SetKind);
        quals=[Qualification(:membership,tbv(0,:ObjKind),"D")]))!=base
    @test digest(mkdesc(tconst("A",:SetKind);eq="foundation.set-equality.v2"))!=base
    tampered=encode_fields(SCHEMA_TAG,SCHEMA_VERSION,"T0","FND0","I",:ObjKind,
        tconst("A",:SetKind),Qualification[],EQUALITY,["A","bogus"])
    @test bytes2hex(sha256(tampered))!=base                       # tampered dependency list
    mistagged=encode_fields("setsemantics.other",SCHEMA_VERSION,"T0","FND0","I",:ObjKind,
        tconst("A",:SetKind),Qualification[],EQUALITY,["A"])
    @test bytes2hex(sha256(mistagged))!=base
end

function fam_codec()
    fx=fixtures(); reg=fx.reg
    for d in (fx.d_const,fx.d_dep,fx.d_nested,fx.d_union,fx.d_qual)   # RIR-CODEC-05
        bytes=encode(d); back=decode_descriptor(bytes,SCHEMAS)
        @test encode(back)==bytes && digest(back)==digest(d) && admit(back,reg)
    end
    @test_throws ArgumentError encode(fx.d_dirty)                     # RIR-CODEC-07
    @test_throws ArgumentError digest(fx.d_dirty)
    good=encode(fx.d_const)
    @test_throws ArgumentError decode_descriptor([good; UInt8[0x7F,0,0,0,4,0x74,0x72,0x75,0x65]],SCHEMAS)  # "authorized=true" trailing tag
    io=IOBuffer()
    write_tlv(io,0x01,Vector{UInt8}(codeunits(SCHEMA_TAG)))
    v=IOBuffer(); write(v,hton(SCHEMA_VERSION)); write_tlv(io,0x02,take!(v))
    write_tlv(io,0x7E,Vector{UInt8}(codeunits("U")))                  # forged "target" field
    @test_throws ArgumentError decode_descriptor(take!(io),SCHEMAS)   # RIR-ID-02 wire level
    @test_throws ArgumentError decode_descriptor(good[1:end-10],SCHEMAS)  # truncated/missing field
    tampered=encode_fields(SCHEMA_TAG,SCHEMA_VERSION,"T0","FND0","I",:ObjKind,
        tconst("A",:SetKind),Qualification[],EQUALITY,["A","bogus"])
    @test_throws ArgumentError decode_descriptor(tampered,SCHEMAS)    # RIR-ID-11 manifest mismatch
    badtag=encode_fields("setsemantics.other",SCHEMA_VERSION,"T0","FND0","I",:ObjKind,
        tconst("A",:SetKind),Qualification[],EQUALITY,["A"])
    @test_throws ArgumentError decode_descriptor(badtag,SCHEMAS)      # wrong schema tag
    badver=encode_fields(SCHEMA_TAG,UInt16(2),"T0","FND0","I",:ObjKind,
        tconst("A",:SetKind),Qualification[],EQUALITY,["A"])
    @test_throws ArgumentError decode_descriptor(badver,SCHEMAS)      # RIR-ID-12 unknown version
    foreign=decode_descriptor(encode_fields(SCHEMA_TAG,SCHEMA_VERSION,"foreign.T0","FND0","I",
        :ObjKind,tconst("A",:SetKind),Qualification[],EQUALITY,["A"]),SCHEMAS)
    @test_throws ArgumentError admit(foreign,reg)   # decode is syntax only; authority separate
end

function fam_closedness()   # RIR-SCOPE-07..10
    fx=fixtures()
    @test !is_session_local(fx.d_const) && is_closed(fx.d_const)      # closed + portable
    @test is_session_local(fx.d_dirty) && is_session_local(fx.d_capture)
    @test_throws ArgumentError encode(deepcopy(fx.d_dirty))           # RIR-SCOPE-09
    @test_throws ArgumentError encode(copy(fx.d_dirty))
    @test_throws ArgumentError digest(deepcopy(fx.d_capture))
    ctx=SavedContext(Set())
    @test is_session_local(with_saved_context(fx.d_dirty,ctx))        # RIR-SCOPE-10
    @test_throws ArgumentError encode(with_saved_context(fx.d_dirty,ctx))
    @test_throws ArgumentError admit(fx.d_dirty,fx.reg)               # terminal at admission
end

function fam_admission()
    fx=fixtures(); reg=fx.reg
    @test admit(fx.d_dep,reg)
    @test registry_state(reg) isa String
    before=registry_state(reg)
    @test_throws ArgumentError admit(mkdesc(tconst("A",:SetKind);parent="foreign.T0"),reg)  # RIR-ID-07
    @test registry_state(reg)==before                                # RIR-AUTH-07 failure atomicity
    @test_throws ArgumentError admit(mkdesc(tconst("A",:SetKind);foundation="foreign.F"),reg)
    @test_throws ArgumentError admit(mkdesc(tconst("A",:SetKind);carrier="foreign.I"),reg)  # RIR-ID-08
    @test_throws ArgumentError admit(mkdesc(tconst("A",:SetKind);carrier="K"),reg)          # RIR-ID-09 kind
    @test_throws ArgumentError admit(mkdesc(tconst("A",:SetKind);eq="foundation.set-equality.v9"),reg)  # RIR-EQ-05
    @test_throws ArgumentError admit(mkdesc(tconst("Sets-universe",:SetKind)),reg)  # universal-Sets reject
    @test_throws ArgumentError mkdesc(tapply("q",tbv(0,:ObjKind));
        quals=[Qualification(:membership,tbv(0,:ObjKind),"D")],deps=["schema:q"])   # RIR-ID-11
    @test registry_state(reg)==before
end

function fam_value()
    fx=fixtures(); env=fx.env; fns=fx.fns; rel=fx.rel
    p=tconst("c1",:ObjKind)
    Γ=Set{Tuple{Symbol,Term,String}}(((:membership,p,"D"),))
    v=value(fx.d_qual,p;current_facts=Γ,schemas=SCHEMAS)              # READY (RIR-VAL-02a)
    @test v isa Term && kindcheck(v,Symbol[],SCHEMAS)==:SetKind
    @test oeval(v,env,fns,rel,Any[])==Set([1,99])
    rc=value(fx.d_qual,p;current_facts=Set{Tuple{Symbol,Term,String}}(),schemas=SCHEMAS)
    @test rc isa DeferredRecipe && rc.unmet==[(:membership,p,"D")]    # DEFERRED (RIR-VAL-02b)
    @test rc.descriptor===fx.d_qual && rc.index==p                    # provenance (RIR-VAL-04)
    @test_throws ArgumentError encode(rc)                             # session-local recipe
    @test lower_recipe(rc;current_facts=Γ)==v                         # later facts discharge it
    @test_throws ArgumentError lower_recipe(rc;
        current_facts=Set{Tuple{Symbol,Term,String}}())               # RIR-QUAL-08 stale replay
    @test_throws ArgumentError value(fx.d_dep,tconst("A",:SetKind);schemas=SCHEMAS)  # RIR-VAL-05
    plain=value(fx.d_dep,tconst("i2",:ObjKind);schemas=SCHEMAS)       # RIR-VAL-01
    @test oeval(plain,env,fns,rel,Any[])==Set([2,12])
    @test !hasfield(Descriptor,:output)   # value extraction touches no output carrier (RIR-VAL-03)
end

function fam_respectfulness()   # RIR-EQ-07/08
    fx=fixtures(); reg=fx.reg; elems=[0,1,2,3]
    @test_throws ArgumentError admit(mkdesc(tapply("h",tbv(0,:ObjKind))),reg)  # (a) manifest required
    @test admit(fx.d_resp_h,reg)   # admission binds requirements; it does NOT certify the law
    @test_throws ArgumentError treat_as_functional(fx.d_resp_h,reg,fx.env,fx.fns,fx.rel,elems)  # (b)
    token_h=TrustedFixtureEvidence("h","TRUSTED-FIXTURE respectfulness of h (design evidence only)")
    @test treat_as_functional(fx.d_resp_h,reg,fx.env,fx.fns,fx.rel,elems;evidence=token_h)      # (c)
    token_g=TrustedFixtureEvidence("g","TRUSTED-FIXTURE claimed respectfulness of g (design evidence only)")
    @test_throws ArgumentError treat_as_functional(fx.d_resp_g,reg,fx.env,fx.fns,fx.rel,elems;
        evidence=token_g)                                                # (d) counterexample 0~2
    @test fx.fns["g"](0)!=fx.fns["g"](2) && fx.rel(0,2)                  # oracle sees the violation
    @test fx.fns["h"](0)==fx.fns["h"](2)
end

function fam_firewall()   # RIR-AUTH-01..06
    fx=fixtures()
    @test_throws ArgumentError formation_domain(fx.d_const)              # RIR-AUTH-01
    for f in (:target,:ambient,:index_set,:output,:range,:is_authorized,:is_core,:trusted)
        @test !hasfield(Descriptor,f)                                    # RIR-ID-02/03, AUTH-02
    end
    @test_throws MethodError mkdesc(tconst("A",:SetKind);target="U")     # compile-level impossibility
    @test_throws ArgumentError collect_all_values(fx.d_const)            # RIR-AUTH-04
    @test_throws ArgumentError admit(mkdesc(tconst("A",:SetKind);
        parent=digest(fx.d_const)),fx.reg)                               # authority-from-digest reject
end

function fam_mutants()   # Part XXV design-mutant evidence
    fx=fixtures(); reg=fx.reg; base=digest(fx.d_const)
    @test_throws ArgumentError admit(mkdesc(tconst("A",:SetKind);parent=""),reg)  # drop parent
    @test digest(mkdesc(tconst("A",:SetKind);parent=""))!=base
    @test_throws ArgumentError mkdesc(tconst("A",:SetKind);eq="")        # drop equality interp
    @test_throws ArgumentError mkdesc(tapply("q",tbv(0,:ObjKind));       # drop qualification dep
        quals=[Qualification(:membership,tbv(0,:ObjKind),"D")],deps=["schema:q"])
    io=IOBuffer(); write_tlv(io,0x7E,Vector{UInt8}(codeunits("U")))
    @test_throws ArgumentError decode_descriptor(take!(io),SCHEMAS)      # accept output target
    @test_throws ArgumentError encode(fx.d_dirty)                        # open-BV codec
    ai=mkdesc(lower(ncompr(nconst("D",:SetKind),"i",nmem(nvar("i",:ObjKind),nconst("A",:SetKind)))))
    aj=mkdesc(lower(ncompr(nconst("D",:SetKind),"z",nmem(nvar("z",:ObjKind),nconst("A",:SetKind)))))
    @test digest(ai)==digest(aj)      # skip alpha normalization: identity invariant anyway
    t_mut=tfam("K",:SetKind,tunion(tbv(0,:SetKind),tbv(2,:SetKind))); r=tbv(0,:SetKind)
    X=Set([9]); W=Set([5])
    @test oeval(subst_noshift(t_mut,1,r),fx.env,fx.fns,fx.rel,Any[W,X])(Set([1]))!=Set([1,9])  # drop shift
    @test oeval(subst_doubleshift(t_mut,1,r),fx.env,fx.fns,fx.rel,Any[W,X])(Set([1]))!=Set([1,9]) # double shift
    good=encode(fx.d_const)
    @test_throws ArgumentError decode_descriptor([good; UInt8[0x7F,0,0,0,1,0x31]],SCHEMAS)  # encoded authority bit
    tampered=encode_fields(SCHEMA_TAG,SCHEMA_VERSION,"T0","FND0","I",:ObjKind,
        tconst("A",:SetKind),Qualification[],EQUALITY,["A","bogus"])
    @test bytes2hex(sha256(tampered))!=base                              # tampered dependency list
    @test_throws ArgumentError decode_descriptor(tampered,SCHEMAS)
    @test_throws ArgumentError admit(mkdesc(tconst("A",:SetKind);parent="foreign.T0"),reg)
    @test_throws ArgumentError admit(mkdesc(tconst("A",:SetKind);foundation="foreign.F"),reg)
    @test_throws ArgumentError admit(mkdesc(tconst("A",:SetKind);eq="foreign.eq"),reg)
    badver=encode_fields(SCHEMA_TAG,UInt16(2),"T0","FND0","I",:ObjKind,
        tconst("A",:SetKind),Qualification[],EQUALITY,["A"])
    @test_throws ArgumentError decode_descriptor(badver,SCHEMAS)         # unknown schema version
end

function fam_positive()   # Part XXIV #130
    fx=fixtures(); reg=fx.reg
    @test admit(fx.d_const,reg) && oeval(fx.d_const.body,fx.env,fx.fns,fx.rel,Any[3])==Set([1,2])
    @test admit(fx.d_dep,reg) && oeval(fx.d_dep.body,fx.env,fx.fns,fx.rel,Any[0])==Set([0,10])
    @test admit(fx.d_nested,reg)
    @test admit(fx.d_union,reg) && oeval(fx.d_union.body,fx.env,fx.fns,fx.rel,Any[0])==Set([1,2,3])
    p=tconst("c1",:ObjKind)
    rc=value(fx.d_qual,p;current_facts=Set{Tuple{Symbol,Term,String}}(),schemas=SCHEMAS)
    @test rc isa DeferredRecipe
    @test lower_recipe(rc;current_facts=Set{Tuple{Symbol,Term,String}}(((:membership,p,"D"),))) isa Term
    ai=mkdesc(lower(ncompr(nconst("D",:SetKind),"i",nmem(nvar("i",:ObjKind),nconst("A",:SetKind)))))
    aj=mkdesc(lower(ncompr(nconst("D",:SetKind),"j",nmem(nvar("j",:ObjKind),nconst("A",:SetKind)))))
    @test digest(ai)==digest(aj)   # alpha-renamed equivalent: identical digest
    @test digest(decode_descriptor(encode(fx.d_nested),SCHEMAS))==digest(fx.d_nested)  # roundtrip
end

const FAMILIES=Pair{String,Function}[
    "R-AST kinding (RIR-ID-10/QUAL-01)"=>fam_ast,
    "R-substitution and shift oracle (RIR-SCOPE-02/03/04)"=>fam_subst,
    "R-SCOPE-01 nested binder matrix"=>fam_scope_matrix,
    "R-identity alpha digest (RIR-ID-04/05/06 EQ-01 CODEC-06)"=>fam_identity,
    "R-codec (RIR-CODEC-01..07 ID-11/12)"=>fam_codec,
    "R-closedness classes (RIR-SCOPE-07..10)"=>fam_closedness,
    "R-admission registry (RIR-ID-07/08/09 EQ-05 AUTH-07)"=>fam_admission,
    "R-value and qualifications (RIR-VAL-01..05 QUAL-07/08)"=>fam_value,
    "R-respectfulness (RIR-EQ-07/08)"=>fam_respectfulness,
    "R-firewall (RIR-AUTH-01..06 ID-02/03)"=>fam_firewall,
    "R-design mutants (Part XXV)"=>fam_mutants,
    "R-positive cases (Part XXIV-130)"=>fam_positive,
]

# ---------------------------------------------------------------- replay (RIR-REPLAY)
const BATTERY=["constant","index-dependent","nested-family","compound-union","qualified-application"]
function battery_wires()
    fx=fixtures()
    Dict("constant"=>encode(fx.d_const),"index-dependent"=>encode(fx.d_dep),
        "nested-family"=>encode(fx.d_nested),"compound-union"=>encode(fx.d_union),
        "qualified-application"=>encode(fx.d_qual))
end
function replay_identity_lines(wires)
    for name in BATTERY
        println("3B1-R REPLAY IDENTITY ",name," ",bytes2hex(sha256(wires[name])))
    end
end

function main()
    pass=0; total=0; ok=true
    for (name,fn) in FAMILIES
        p,t,famok=run_family(name,fn); pass+=p; total+=t; ok &= famok
    end
    if ok
        println("CAMPAIGN3B1 R PROTOTYPE PASS $pass/$total")
    else
        println("CAMPAIGN3B1 R PROTOTYPE FAIL $pass/$total"); exit(1)
    end
    if isempty(ARGS); return
    elseif length(ARGS)==2 && ARGS[1]=="--write-replay"
        wires=battery_wires()
        io=IOBuffer(); TOML.print(io,Dict("order"=>BATTERY,
            "wire"=>Dict(n=>bytes2hex(wires[n]) for n in BATTERY));sorted=true)
        write(ARGS[2],take!(io))
        replay_identity_lines(wires)
    elseif length(ARGS)==2 && ARGS[1]=="--read-replay"
        # Fresh process: registry supplied out-of-band; wire bytes mint no authority (RIR-REPLAY-03).
        d=TOML.parsefile(ARGS[2]); reg=base_registry()
        order=Vector{String}(d["order"])
        order==BATTERY || error("replay battery order mismatch")
        wires=Dict{String,Vector{UInt8}}()
        for name in order
            bytes=hex2bytes(d["wire"][name])
            desc=decode_descriptor(bytes,SCHEMAS)
            admit(desc,reg) || error("replay admission failed: $name")
            re=encode(desc)
            re==bytes || error("replay byte mismatch: $name")   # RIR-CODEC-05 byte equality
            wires[name]=re
        end
        replay_identity_lines(wires)
    else
        error("usage: [--write-replay|--read-replay PATH]")
    end
end
end
if abspath(PROGRAM_FILE)==@__FILE__; Campaign3B1RIRPrototype.main() end
