# ADR-0018: Formal relation and map calculus with a descent boundary

## Status

Accepted for Phase G; externally sealed before the v0.2 hardening baseline
`bc46a49`.

## Decision

Phase G adds first-class syntax for identity and composite maps, identity,
converse and composite relations, relation restrictions, and map graphs. These
nodes carry explicit signatures and elaborate into existing `FormalTerm` and
`FormalFormula` nodes. They add no map or relation inference rules to the
natural-deduction kernel.

A formal map keeps three set terms in its signature: its ambient `source`, its
actual application `domain`, and its `target`. Map applications and the
injectivity, surjectivity, bijectivity, respectfulness, image, preimage, range,
fiber, and graph operations use the actual application domain. The source
remains part of the complete signature and participates in declaration
identity. This distinction matters for partial maps: `f ∘ Id_D` may elaborate
to the same pointwise applications as `f` when `D` is `domain(f)`, while its
ambient source signature is `D`. Full-signature extensional equivalence
therefore does not identify those expressions unless the source signatures
also match.

Map composition `g ∘ f` is accepted only when `target(f)` and the actual
`domain(g)` are the exact same formation term and their element kinds agree.
Relation composition has the corresponding exact middle-endpoint requirement.
The calculus does not use subset inclusion to transport formation. Thus a map
whose ambient source contains `target(f)` is not composable with `f` unless its
actual application domain is exactly that target.

Phase G implements strict formal composition only when the first map's target
equals the second map's actual formation domain. General partial-map
composition would require a newly formed semantic composition domain and
therefore remains deferred pending an honest formation-domain/coercion
mechanism.

Map extensional equivalence compares the full source, actual domain, target,
argument kind, and result kind before constructing bounded pointwise target
equality. Map respectfulness and injective, surjective, bijective, and domain
inclusion properties are explicit formulas. Constructing a map expression or
property formula never proves that property. A bijectivity formula does not
construct an inverse map.

Atomic formal map sources, actual domains, targets, and relation endpoints are
restricted to Phase F core formation domains. Phase F semantic subsets remain
semantic sets and cannot be used as raw atomic map or relation contexts.
Product formation is recursive: both factors must be core domains, so a
semantic subset cannot be hidden in a product. A SetKind `MapApplicationTerm`
remains a valid term qualified in its declared target, but its result kind does
not make it a core formation domain or authorize product-factor use.
`map_action_equivalence_formula` is a separate derived proposition: it requires
the same actual domain, target, and kinds, and states pointwise agreement while
allowing different ambient sources. It does not change either map's structural
identity or declaration dependencies. Consequently, the right identity law
for a partial map is action equivalence; the left identity law remains full
map extensional equivalence. For a total map, both unit laws use full map
extensional equivalence.

Image, preimage, range, and fibers reuse the Phase-F bounded set constructors.
Images are comprehensions over the target; preimages are comprehensions over
the actual map domain; fibers are preimages of qualified singletons. Phase-F
membership is semantic and is never promoted to a core formation fact.
Consequently, first-class map restriction to a Phase-F subset is deferred: a
restricted application's guard would not establish the formation evidence
required by the existing map-application IR.

Relation restriction adds semantic membership guards for its left and right
subsets but retains the original relation endpoint formation domains and
element kinds. It does not treat either semantic subset as an equality or
formation context. Relation identity, converse, composition, extensionality,
reflexivity, symmetry, transitivity, antisymmetry, equivalence, right
uniqueness, left totality, domain, and range are represented with existing
formula and Phase-F set syntax.

`map_graph_relation(f)` uses exactly `domain(f)` and `target(f)` as endpoints;
its truth formula is contextual target equality between the right argument and
`f(left)`. A map's behavior in a runtime interpretation is not formal evidence
of graph properties or map respectfulness.

Map respectfulness with respect to explicit endpoint relations is a formula.
`quotient_descent_requirements_formula` conjoins equivalence requirements for
the relations with that respectfulness formula. It is a criterion only. No
quotient object, quotient formation domain, quotient map, or automatic descent
certification is introduced.

The complete descent criterion can be KernelChecked from explicit setoid and
respectfulness premises. Such a theorem is assumption-dependent when those
premises are admissions; it remains an ordinary checked theorem and creates no
quotient map.

## Deferred canonical maps

`InclusionMap` is deferred pending explicit certified formation transport.
`FirstProjection` and `SecondProjection` are deferred pending generic
`ProductSet` elimination terms for arbitrary product elements. `ProductMap` is
deferred because it depends on those projections and generic product
elimination. No syntax is added that only handles a syntactically constructed
`PairTerm`.

The existing `ProvenObligation` artifact remains tied to the fixed obligations
generated for a set, map, or relation declaration. A descent formula over an
arbitrary map/relation triple is instead admitted as an ordinary checked
theorem with that exact statement. Phase G does not add a new candidate or
obligation-label system solely to wrap descent theorems in
`ProvenObligation`.

New nodes have stable semantic digest tags and append portable codec tags 31
through 37 without changing portable format version 1. Decoding calls the
public invariant-checking constructors. Semantic identity is structural and
does not reduce compositions, graphs, or restrictions to their elaborated
formula. Children participate in dependency discovery, binder operations,
kernel work accounting, exact Phase-D signature checks, and Phase-E recursive
validation. Runtime realization and observation remain unsupported for these
new map/relation expressions; replay never invokes runtime providers.

## Proof corpus and boundaries

The Phase-G tests build ordinary checked certificates from existing
intuitionistic proof nodes for map unit and associativity laws, converse
involution, identity-relation and declared-relation identity, complete
identity-map descent, composition of injective maps, composition of
relation-respectful maps, and preimage composition and intersection
preservation. These examples test that the existing kernel can reason over
the new syntax; they do not add inference rules, declaration schemas for
higher-kinded maps, or automatic proof search.

General category theory, inverse maps, semantic map restriction, quotient
formation, proof tactics, and finite search remain deferred. The original
research design document remains a roadmap; this ADR records the implemented
Phase G boundary.

Phase F's constructors and formation boundary remain unchanged.
