# ADR-0013: Mathematical declaration admission

Status: accepted for Phase D.

Primitive `SetDeclaration`, `MapDeclaration`, and `RelationDeclaration` values have intrinsic identities independent of the theory in which they are admitted. Set identity includes its element kind. Map and relation identities include exact admitted endpoint references and kinds. The formal symbol is constructed after the intrinsic ID, avoiding self-referential hashing.

Every set requires explicit reflexivity, symmetry, and transitivity evidence. Every map requires explicit actual-domain inclusion and respectfulness evidence. Every relation requires explicit respectfulness evidence. The package generates the required formulas and stable labels. Evidence supplied in the canonical order must match the candidate, formula, foundation, and exact parent theory. Missing evidence never becomes an implicit assumption. A total map still requires inclusion evidence.

`AssumedObligation` records a formal assumption, not a runtime `Judgment`. `ProvenObligation` contains a `CheckedProofArtifact` checked by the closed natural-deduction kernel in the exact admission parent. Admission evidence belongs to `AdmissionArtifact` and `TheoryEntry`; it does not alter the declaration reference. An `AdmissionAssumptionRef` identifies a specific assumption in a specific theory entry for later explicit proof premises.

Map and relation endpoints must already be admitted primitive sets in the parent ancestry. Generic `Definition` remains `ObjectKind` only, so it cannot bypass mathematical obligations. Raw formal set, map, and relation syntax remains syntax until admitted through these builders.

The closed kernel has no equality-reflexivity rule. A proof of a self-referential setoid or respectfulness obligation must therefore derive it from explicit premises. Phase D tests use a visibly inconsistent branch with an explicit bottom axiom and false elimination to exercise proven admission for each declaration category. Provenance and `KnownInconsistent` expose this route. This test demonstrates the evidence distinction without claiming a nontrivial law from no assumptions.
