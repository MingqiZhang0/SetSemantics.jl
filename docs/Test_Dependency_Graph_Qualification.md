# Test Dependency Graph Qualification

## Qualification identity

- Starting commit and sealed base: `38f6e69a55d0c83e6d3fc7d6d80392f9550f01a6` (`v0.2.0`).
- Branch: `codex/dependency-graph-test-governance`.
- Graph revision: `1`.
- Package version: `0.2.0`.
- The release tag is unchanged. This report records post-release test infrastructure.

The machine-readable source is [`dependency_graph.toml`](../test/governance/dependency_graph.toml).
The tables below list every edge, its contract, required lenses, evidence testsets,
and status. Evidence owners run in the focused A–I matrix or the full suite;
the standalone graph runner checks manifest integrity and the small dedicated
firewall testsets without repeatedly running the full research corpus.

## Phase nodes

| ID | Phase | Responsibility |
|---|---|---|
| `NODE-A` | A | Formal IR, kinds, terms/formulas, binders, substitution. |
| `NODE-B` | B | Scoped formation, exact qualification, setoid boundaries. |
| `NODE-C` | C | Closed natural-deduction kernel and exact certificate checking. |
| `NODE-D` | D | Theory/declaration admission, checked artifacts, provenance, portable bundles and replay. |
| `NODE-E` | E | Runtime interpretation, realization, observations, judgments, comparison. |
| `NODE-F` | F | Formal semantic set calculus and powerset/formation boundary. |
| `NODE-G` | G | Formal map/relation calculus, signatures, image/preimage and descent propositions. |
| `NODE-H` | H | Certified finite reasoning, proof/refutation artifacts and diagnostic traces. |
| `NODE-I` | I | Structured proof elaboration, session state and composed workflows. |

## Edge qualification tables

## Construction dependencies

| ID | Type | Producer | Consumer | Contract | Criticality | Required lenses | Evidence | Status |
|---|---|---|---|---|---|---|---|---|
| DEP-A-B-01 | construction | A (`NODE-A`) | B (`NODE-B`) | Scoped formation consumes formal IR kinds and binder identity without collapsing equal display names. | release | positive, negative, identity, nested, mutation | test/formal_ir.jl :: formal substitutions are capture-safe and kind-checked [positive]<br>test/hardening/phase_a.jl :: Phase A hardening: IR identity, kinds, and nesting [negative]<br>test/hardening/phase_a.jl :: Phase A hardening: IR identity, kinds, and nesting [identity]<br>test/formal_ir.jl :: formal formulas have sealed formation and canonical binders [nested]<br>test/hardening/mutation/mut_a_binder_kind.jl :: MUTATION KILLER A-BINDER-KIND [mutation] | QUALIFIED |
| DEP-A-C-01 | construction | A (`NODE-A`) | C (`NODE-C`) | Kernel targets and certificate nodes preserve the exact formal formula and term structure supplied by Phase A. | release | positive, negative, authority, mutation | test/proof_kernel.jl :: closed-world natural-deduction proof kernel [positive]<br>test/hardening/phase_c.jl :: Phase C hardening: natural-deduction rejection matrix [negative]<br>test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [authority]<br>test/hardening/mutation/mut_c_kernel_target.jl :: MUTATION KILLER C-KERNEL-TARGET [mutation] | QUALIFIED |
| DEP-B-C-01 | construction | B (`NODE-B`) | C (`NODE-C`) | Kernel rules validate bounded formation against the supplied exact formation context and reject missing or mismatched qualifications. | release | positive, negative, authority | test/phase_i_structured_proof_ux.jl :: kernel-faithful bounded formation prevalidation [positive]<br>test/formal_scoped.jl :: formal map application requires actual-domain qualification [negative]<br>test/hardening/mutation/mut_b_formation.jl :: MUTATION KILLER B-FORMATION-QUALIFICATION [authority] | QUALIFIED |
| DEP-A-D-01 | construction | A (`NODE-A`) | D (`NODE-D`) | Theory declarations and portable artifacts preserve the semantic identity of their formal statements independently of display labels. | release | positive, negative, identity, replay | test/phase_d_complete.jl :: Phase D mathematical admission, proofs, provenance, and replay [positive]<br>test/phase_d_complete.jl :: Phase D explicit IR and proof-node codec tags [negative]<br>test/phase_d_identity.jl :: Phase D trust and semantic identity foundations [identity]<br>test/phase_d_complete.jl :: Phase D proof portability and exact signature closure [replay] | QUALIFIED |
| DEP-C-D-01 | construction | C (`NODE-C`) | D (`NODE-D`) | Phase D creates checked proof artifacts and theorem admission only from exact kernel-accepted certificates. | release | positive, negative, authority, replay | test/phase_d_complete.jl :: Phase D mathematical admission, proofs, provenance, and replay [positive]<br>test/hardening/phase_d.jl :: Phase D hardening: exact identity, proof basis, and replay [negative]<br>test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [authority]<br>test/phase_d_complete.jl :: Phase D proof portability and exact signature closure [replay] | QUALIFIED |
| DEP-A-E-01 | construction | A (`NODE-A`) | E (`NODE-E`) | Runtime interpretation and observation consume exact formal nodes and preserve the declared kind and tree shape. | release | positive, negative, identity | test/phase_e_bridge.jl :: Phase E runtime term realization [positive]<br>test/phase_e_bridge.jl :: Phase E recursive exact formal tree [negative]<br>test/phase_e_bridge.jl :: Phase E exact formal signature sealing [identity] | QUALIFIED |
| DEP-D-E-01 | construction | D (`NODE-D`) | E (`NODE-E`) | A runtime interpretation is bound to the exact theory snapshot and declaration references it interprets. | release | positive, negative, identity, authority | test/phase_e_bridge.jl :: Phase E interpretation substrate [positive]<br>test/hardening/phase_e.jl :: Phase E exact theory scope and whole-tree provider prevalidation [negative]<br>test/phase_e_bridge.jl :: Phase E structural binding checks [identity]<br>test/phase_e_bridge.jl :: Phase E proof-promotion firewall [authority] | QUALIFIED |
| DEP-A-F-01 | construction | A (`NODE-A`) | F (`NODE-F`) | Set-calculus constructors preserve formal kinds, term identity, and binder-aware syntax from the core IR. | release | positive, negative, nested | test/phase_f_set_calculus.jl :: Phase F bounded formal set calculus [positive]<br>test/hardening/phase_f.jl :: Phase F semantic-constructor product formation matrix [negative]<br>test/formal_ir.jl :: formal substitutions are capture-safe and kind-checked [nested] | QUALIFIED |
| DEP-B-F-01 | construction | B (`NODE-B`) | F (`NODE-F`) | Phase F bounded set constructors use Phase B formation qualification and do not grant core formation status to semantic sets. | release | positive, negative, authority, nested, mutation | test/phase_f_set_calculus.jl :: Phase F bounded formal set calculus [positive]<br>test/hardening/phase_f.jl :: Phase F semantic-constructor product formation matrix [negative]<br>test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [authority]<br>test/hardening/phase_f.jl :: Phase F semantic-constructor product formation matrix [nested]<br>test/hardening/mutation/mut_f_product_formation.jl :: MUTATION KILLER F-PRODUCT-FORMATION [mutation]<br>test/governance/edge_contracts.jl :: FW-F-B-01 semantic sets cannot grant core formation [negative]<br>test/governance/edge_contracts.jl :: FW-F-B-01 semantic sets cannot grant core formation [authority]<br>test/governance/edge_contracts.jl :: FW-F-B-01 semantic sets cannot grant core formation [nested] | QUALIFIED |
| DEP-A-G-01 | construction | A (`NODE-A`) | G (`NODE-G`) | Map and relation calculus nodes preserve Phase A kinds, binder identity, and canonical formal syntax. | release | positive, negative, identity, nested | test/phase_g_relation_map_calculus.jl :: Phase G formal relation and map calculus [positive]<br>test/phase_g_relation_map_calculus.jl :: Phase G syntax identity, portability, traversal, and codec [negative]<br>test/hardening/final_integration.jl :: External audit compound substitution boundaries [identity]<br>test/hardening/final_integration.jl :: External audit compound substitution boundaries [nested] | QUALIFIED |
| DEP-B-G-01 | construction | B (`NODE-B`) | G (`NODE-G`) | Map and relation formulas require exact endpoint, actual-domain, and formation qualification from Phase B. | release | positive, negative, authority | test/phase_g_relation_map_calculus.jl :: map signatures, application, and properties [positive]<br>test/hardening/phase_g.jl :: Phase G heterogeneous map and relation scenario matrix [negative]<br>test/phase_g_relation_map_calculus.jl :: Kernel map-result formation and no subset promotion [authority] | QUALIFIED |
| DEP-F-G-01 | construction | F (`NODE-F`) | G (`NODE-G`) | Map/relation calculus consumes Phase F semantic set expressions while preserving their formation boundary and exact signatures. | release | positive, negative, identity, nested, mutation | test/phase_g_relation_map_calculus.jl :: Phase F map image, preimage, range, and fibers [positive]<br>test/hardening/phase_g.jl :: Phase G preimage-of-union kernel theorem coverage [negative]<br>test/phase_g_relation_map_calculus.jl :: map signatures, application, and properties [identity]<br>test/hardening/final_integration.jl :: External audit compound substitution boundaries [nested]<br>test/hardening/mutation/mut_g_substitution.jl :: MUTATION KILLER G-SURFACE-SUBSTITUTION [mutation] | QUALIFIED |
| DEP-B-H-01 | construction | B (`NODE-B`) | H (`NODE-H`) | Finite reasoning compiles bounded formulas only with formation checks validated against Phase B contexts. | release | positive, negative, authority | test/phase_h_finite_reasoning.jl :: Phase H certified finite reasoning [positive]<br>test/hardening/phase_h.jl :: Phase H wrapper dogfood and negative property evidence [negative]<br>test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [authority] | QUALIFIED |
| DEP-D-H-01 | construction | D (`NODE-D`) | H (`NODE-H`) | Finite reasoning receives exact theory snapshots and checked premise evidence from Phase D before generating authority-bearing certificates. | release | positive, negative, identity, authority | test/phase_h_finite_reasoning.jl :: Phase H certified finite reasoning [positive]<br>test/hardening/phase_h.jl :: Phase H wrapper dogfood and negative property evidence [negative]<br>test/phase_d_identity.jl :: Phase D trust and semantic identity foundations [identity]<br>test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [authority] | QUALIFIED |
| DEP-F-H-01 | construction | F (`NODE-F`) | H (`NODE-H`) | Finite compilation consumes Phase F bounded-set formulas and preserves exact quantifier and membership targets. | release | positive, negative, nested | test/phase_h_finite_reasoning.jl :: Phase H certified finite reasoning [positive]<br>test/hardening/phase_h.jl :: Phase H wrapper dogfood and negative property evidence [negative]<br>test/phase_h_finite_reasoning.jl :: Phase H certified finite reasoning [nested] | QUALIFIED |
| DEP-G-H-01 | construction | G (`NODE-G`) | H (`NODE-H`) | Finite reasoning wrappers compile map and relation propositions from Phase G without treating search diagnostics as proof authority. | release | positive, negative, authority | test/phase_h_finite_reasoning.jl :: Phase H certified finite reasoning [positive]<br>test/hardening/phase_h.jl :: Phase H wrapper dogfood and negative property evidence [negative]<br>test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [authority] | QUALIFIED |
| DEP-A-I-01 | construction | A (`NODE-A`) | I (`NODE-I`) | Structured proof goals and elaborated proof nodes retain exact formal syntax, binder identity, and canonical targets from Phase A. | release | positive, negative, identity, nested | test/phase_i_structured_proof_ux.jl :: Phase I structured proof UX [positive]<br>test/phase_i_structured_proof_ux.jl :: kernel-faithful bounded formation prevalidation [negative]<br>test/phase_i_structured_proof_ux.jl :: goal order, focus, and session ownership [identity]<br>test/hardening/phase_i.jl :: Phase I composed quantifier, application, and branch workflows [nested] | QUALIFIED |
| DEP-B-I-01 | construction | B (`NODE-B`) | I (`NODE-I`) | Structured proof operations prevalidate exact bounded formation and leave the session unchanged when validation fails. | release | positive, negative, transactional | test/phase_i_structured_proof_ux.jl :: bounded quantifiers and eigenvariable scope [positive]<br>test/phase_i_structured_proof_ux.jl :: kernel-faithful bounded formation prevalidation [negative]<br>test/hardening/phase_i.jl :: Phase I failed application recovery and nested Or/Exists elimination [transactional] | QUALIFIED |
| DEP-C-I-01 | construction | C (`NODE-C`) | I (`NODE-I`) | Phase I elaboration produces only certificates in the closed Phase C language and delegates acceptance to the exact-target kernel. | release | positive, negative, authority, transactional | test/phase_i_structured_proof_ux.jl :: conjunction, disjunction, application, and Bottom [positive]<br>test/proof_kernel.jl :: closed-world natural-deduction proof kernel [negative]<br>test/phase_i_structured_proof_ux.jl :: structured theorem identity and portable replay [authority]<br>test/hardening/phase_i.jl :: Phase I failed application recovery and nested Or/Exists elimination [transactional] | QUALIFIED |
| DEP-D-I-01 | construction | D (`NODE-D`) | I (`NODE-I`) | Structured proof sessions import only exact same-theory declarations and checked external proof artifacts. | release | positive, negative, identity, authority, transactional, replay | test/phase_i_structured_proof_ux.jl :: theorem and checked-artifact evidence [positive]<br>test/phase_i_structured_proof_ux.jl :: exact evidence and assumptions [negative]<br>test/phase_i_structured_proof_ux.jl :: structured theorem identity and portable replay [identity]<br>test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [authority]<br>test/hardening/phase_i.jl :: Phase I checked theorem reuse under nested assumptions [transactional]<br>test/phase_i_structured_proof_ux.jl :: public API research corpus and fresh replay [replay] | QUALIFIED |
| DEP-F-I-01 | construction | F (`NODE-F`) | I (`NODE-I`) | Structured proof goals consume Phase F bounded-set propositions with nested binders and exact membership targets preserved. | release | positive, negative, nested | test/phase_i_structured_proof_ux.jl :: bounded quantifiers and eigenvariable scope [positive]<br>test/phase_f_set_calculus.jl :: Phase F bounded formal set calculus [negative]<br>test/hardening/phase_i.jl :: Phase I composed quantifier, application, and branch workflows [nested] | QUALIFIED |
| DEP-G-I-01 | construction | G (`NODE-G`) | I (`NODE-I`) | Structured proof workflows consume exact map and relation formulas from Phase G, including compound substitution under binders. | release | positive, negative, nested, mutation | test/phase_i_structured_proof_ux.jl :: named have proofs and deep context lifting [positive]<br>test/phase_g_relation_map_calculus.jl :: map signatures, application, and properties [negative]<br>test/hardening/final_integration.jl :: External audit compound substitution boundaries [nested]<br>test/hardening/mutation/mut_g_substitution.jl :: MUTATION KILLER G-SURFACE-SUBSTITUTION [mutation] | QUALIFIED |
| DEP-H-I-01 | construction | H (`NODE-H`) | I (`NODE-I`) | Phase I imports only Phase H artifacts that have passed exact kernel checking; finite traces and decision metadata remain diagnostics. | release | positive, negative, identity, authority, replay | test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [positive]<br>test/phase_h_finite_reasoning.jl :: Phase H certified finite reasoning [negative]<br>test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [identity]<br>test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [authority]<br>test/phase_i_structured_proof_ux.jl :: public API research corpus and fresh replay [replay] | QUALIFIED |

## Authority flows

| ID | Type | Producer | Consumer | Contract | Criticality | Required lenses | Evidence | Status |
|---|---|---|---|---|---|---|---|---|
| AUTH-A-C-01 | authority | A (`NODE-A`) | C (`NODE-C`) | A formal formula becomes a kernel target only by exact structural checking against a closed certificate. | release | positive, negative, authority, mutation | test/proof_kernel.jl :: closed-world natural-deduction proof kernel [positive]<br>test/hardening/phase_c.jl :: Phase C hardening: natural-deduction rejection matrix [negative]<br>test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [authority]<br>test/hardening/mutation/mut_c_kernel_target.jl :: MUTATION KILLER C-KERNEL-TARGET [mutation] | QUALIFIED |
| AUTH-C-D-01 | authority | C (`NODE-C`) | D (`NODE-D`) | Only a kernel-accepted exact certificate can be wrapped as a CheckedProofArtifact for Phase D. | release | positive, negative, authority, replay | test/phase_d_complete.jl :: Phase D mathematical admission, proofs, provenance, and replay [positive]<br>test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [negative]<br>test/phase_d_identity.jl :: Phase D trust and semantic identity foundations [authority]<br>test/phase_d_complete.jl :: Phase D proof portability and exact signature closure [replay] | QUALIFIED |
| AUTH-D-D-01 | authority | D (`NODE-D`) | D (`NODE-D`) | Theorem admission records checked proof artifacts and their dependencies without upgrading definitions, assumptions, or statement targets into proofs. | release | positive, negative, authority, identity | test/phase_d_complete.jl :: Phase D mathematical admission, proofs, provenance, and replay [positive]<br>test/phase_d_complete.jl :: Phase D mathematical admission, proofs, provenance, and replay [negative]<br>test/phase_d_identity.jl :: Phase D trust and semantic identity foundations [authority]<br>test/phase_d_identity.jl :: Phase D trust and semantic identity foundations [identity] | QUALIFIED |
| AUTH-H-D-01 | authority | H (`NODE-H`) | D (`NODE-D`) | Phase H generated proof or refutation crosses into Phase D only as a certificate accepted by the kernel and wrapped as a checked artifact. | release | positive, negative, authority, replay | test/phase_h_finite_reasoning.jl :: Phase H certified finite reasoning [positive]<br>test/hardening/phase_h.jl :: Phase H wrapper dogfood and negative property evidence [negative]<br>test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [authority]<br>test/phase_h_finite_reasoning.jl :: Phase H certified finite reasoning [replay] | QUALIFIED |
| AUTH-D-I-01 | authority | D (`NODE-D`) | I (`NODE-I`) | A same-theory checked artifact can be used as an exact Phase I premise only after evidence identity and target checks succeed. | release | positive, negative, identity, authority, transactional, replay | test/phase_i_structured_proof_ux.jl :: theorem and checked-artifact evidence [positive]<br>test/phase_i_structured_proof_ux.jl :: exact evidence and assumptions [negative]<br>test/phase_i_structured_proof_ux.jl :: structured theorem identity and portable replay [identity]<br>test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [authority]<br>test/hardening/phase_i.jl :: Phase I failed application recovery and nested Or/Exists elimination [transactional]<br>test/phase_i_structured_proof_ux.jl :: public API research corpus and fresh replay [replay] | QUALIFIED |
| AUTH-H-I-01 | authority | H (`NODE-H`) | I (`NODE-I`) | Phase I accepts a Phase H finite proof or refutation only as an exact same-theory CheckedProofArtifact; the decision result and trace are not evidence. | release | positive, negative, identity, authority, replay | test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [positive]<br>test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [negative]<br>test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [identity]<br>test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [authority]<br>test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [replay] | QUALIFIED |
| AUTH-I-C-01 | authority | I (`NODE-I`) | C (`NODE-C`) | A Phase I elaborated proof is converted to a Phase C ProofCertificate and its authority comes from exact kernel acceptance. | release | positive, negative, authority, transactional | test/phase_i_structured_proof_ux.jl :: structured theorem identity and portable replay [positive]<br>test/proof_kernel.jl :: closed-world natural-deduction proof kernel [negative]<br>test/phase_i_structured_proof_ux.jl :: theorem and checked-artifact evidence [authority]<br>test/hardening/phase_i.jl :: Phase I failed application recovery and nested Or/Exists elimination [transactional] | QUALIFIED |
| AUTH-I-D-01 | authority | I (`NODE-I`) | D (`NODE-D`) | Finishing a Phase I proof yields a checked artifact and theorem only after exact Phase C kernel acceptance and Phase D admission. | release | positive, negative, authority, replay | test/phase_i_structured_proof_ux.jl :: structured theorem identity and portable replay [positive]<br>test/phase_i_structured_proof_ux.jl :: theorem and checked-artifact evidence [negative]<br>test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [authority]<br>test/phase_i_structured_proof_ux.jl :: public API research corpus and fresh replay [replay] | QUALIFIED |

## Forbidden flows / firewalls

| ID | Type | Producer | Consumer | Contract | Criticality | Required lenses | Evidence | Status |
|---|---|---|---|---|---|---|---|---|
| FW-F-B-01 | firewall | F (`NODE-F`) | B (`NODE-B`) | A semantic Phase F set, including direct, product-wrapped, or nested forms, must not become a core Phase B formation domain. | release | negative, authority, nested, mutation | test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [negative]<br>test/hardening/phase_f.jl :: Phase F semantic-constructor product formation matrix [authority]<br>test/hardening/phase_f.jl :: Phase F semantic-constructor product formation matrix [nested]<br>test/hardening/mutation/mut_f_product_formation.jl :: MUTATION KILLER F-PRODUCT-FORMATION [mutation] | QUALIFIED |
| FW-G-B-01 | firewall | G (`NODE-G`) | B (`NODE-B`) | A SetKind map-result term may remain a valid term but must not gain core formation-domain authority directly or through a product. | release | negative, authority, mutation | test/phase_g_relation_map_calculus.jl :: Kernel map-result formation and no subset promotion [negative]<br>test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [authority]<br>test/hardening/mutation/mut_f_map_result_domain.jl :: MUTATION KILLER F-SETKIND-MAP-RESULT [mutation]<br>test/governance/edge_contracts.jl :: FW-G-B-01 derived propositions do not promote formation [negative]<br>test/governance/edge_contracts.jl :: FW-G-B-01 derived propositions do not promote formation [authority] | QUALIFIED |
| FW-F-B-02 | firewall | F (`NODE-F`) | B (`NODE-B`) | A derived membership proposition remains an ordinary proposition and cannot silently add structural facts to a FormationContext. | release | negative, authority | test/phase_g_relation_map_calculus.jl :: Kernel map-result formation and no subset promotion [negative]<br>test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [authority] | QUALIFIED |
| FW-E-D-01 | firewall | E (`NODE-E`) | D (`NODE-D`) | RuntimeObservation, BridgeComparison, or other runtime diagnostics must not become CheckedProofArtifact evidence or theorem admission. | release | negative, authority, identity | test/phase_e_bridge.jl :: Phase E proof-promotion firewall [negative]<br>test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [authority]<br>test/phase_e_bridge.jl :: Phase E portability firewall and Phase D regression [identity] | QUALIFIED |
| FW-E-C-01 | firewall | E (`NODE-E`) | C (`NODE-C`) | A runtime Judgment or observation does not count as a proof certificate or kernel premise. | release | negative, authority | test/phase_e_bridge.jl :: Phase E formal judgments [negative]<br>test/phase_e_bridge.jl :: Phase E proof-promotion firewall [authority] | QUALIFIED |
| FW-H-D-01 | firewall | H (`NODE-H`) | D (`NODE-D`) | FiniteDecisionResult, FiniteDecisionTrace, witness paths, counterexample paths, and search-complete metadata are diagnostics, not checked proof evidence. | release | negative, authority, identity, replay | test/phase_h_finite_reasoning.jl :: Phase H certified finite reasoning [negative]<br>test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [authority]<br>test/hardening/phase_h.jl :: Phase H trace extraction is bound to the top-level target [identity]<br>test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [replay] | QUALIFIED |
| FW-H-D-02 | firewall | H (`NODE-H`) | D (`NODE-D`) | A complete finite search with unknown cases and no counterexample must not be converted automatically into a theorem or proof artifact. | release | negative, authority | test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [negative]<br>test/phase_h_finite_reasoning.jl :: Phase H certified finite reasoning [authority] | QUALIFIED |
| FW-G-D-01 | firewall | G (`NODE-G`) | D (`NODE-D`) | Constructing a Phase G theorem statement, including G-THM-04 through G-THM-06, does not establish proof status or theorem admission. | release | negative, authority, replay | test/hardening/phase_g.jl :: Phase G deterministic signature, calculus, and theorem-target hardening [negative]<br>test/hardening/phase_g.jl :: Phase G deterministic signature, calculus, and theorem-target hardening [authority]<br>test/phase_g_relation_map_calculus.jl :: Phase G syntax identity, portability, traversal, and codec [replay] | QUALIFIED |
| FW-D-I-01 | firewall | D (`NODE-D`) | I (`NODE-I`) | A valid artifact from a foreign TheorySnapshot cannot become local Phase I proof evidence solely because its formula or label matches. | release | negative, identity, authority, transactional | test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [negative]<br>test/phase_i_structured_proof_ux.jl :: structured theorem identity and portable replay [identity]<br>test/phase_i_structured_proof_ux.jl :: exact evidence and assumptions [authority]<br>test/hardening/phase_i.jl :: Phase I failed application recovery and nested Or/Exists elimination [transactional] | QUALIFIED |
| FW-I-I-01 | firewall | I (`NODE-I`) | I (`NODE-I`) | A local proof display name or summary from another session cannot transfer proof evidence identity into the receiving session. | release | negative, identity, authority, transactional | test/hardening/phase_i.jl :: Phase I deep context, branch isolation, and external artifact hardening [negative]<br>test/phase_i_structured_proof_ux.jl :: goal order, focus, and session ownership [identity]<br>test/phase_i_structured_proof_ux.jl :: exact evidence and assumptions [authority]<br>test/hardening/phase_i.jl :: Phase I failed application recovery and nested Or/Exists elimination [transactional] | QUALIFIED |
| FW-I-I-02 | firewall | I (`NODE-I`) | I (`NODE-I`) | A foreign StructuredGoal handle cannot focus, advance, or navigate a local session goal. | release | negative, identity, transactional | test/phase_i_structured_proof_ux.jl :: goal order, focus, and session ownership [negative]<br>test/hardening/phase_i.jl :: Phase I deep context, branch isolation, and external artifact hardening [identity]<br>test/hardening/phase_i.jl :: Phase I failed application recovery and nested Or/Exists elimination [transactional] | QUALIFIED |
| FW-D-D-01 | firewall | D (`NODE-D`) | D (`NODE-D`) | Decoded portable syntax does not become checked authority until the declared validation, kernel replay, and bundle checks succeed. | release | negative, authority, replay, mutation | test/phase_d_complete.jl :: Phase D explicit IR and proof-node codec tags [negative]<br>test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [authority]<br>test/phase_d_complete.jl :: Phase D proof portability and exact signature closure [replay]<br>test/hardening/mutation/mut_d_codec_tag.jl :: MUTATION KILLER D-UNKNOWN-CODEC-TAG [mutation] | QUALIFIED |

## Identity, replay, and state contracts

| ID | Type | Producer | Consumer | Contract | Criticality | Required lenses | Evidence | Status |
|---|---|---|---|---|---|---|---|---|
| REPLAY-D-D-01 | replay | D (`NODE-D`) | D (`NODE-D`) | Portable Phase D syntax and checked proof artifacts gain authority only after validation, replay, and canonical re-encoding. | release | positive, negative, authority, replay, mutation | test/phase_d_complete.jl :: Phase D proof portability and exact signature closure [positive]<br>test/phase_d_complete.jl :: Phase D explicit IR and proof-node codec tags [negative]<br>test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [authority]<br>test/phase_i_structured_proof_ux.jl :: public API research corpus and fresh replay [replay]<br>test/hardening/mutation/mut_d_codec_tag.jl :: MUTATION KILLER D-UNKNOWN-CODEC-TAG [mutation] | QUALIFIED |
| REPLAY-H-D-01 | replay | H (`NODE-H`) | D (`NODE-D`) | Finite proof and refutation artifacts remain exact kernel-checked authority after portable bundle replay; diagnostic traces do not serialize as proof authority. | release | positive, negative, authority, replay | test/phase_h_finite_reasoning.jl :: Phase H certified finite reasoning [positive]<br>test/hardening/phase_h.jl :: Phase H wrapper dogfood and negative property evidence [negative]<br>test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [authority]<br>test/phase_h_finite_reasoning.jl :: Phase H certified finite reasoning [replay] | QUALIFIED |
| REPLAY-I-D-01 | replay | I (`NODE-I`) | D (`NODE-D`) | A Phase I structured proof persists as a Phase D checked bundle that fresh replay revalidates and canonically re-encodes. | release | positive, negative, identity, replay | test/phase_i_structured_proof_ux.jl :: structured theorem identity and portable replay [positive]<br>test/phase_d_complete.jl :: Phase D explicit IR and proof-node codec tags [negative]<br>test/phase_i_structured_proof_ux.jl :: structured theorem identity and portable replay [identity]<br>test/phase_i_structured_proof_ux.jl :: public API research corpus and fresh replay [replay] | QUALIFIED |
| ID-A-B-01 | identity | A (`NODE-A`) | B (`NODE-B`) | Surface binder display names do not replace binder identity when lowering compound substitutions into scoped formation. | release | positive, negative, identity, nested | test/hardening/final_integration.jl :: External audit compound substitution boundaries [positive]<br>test/formal_ir.jl :: formal substitutions are capture-safe and kind-checked [negative]<br>test/hardening/final_integration.jl :: External audit compound substitution boundaries [identity]<br>test/hardening/final_integration.jl :: External audit compound substitution boundaries [nested] | QUALIFIED |
| ID-A-D-01 | identity | A (`NODE-A`) | D (`NODE-D`) | Foundation identity, formal semantic digests, and declaration references are stable semantic identities; display labels and equal-looking foreign declarations do not replace them. | release | positive, negative, identity | test/phase_d_identity.jl :: Phase D trust and semantic identity foundations [positive]<br>test/phase_d_identity.jl :: Phase D trust and semantic identity foundations [negative]<br>test/phase_d_identity.jl :: Phase D trust and semantic identity foundations [identity] | QUALIFIED |
| ID-D-E-01 | identity | D (`NODE-D`) | E (`NODE-E`) | Runtime interpretation bindings resolve against the exact TheorySnapshot and declaration identity, not a matching display label. | release | positive, negative, identity, authority | test/phase_e_bridge.jl :: Phase E interpretation substrate [positive]<br>test/hardening/phase_e.jl :: Phase E exact theory scope and whole-tree provider prevalidation [negative]<br>test/phase_e_bridge.jl :: Phase E structural binding checks [identity]<br>test/phase_e_bridge.jl :: Phase E portability firewall and Phase D regression [authority] | QUALIFIED |
| ID-D-I-01 | identity | D (`NODE-D`) | I (`NODE-I`) | An external theorem or checked artifact is reusable in a structured session only when its theory identity and exact target are valid for that session. | release | positive, negative, identity, transactional | test/phase_i_structured_proof_ux.jl :: theorem and checked-artifact evidence [positive]<br>test/hardening/constitutional.jl :: A-I cross-phase constitutional boundaries [negative]<br>test/phase_i_structured_proof_ux.jl :: structured theorem identity and portable replay [identity]<br>test/hardening/phase_i.jl :: Phase I checked theorem reuse under nested assumptions [transactional] | QUALIFIED |
| ID-I-I-01 | identity | I (`NODE-I`) | I (`NODE-I`) | A goal handle or local display name from another structured session cannot navigate, resolve, or authorize evidence in the receiving session. | release | positive, negative, identity, transactional | test/phase_i_structured_proof_ux.jl :: goal order, focus, and session ownership [positive]<br>test/hardening/phase_i.jl :: Phase I deep context, branch isolation, and external artifact hardening [negative]<br>test/phase_i_structured_proof_ux.jl :: goal order, focus, and session ownership [identity]<br>test/hardening/phase_i.jl :: Phase I failed application recovery and nested Or/Exists elimination [transactional] | QUALIFIED |
| STATE-I-I-01 | state | I (`NODE-I`) | I (`NODE-I`) | A rejected proof operation preserves goal identity, open goals, context, and proof tree whenever the public operation promises failure atomicity. | release | positive, negative, identity, transactional | test/hardening/phase_i.jl :: Phase I composed quantifier, application, and branch workflows [positive]<br>test/hardening/phase_i.jl :: Phase I failed application recovery and nested Or/Exists elimination [negative]<br>test/phase_i_structured_proof_ux.jl :: goal order, focus, and session ownership [identity]<br>test/hardening/phase_i.jl :: Phase I failed application recovery and nested Or/Exists elimination [transactional] | QUALIFIED |

## Required lens mapping

| Lens | Satisfied / declared |
|---|---:|
| Positive | 40 / 40 |
| Negative | 52 / 52 |
| Identity | 25 / 25 |
| Authority | 34 / 34 |
| Transactional | 11 / 11 |
| Replay | 15 / 15 |
| Nested | 11 / 11 |
| Mutation | 10 / 10 |

These denominators count required edge/lens declarations. They are not an
aggregate cross-phase coverage percentage.

## Workflow paths

| Workflow | Traversed path / boundary | Evidence | Status |
|---|---|---|---|
| `WF-I-RESEARCH-CORPUS` | A → B → F → G → I → C → D → portable replay; D theory/evidence also enters I. | `test/phase_i_structured_proof_ux.jl` — `public API research corpus and fresh replay` | QUALIFIED |
| `WF-H-FINITE-IMPORT` | D/F → H → I → C → D → portable replay, with H diagnostics kept outside the authority path. | `test/hardening/constitutional.jl` — `A-I cross-phase constitutional boundaries` | QUALIFIED |
| `WF-E-DIAGNOSTIC-FIREWALL` | A/D → E; observations and judgments remain diagnostics outside D/C proof authority. | `test/phase_e_bridge.jl` — `Phase E proof-promotion firewall` | QUALIFIED |
| `WF-G-STATEMENT-TARGETS` | F/B → G statement targets; G-THM-04/05/06 proof work is deferred. | `test/hardening/phase_g.jl` — `Phase G deterministic signature, calculus, and theorem-target hardening` | DEFERRED |

Workflow witnesses supplement edge tests; they do not replace them.

## Existing evidence mapped

- `test/hardening/constitutional.jl`: the preserved A–I boundary suite maps formation, runtime/proof, finite diagnostic, no-counterexample, replay, and H-to-I authority checks.
- `test/hardening/final_integration.jl`: compound map, pair, and family substitution under nested binders; this owner is included by `test/hardening/phase_g.jl` and ran in focused G and full qualification.
- `test/phase_d_complete.jl`, `test/phase_e_bridge.jl`, `test/phase_f_set_calculus.jl`, `test/phase_g_relation_map_calculus.jl`, `test/phase_h_finite_reasoning.jl`, `test/phase_i_structured_proof_ux.jl`, and `test/hardening/phase_*.jl`: mapped by exact named testset and required lens in the manifest.
- `examples/phase_i_research_corpus.jl`: path-level research workflow witness only; edge evidence remains independently mapped.

## New governance tests

- `test/governance/dependency_graph.jl`: manifest, stable node/edge IDs, lens mapping, construction acyclicity, TOML debt ledger, and adversarial manifest-drift tests.
- `test/governance/edge_contracts.jl`: direct semantic-set and derived-proposition formation firewalls (2 testsets, 11 assertions).
- All four governance testsets add 29 assertions to the full suite.
- The suite is included by `test/runtests.jl`; the standalone entry point is `test/governance/runtests.jl`, invoked by `scripts/hardening/run_dependency_graph.ps1`.
- `scripts/hardening/render_dependency_graph_tables.jl` renders the manifest-backed edge tables used above.

## Previously discovered findings mapped

| Finding | Mapped graph contracts | Governance status |
|---|---|---|
| `FG-FORM-01` | `DEP-B-F-01`, `FW-F-B-01`, `FW-G-B-01` | Previously fixed; recursive product and SetKind map-result firewalls retained. |
| `G-COMP-01` | `DEP-A-G-01`, `DEP-B-G-01`, `DEP-F-G-01`, `ID-A-B-01` | Historical bare-variable repair was incomplete; compound regression is retained and mapped. |
| `H-TRACE-01` | `AUTH-H-D-01`, `FW-H-D-01` | Previously fixed; top-level target binding and diagnostic separation retained. |
| `EXT-BIND-01` | `DEP-A-G-01`, `DEP-B-G-01`, `DEP-F-G-01`, `DEP-G-I-01`, `ID-A-B-01` | Previously fixed; compound map, pair, family, and de Bruijn expectations mapped. |
| `EXT-MUT-01` | Mutation-sensitive A/B/C/D/F/G/H edges listed in the manifest | Previously fixed; pristine controls, verified source path, assertion-only kills, and `Error During Test` rejection retained. |

## Mutation mapping

| Mutation | Owner testset | Graph edge(s) |
|---|---|---|
| A binder kind | `MUTATION KILLER A-BINDER-KIND` | `DEP-A-B-01` |
| B formation qualification | `MUTATION KILLER B-FORMATION-QUALIFICATION` | `DEP-B-C-01`, `DEP-B-F-01` |
| C exact kernel target | `MUTATION KILLER C-KERNEL-TARGET` | `DEP-A-C-01`, `AUTH-A-C-01` |
| D unknown codec tag | `MUTATION KILLER D-UNKNOWN-CODEC-TAG` | `REPLAY-D-D-01`, `FW-D-D-01` |
| F product formation | `MUTATION KILLER F-PRODUCT-FORMATION` | `DEP-B-F-01`, `FW-F-B-01` |
| F SetKind map result | `MUTATION KILLER F-SETKIND-MAP-RESULT` | `FW-G-B-01` |
| G surface substitution | `MUTATION KILLER G-SURFACE-SUBSTITUTION` | `DEP-F-G-01`, `DEP-G-I-01` |
| G compound lowering | `External audit compound substitution boundaries` | `ID-A-B-01`, `DEP-F-G-01`, `DEP-G-I-01` |
| H trace target | `MUTATION KILLER H-TRACE-TARGET` | `AUTH-H-D-01`, `FW-H-D-01` |

No new mutation was added; the existing nine are now tied to stable graph IDs.

## Theorem status and proof honesty

| Targets | Recorded status |
|---|---|
| G-THM-01 through G-THM-03 | Kernel checked. |
| G-THM-04 through G-THM-06 | Statement targets only; proof library work deferred. |

`FW-G-D-01` and `WF-G-STATEMENT-TARGETS` preserve this distinction. Statement
construction is not included in an authority path.

## Graph completeness review

1. Direct construction prerequisites for A–I are represented, and the construction subgraph is acyclic: PASS.
2. Authority-producing outputs and their Phase C/D/I consumers are represented: PASS.
3. All audited forbidden flows are explicit firewall edges: PASS.
4. Foreign theory, declaration, binder, and session ownership boundaries are represented: PASS.
5. Portable authority paths include replay qualification: PASS.
6. Stateful Phase I rejection paths include failure-atomicity owners: PASS.
7. `FG-FORM-01`, `G-COMP-01`, `H-TRACE-01`, `EXT-BIND-01`, and `EXT-MUT-01` map to graph contracts: PASS.
8. The Phase I research corpus and external compound-substitution regression have explicit path/edge evidence rather than accidental phase-local coverage: PASS.

## Uncovered and deferred boundaries

- Explicit derived-membership-to-formation transport remains deferred; `FW-F-B-02` qualifies that no implicit promotion occurs.
- G-THM-04/05/06 proof-library work remains deferred; exact statement-target coverage is not reported as proof coverage.
- Real-paper validation and new mathematical implementations are intentionally absent from this v0.2.0 governance pass.
- No new semantic source defect was discovered by the governance tests.

## Validation results

| Gate | Result |
|---|---|
| Standalone dependency graph runner | PASS — 9/9 nodes; 23/23 construction, 8/8 authority, 12/12 firewall, 5/5 identity, 3/3 replay, 1/1 state edges; no release-critical unqualified edge. |
| Focused A–I matrix | PASS — A 131, B 289, C 65, D 1,326, E 600, F 1,509, G 1,986, H 186, I 655. |
| Property/fuzz | PASS — 451/451. |
| Constitutional | PASS — 40/40. |
| Mutation campaign | PASS — 9/9 killed by named owner assertions; pristine controls and disposable-source checks passed. |
| Direct full `test/runtests.jl` | PASS — 94 testsets, 7,599 assertions; all summaries completed without failures. |
| Fresh-depot instantiate | PASS — completed from a new local depot. |
| Fresh-depot precompile | PASS — SetSemantics precompiled successfully. |
| Fresh-depot `Pkg.test` | PASS — package tests completed from the fresh depot. Julia reported the registry was unreachable in the restricted network; the package test stages still passed. |
| Recursive ambiguity detection | PASS — 0 ambiguities; included in full suite. |
| Inference/dispatch checks | PASS — 16/16; included in full suite. |
| Debt ledger TOML parse | PASS — 24 entries; graph manifest parsed in governance tests. |
| `git diff --check` | PASS. |

## Release and workspace checks

- `git diff v0.2.0 -- src`: empty.
- `Project.toml` version: `0.2.0`; `v0.2.0` tag object: unchanged.
- The test-only TOML standard-library extra was declared for manifest parsing; no production dependency or source was changed.
- Untracked research note `SetSemantics_v0.2_Research_Design.md` SHA256 remained `61B63D4A9F918CDF6804915A135F00CC9EA6680E79F875DBA85C463AC42B1D41`.
- Remote actions: none.

## Recommendations

Use the graph IDs to select the first boundary to inspect when a later composed
proof workflow fails. A v0.3 paper case should name its graph nodes, traversed
edges, authority path, imported assumptions, checked targets, deferred steps,
and replay boundary before its mathematical workflow is qualified.
