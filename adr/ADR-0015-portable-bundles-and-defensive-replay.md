# ADR-0015: Portable bundles and defensive replay

Status: accepted for Phase D.

The portable format is explicit tagged binary with a fixed magic header and version 1. All integers are unsigned 32-bit big-endian, strings are length-prefixed UTF-8, and every portable formal IR and proof node has a fixed tag. Theory history, proof nodes, premises, obligation tuples, and schema parameters retain their semantic order. Unknown versions and tags fail closed. No Julia `Serialization`, `eval`, runtime callback, module loading, network request, or provider protocol is used.

The parser creates untrusted syntax and primitive claims. `replay_bundle` reconstructs a fresh root theory, then rebuilds each declaration through the package admission builders. It regenerates obligation formulas, resolves exact ancestry dependencies, reruns every proof in the closed kernel, and compares claimed declaration, proof, admission, entry, and theory digests to recomputed values. A final byte-for-byte re-encoding check rejects noncanonical encodings. The `TheoryBundle` constructor validates a supplied in-memory snapshot.

Replay also reruns the Phase D proof portability and exact-signature validators. For obligations, replay derives the permitted provisional declaration from the reconstructed candidate and its generated target. For schemas, replay supplies the declaration's explicit parameters to the checked schema proof constructor. A proof rejected by either validator cannot enter a replayed snapshot.

`ReplayLimits` bounds bytes, strings, nesting, syntax nodes, proof nodes, declarations, and collection lengths before decoding. The default declaration cap is finite. A fresh-process test runs replay with an isolated writable Julia depot. The trusted computing base consists of canonical formal IR constructors and validators, the closed kernel, recursive proof portability and signature-closure validators, package admission builders and obligation generators, canonical encoders, the defensive parser, and the replay verifier. Runtime membership and map providers, search, tactics, user callbacks, and mutable global caches are outside this trusted base.

The declaration digest remains a domain-separated derivative of the intrinsic semantic ID. The ID derives from foundation, category, semantic key, intrinsic content, and true dependency references. Admission digests independently bind parent theory and evidence. Theory snapshot digests bind exact ordered history. Claimed hashes in portable bytes grant no authority until recomputed and compared.
