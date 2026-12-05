# PC-004 — Preimage Preserves Binary Intersection (Paulson 1993)

## Source
- **Author**: Lawrence C. Paulson
- **Title**: *Set Theory for Verification: I. From Foundations to Functions*
- **Venue**: *Journal of Automated Reasoning* 11(3), 353–389 (1993)
- **Identifiers**: DOI `10.1007/BF00881873`, `arXiv:cs/9311103`
- **Section**: Section 4 (Functions and Relations: Inverse Image `vimage` and Intersection)

## Mathematical Goal
For a total function $f : X \to Y$ and subsets $A, B \subseteq Y$, prove:
1. **Lemma (Monotonicity)**: $(\forall y \in Y,\, y \in A \to y \in B) \to (\forall x \in X,\, f(x) \in A \to f(x) \in B)$.
2. **Theorem (Preimage of Intersection)**: $\forall x \in X,\, f(x) \in (A \cap B) \leftrightarrow (f(x) \in A \land f(x) \in B)$.
3. **Tier 2 Proof Chain**: Reuse the admitted monotonicity lemma together with $A \cap B \subseteq A$ to derive $\forall x \in X,\, f(x) \in (A \cap B) \to f(x) \in A$.

## Source Fidelity & Architecture Notes
- Zero production code changes required; all proof certificates live in the PaperCase layer.
- Uses standard intuitionistic natural deduction kernel (`KernelChecked`), `TheoryBundle`, and fresh-process replay (`verify_replay`).
- Preimage membership $x \in f^{-1}(S)$ is expressed faithfully as $f(x) \in S$ for $x \in X$ via `MapApplicationTerm` + `MembershipFormula`.
