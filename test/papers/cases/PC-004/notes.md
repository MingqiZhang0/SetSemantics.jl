# PC-004 — Preimage Preserves Binary Intersection (Paulson 1993)

## Source
- **Author**: Lawrence C. Paulson
- **Title**: *Set Theory for Verification: I. From Foundations to Functions*
- **Venue**: *Journal of Automated Reasoning* 11(3), 353–389 (1993)
- **Identifiers**: DOI `10.1007/BF00881873`, `arXiv:cs/9311103`
- **Section**: Section 7.5 in `arXiv:cs/9311103` (Functions and Relations: image and inverse image `vimage` definitions; corrected from Campaign 4's "Section 4")

## Mathematical Goal (C5-0 Source-Fidelity Clarification)
For a total function $f : X \to Y$ and pre-declared sets $A, B, C$ with $C = A \cap B$ given by an explicit defining axiom over $Y$, prove:
1. **Lemma (Bounded Preimage Membership Monotonicity)**: $(\forall y \in Y,\, y \in A \to y \in B) \to (\forall x \in X,\, f(x) \in A \to f(x) \in B)$.
2. **Theorem (Bounded Preimage Membership Equivalence)**: $\forall x \in X,\, f(x) \in C \leftrightarrow (f(x) \in A \land f(x) \in B)$.
3. **Tier 2 Dependency Chain**: Reuse the admitted monotonicity lemma together with $C \subseteq A$ over $Y$ to derive $\forall x \in X,\, f(x) \in C \to f(x) \in A$.

## Source Fidelity & Architecture Notes (C5-0)
- **Role**: `SOURCE_IMPLICIT_RECONSTRUCTION` — an independent mathematical corollary and dependency chain supported by Paulson's Section 7.5 definitions, not a verbatim theorem from the paper.
- **Scope Distinction**: This case proves **(A) bounded preimage membership predicate equivalence** for a total function. It does **not** construct **(B) two actual preimage sets** or prove **(C) global extensional set equality** $f^{-1}(A \cap B) = f^{-1}(A) \cap f^{-1}(B)$.
- **Why Total-Function Hypothesis Matters**: For an arbitrary multi-valued relation $r$, inverse image does *not* preserve binary intersection. Counterexample: $r = \{(x, a), (x, b)\}$, $A = \{a\}$, $B = \{b\}$ gives $r^{-1}(A \cap B) = \emptyset$ whereas $r^{-1}(A) \cap r^{-1}(B) = \{x\}$. Thus the total-function assumption on $f : X \to Y$ is mathematically essential.
- Zero production code changes required; all proof certificates live in the PaperCase layer and are `KernelChecked` with fresh-process replay.
