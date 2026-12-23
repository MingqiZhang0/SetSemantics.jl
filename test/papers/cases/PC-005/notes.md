# PC-005 — Equivalence-Class Representative Independence & Uniqueness of Quotient Descent (Paulson 2006)

## Source
- **Author**: Lawrence C. Paulson
- **Title**: *Defining Functions on Equivalence Classes*
- **Venue**: *ACM Transactions on Computational Logic* (TOCL) 7(4), 658–675 (2006)
- **Identifiers**: DOI `10.1145/1183278.1183280`, `arXiv:1907.07591`
- **Section**: Sections 2–3 (Equivalence Relations, Congruent Functions, and Quotient Descent)

## Mathematical Goal
1. **Representative Independence**: For an equivalence relation $R$ on $A$,
   $$\forall x, y \in A,\; R(x,y) \to (\forall z \in A,\; R(z,x) \leftrightarrow R(z,y)).$$
2. **Uniqueness of Quotient Descent**: Given a surjective projection $\pi : A \to Q$ and two maps $g_1, g_2 : Q \to B$ both factoring $f : A \to B$ ($\forall x \in A,\; g_1(\pi(x)) =_B f(x)$ and $g_2(\pi(x)) =_B f(x)$),
   $$\forall q \in Q,\; g_1(q) =_B g_2(q).$$

## Honest Architectural Boundary (C5-0 Source-Fidelity Clarification)
Paulson (2006) Section 3 states `eq_equiv_class_iff`: $[x]_R = [y]_R \iff x R y$. This case cleanly separates seven distinct mathematical layers:
1. **Equivalence-class membership consistency** ($x R y \Rightarrow \forall z \in A, z R x \iff z R y$): **PROVED (`KernelChecked`)**.
2. **Converse membership-to-relation** ($\forall z \in A, z R x \iff z R y$ implies $x R y$ via $x R x$): directly expressible in SetSemantics core without quotient construction.
3. **Equivalence-class extensional equality** ($[x]_R = [y]_R$): requires constructed equivalence-class sets + extensionality.
4. **Quotient set existence** ($A/R$): deferred to SetTheory (`GAP-PC005-001`).
5. **Canonical quotient projection** ($\pi : A \to A/R$): deferred to SetTheory (`GAP-PC005-001`).
6. **Induced map existence**: deferred to SetTheory (`GAP-PC005-001`).
7. **Conditional pointwise uniqueness of induced map** (given pre-declared $Q$ and surjective $\pi$): **PROVED (`KernelChecked`, `SOURCE_IMPLICIT_RECONSTRUCTION`)** — this does not claim the full universal property of quotients is implemented.
- Both proved theorems are **KernelChecked** and **fresh-process replayed** using existing SetSemantics production code (zero core modifications).
