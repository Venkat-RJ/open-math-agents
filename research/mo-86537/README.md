# A matrix closure and polynomial feasibility

Venkateshwar Reddy Jambula (@Venkat-RJ), with Codex assistance, November 30, 2026.

In 2012 Xandi Tuni asked how to compute a basis of the closure of a matrix subspace over a field K, given a basis of the subspace. The question singles out the rationals and the p-adic fields. [Original question](https://mathoverflow.net/questions/86537)

## Computing a basis with a polynomial feasibility oracle

Write the matrices in the given subspace W as n by m matrices. The target has n rows and t columns. Every homomorphism of these left matrix modules has the form M ↦ MY for some m by t matrix Y. This follows by applying the matrix units to each column of the output. The zero-row case is immediate.

For every Y and every linear functional L on n by t matrices, form the functional d(M) = L(MY). Keep d if it vanishes on every member of the input basis. Then the closure is the common kernel of the retained functionals. Indeed, if PY lies outside WY, a linear functional on the target vanishes on WY and is nonzero on PY. The converse follows by applying L to the image-containment equality.

This gives a terminating procedure over an effectively enumerable field with an oracle for polynomial feasibility over that field.

1. Begin with an empty list of retained functionals.
2. Ask if some retained d lies outside the span of the list. Its entries are bilinear in the coefficients of Y and L. The tests on the input basis are polynomial equalities. Independence from the list means that at least one of finitely many enlarged minors is nonzero. A nonzero test b ≠ 0 can be expressed by introducing a variable u with bu = 1.
3. If a witness exists, enumerate coefficient tuples until a witness is found and append the functional. Each addition raises the span dimension by one, so there are at most nm additions.
4. When the answer is negative, use Gaussian elimination on the retained coefficient rows to produce a basis of their common kernel. The retained matrices Y also form a finite list of module homomorphisms cutting out the desired closure.

This procedure works as well with a witness-producing oracle in place of enumeration. It reduces computing the entire basis to polynomial feasibility for every pair of source and target dimensions. Over a computably presented algebraically closed field the necessary feasibility tests are decidable by Gröbner bases. For rational coefficients over a fixed p-adic field, one can test feasibility using its decidable theory and enumerate witnesses in the effectively presented algebraic p-adic numbers, an elementary subfield. Inputs involving arbitrary p-adic constants require a specified exact representation and corresponding operations. [Macintyre](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/on-definable-subsets-of-padic-fields/8B81EC00B660AF0E808D271E1BEB8E85)

## A one-column closure test encodes any polynomial root

Conversely, enter a polynomial as a finite arithmetic expression in field constants, variables, addition and multiplication. Give each distinct subexpression t a coordinate zₜ. Add a pivot coordinate zₒ. At zₒ = 1, require a quadratic equation at each arithmetic gate. For example, the multiplication c = ab becomes zₒz꜀ = zₐzᵦ. Impose zₒzᵣ = 0 for the root r. Every assignment evaluating the expression to zero extends to a solution by assigning the value of each subexpression. Induction on the expression proves the converse. Every multivariate polynomial admits such an expression.

Write these equations as zᵀQᵣz = 0. Construct W as the span of the coefficient matrices Qᵣ and the skew matrices Eᵢₒ − Eₒᵢ for every i. Test whether P = Eₒₒ belongs to the closure, using maps into one column. If z solves the equations with zₒ = 1, the functional M ↦ zᵀMz vanishes on W but takes value 1 on P. Thus P lies outside the closure.

Conversely, if P lies outside the closure, there are vectors x,y for which xᵀBy = 0 for all B in W and xₒyₒ ≠ 0. The skew generators give xᵢyₒ = xₒyᵢ for every i, hence x is a nonzero scalar multiple of y. Taking z = y/yₒ yields zₒ = 1 and zᵀQᵣz = 0. This proof also works in characteristic two.

Consequently, a basis algorithm over the rationals would decide the rational root problem for every integer polynomial. Applying the November 2026 preprint of Bhargava and Burungale, which gives a Diophantine definition of the integers in the rationals, rules out such a basis algorithm. Its number-theoretic result is an external input. The matrix reduction itself holds over every field and uses no undecidability assumption. [Bhargava and Burungale, version 2](https://arxiv.org/abs/2611.16130v2)

## Prior work and verification

The finite-dimensional operator-theory description of k-reflexive hulls via annihilators and rank-bounded functionals is classical. Rank-one encoding of multiplication constraints has also appeared in a more general arithmetic construction by Tenenboim. We use direct proofs to combine these ideas for the matrix-module closure in this question. [Kraus and Larson](https://jot.theta.ro/jot/archive/1985-013-002/1985-013-002-003.pdf) · [Tenenboim, 2026](https://doi.org/10.2139/ssrn.7249658)

The Lean development proves the general matrix-module and duality results, the finite spanning test, and the explicit polynomial-expression encoding. The oracle algorithm, the computability corollary and the p-adic decision procedure are explained above in ordinary mathematics.

Pinned Lean 4.33.1 reported only propext, Classical.choice and Quot.sound for each of seven audited theorems. [Standalone proof](Standalone.lean)
