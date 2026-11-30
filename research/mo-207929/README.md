# A lower bound for sparsifying arithmetic progressions

Jop asked how many common differences a set must sample to approximate the number of three-term arithmetic progressions in every subset of a finite abelian group. Counts include the zero difference when available. Each count is divided by the size of the test set and the number of permitted differences. [Original question](https://mathoverflow.net/questions/207929)

Let a finite abelian group G have a quotient V of dimension n over the field with three elements, and write N = 3ⁿ. Suppose D approximates the full count within ε for every nonempty test set. When

$$\varepsilon < \frac19-\frac{2}{3N},$$

the image of D meets at least **n(n+1)/2 distinct nonzero one-dimensional subspaces** of V. Differences that project to opposite signs count only once. For n ≥ 3 one may take the fixed error ε = 1/16. In G = V this gives a quadratic lower bound in log |G|. For example, rank 10 requires 55 distinct directions, and rank 100 requires 5,050.

## Proof

Homogeneous quadratic forms in n coordinates have n(n+1)/2 coefficients. If fewer projective directions occur, the linear equations asking a quadratic form to vanish on them admit a nonzero solution Q. A nonzero coefficient form defines a nonzero function on V. Evaluating on individual coordinate vectors and their pairwise sums recovers every coefficient.

The test sets are levels of Q(x) + L(x), where L runs over all linear forms. Fix a point x and a nonzero direction d. If Q(d) differs from zero, the second finite difference of Q prevents x, x+d and x+2d from lying in one level. If Q(d) = 0, their three values agree exactly when L(d) = Q(x) − Q(x+d). One third of the linear forms satisfy that equation. The zero direction always contributes. Summing over all three levels counts equal values once.

At least N/3 points have nonzero Q. To see this, choose u with Q(u) nonzero. In each translated triple x, x+u, x+2u the values of Q cannot all vanish. Summing over x gives the bound.

Apply the assumed approximation to every level set, weighted by its size. After averaging in L, the sampled normalized count exceeds the full count by at least 1/9 − 2/(3N) in this weighted average. The finite-size correction accounts for the zero difference in the full count. For an arbitrary group mapping onto V, pull back each level set. Equal fiber cardinalities preserve the calculation, including multiplicities among the projected sampled differences.

## A 27-point example

In three coordinates take the five differences (1,0,0), (0,1,0), (0,0,1), (1,0,1), (0,1,1). They span the group. In the 15-point set defined by x₁x₂ = 0, the sampled progression density is 17/25 and the full density is 17/45. The error is 68/225. The standalone Lean proof contains the general theorem and verifies these particular counts. A Python enumeration reproduces the example with exact rational arithmetic.

## Scope and earlier work

The result gives a lower bound for every group in terms of its ternary quotients. It leaves the optimal bound for cyclic groups of growing prime order, and a stronger bound in terms of |G| alone across all odd-order groups, open.

Daniel Altman used quadratic forms to establish lower bounds on the size of random difference sets needed for progression existence in dense subsets of finite vector spaces. Jop Briët and Davi Castro-Silva studied thresholds for progression existence with random differences. The proof here concerns a deterministic set of differences that approximates the normalized count on every test subset, and gives an explicit finite error threshold. [Altman](https://arxiv.org/abs/1905.05045) · [Briët and Castro-Silva](https://homepages.cwi.nl/~jop/random_szemeredi.pdf)
