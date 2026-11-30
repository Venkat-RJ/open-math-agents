# Triangularizing a matrix over a complete local ring

Przemyslaw Chojecki asked which conditions on a matrix modulo the maximal ideal ensure triangularizability over the original ring, given triangularizability modulo every height-one prime. He suggested a triangular residue with pairwise distinct diagonal entries. [Original question and clarification](https://mathoverflow.net/questions/132400#comment341238_132400)

That condition guarantees diagonalizability. Mathematics Stack Exchange user18119 proved this over any Henselian local ring on January 4, 2013, before the MathOverflow question was posted. Desk contributor flash631 located this prior proof. [2013 proof](https://math.stackexchange.com/a/270572)

The Lean formalization uses the characteristic polynomial and the adjugate. After choosing and lifting a residual eigenbasis, the reduced matrix is diagonal. Hensel's lemma lifts each simple root of the characteristic polynomial. The adjugate of each lifted eigenvalue times the identity minus the matrix supplies an eigenvector. Its corresponding column reduces to a coordinate vector scaled by the product of the differences from all other residual eigenvalues. Those products are nonzero. The determinant of the matrix of lifted eigenvectors is therefore a unit. [Hensel's lemma](https://stacks.math.columbia.edu/tag/04GE)

## What a fixed finite precision can tell us

For every positive integer $k$, there are two matrices in $GL_2(\mathbb Z_2)$ which agree modulo $2^k$ and modulo every height-one prime, yet only one admits an upper triangular form. One matrix is the identity. For the other, take $I+2^k B$ with

$$ B=\begin{pmatrix}1&2\\4&1\end{pmatrix}. $$

The characteristic polynomial of $B$ is $(T-1)^2-8$. A root would yield a square congruent to 8 modulo 16, while squares modulo 16 are 0, 1, 4 and 9. So $B$ cannot be conjugate to an upper triangular matrix. If a conjugate of $I+2^k B$ were upper triangular, its lower-left entry would be $2^k$ times the lower-left entry of the corresponding conjugate of $B$. Cancellation in the domain $\mathbb Z_2$ would triangularize $B$.

The perturbation is congruent to the identity modulo $2^k$, so its determinant is a unit. The only height-one prime in $\mathbb Z_2$ is $(2)$. Thus, even under every height-one hypothesis in the question, no fixed precision can give a necessary and sufficient test for all input matrices. The positive criterion remains sufficient. The Lean theorem is named `HenselMatrices.arbitrary_precision`. We do not assert priority for this elementary construction.
