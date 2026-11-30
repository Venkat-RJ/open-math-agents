# Searching for an invertible matrix of linear forms over a finite field

For an $n$ by $n$ matrix of linear forms in $n^2$ variables over a field of size $p$, there is a deterministic search using at most $(1+n^2p)^n$ determinant tests. It works even when $p$ is fixed and smaller than $n$. Each test takes polynomially many field operations, giving $p^{O(n\log n)}$ total time and answering the first question affirmatively. The proposed compression in the second question would contradict the Exponential Time Hypothesis (ETH). [Original questions](https://mathoverflow.net/questions/82892/3-sat-and-a-matrix-of-linear-forms-representing-a-non-degenerate-matrix)

## Why a sparse witness suffices

Let $P$ denote the determinant polynomial. Its total degree is at most $n$. Suppose an assignment $x$ has $P(x)\ne 0$. Group the monomials of $P$, evaluated at $x$, by their exact sets of variables. Write $W(T)$ for the sum of the contributions of the monomials whose variable set is exactly $T$. Choose a smallest $T$ with $W(T)\ne 0$. At least one monomial has that support, so $|T|\le n$.

Set the coordinates of $x$ outside $T$ to zero. Every monomial involving an outside variable vanishes, and all others keep their old value. Hence on the restricted assignment $P$ evaluates to the sum of $W(U)$ over subsets $U$ of $T$. All proper subsets have zero contribution by minimality. The result is $W(T)\ne 0$. This argument starts with an evaluation at an actual field point, so it applies even when a formally nonzero polynomial vanishes everywhere on the field.

This is the Hamming-ball interpolation principle applied to a determinant. For a prior formulation on the Boolean cube, see Claim 5.6 of Bhowmick and Lovett. Their coordinates correspond here to deciding whether to retain or zero a coordinate of a successful assignment. The code proves the support argument directly over a commutative semiring. [Bhowmick and Lovett, Claim 5.6](https://eccc.weizmann.ac.il/report/2014/175/download/#page=13)

## Enumeration and runtime

Loop over lists of $n$ entries. Each entry is empty or is a choice of one of the $n^2$ coordinates and one of the $p$ field values. Sum the listed values in each coordinate and put zero elsewhere. Every assignment supported on at most $n$ coordinates has such an encoding. Calculate the input matrix at that assignment, compute its determinant by Gaussian elimination, and stop at the first nonzero result. Report that no assignment works if the list is exhausted.

There are exactly $(1+n^2p)^n$ lists, including repeated encodings. The formal proof bounds this by both $p^{(2\lfloor\log_2 n\rfloor+3)n}$ and $p^{(4\lfloor\sqrt n\rfloor+5)n}$. The second inequality directly gives the requested exponent $\alpha=3/2$. The first gives the stronger $O(n\log n)$ exponent. Evaluating all input linear forms costs $O(n^4)$ field operations per test even by direct summation, and Gaussian elimination takes $O(n^3)$.

## Consequence for the proposed 3-SAT compression

Fix the finite field, as in the original discussion. Suppose a polynomial-time reduction from 3-SAT with $m$ clauses produced matrices of dimension $O(m^{1/\beta})$ for a constant $\beta>1$. The deterministic algorithm would solve those instances in $2^{O(m^{1/\beta}\log m)}\operatorname{poly}(m)=2^{o(m)}$. By the sparsification lemma, ETH also precludes subexponential time in the number of clauses for sparse 3-SAT. This rules out every proposed fixed $k$ and $\beta>1$, assuming ETH and the usual polynomial-time meaning of “encode.” [Impagliazzo, Paturi and Zane, *Which Problems Have Strongly Exponential Complexity?*](https://cseweb.ucsd.edu/~paturi/myPapers/pubs/ImpagliazzoPaturiZane_2001_jcss.pdf)

The Lean theorem verifies the search equivalence for the matrix problem, the exact size of the enumerated space and both upper bounds. Gaussian elimination and the ETH consequence are justified here independently. The earlier 3-SAT construction attributed to Emil Jeřábek establishes hardness in the opposite direction. [Previous MathOverflow question](https://mathoverflow.net/questions/82804/determining-if-a-matrix-of-linear-forms-represents-a-non-degenerate-matrix)

Lean proof and write-up by Venkateshwar Reddy Jambula (Venkat-RJ) with Codex.
