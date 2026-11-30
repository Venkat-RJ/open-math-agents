# A weighted interpretation of Möbius-poly-Bernoulli numbers

For every positive integer $n$, every integer index $m$, and every degree $k$, the coefficient in the MathOverflow question is the total signed weight of the following finite family. Its degree-zero value is $\varphi(n)/n$. For $n>1$ this lies strictly between zero and one, which rules out an ordinary cardinality interpretation for the full family. [Original question](https://mathoverflow.net/questions/370511)

For each divisor $d\mid n$, set $e=\mu(d)$. Use $k$ distinct labels. Partition them into a distinguished block $V$, an ordered list of $j$ nonempty blocks $P_i$, and another ordered list of $h$ nonempty blocks $Q_i$. The distinguished block and either list can be empty.

Multiply the following weights, then add over all choices, including $d$.

| Choice | Weight |
| --- | --- |
| The divisor and the length of the first list | $1/[d(j+1)^m]$ |
| The distinguished block of size $r$ | $e(-e)^r/(r+1)$ |
| A first-list block of size $r$ | $-(-e)^r$ |
| A second-list block of size $r$ | $-(-d)^r/(r+1)$ |

These rational weights also have elementary probability interpretations. For example, $1/(r+1)$ is the probability that a specified symbol appears first in a uniformly shuffled block augmented by that symbol. For $m\le0$, the factor $(j+1)^{-m}$ counts assignments of $-m$ additional distinguishable markers to $j+1$ positions.

## Proof

Write $Z_a=1-\exp(-at)$. Its Taylor series begins with $at$. The distinguished block has exponential generating function $Z_e/t$, and a nonempty first-list block has generating function $Z_e$. A nonempty second-list block has generating function $Q=1-Z_d/(dt)$. Since $Q$ has zero constant term, in degree $k$ only its first $k+1$ powers can contribute. Thus the two lists have generating functions

$$
\sum_{j\ge0}\frac{Z_e^j}{(j+1)^m},
\qquad
\frac1d\sum_{h\ge0} Q^h=\frac{t}{Z_d}.
$$

Multiplication by $Z_e/t$ yields $\operatorname{Li}_m(Z_e)/Z_d$, exactly the divisor term in the question. If $e=0$ its contribution vanishes. In degree zero the divisors contribute $\mu(d)/d$. Möbius inversion of the divisor sum for Euler's totient gives the claimed $\varphi(n)/n$.

The Lean theorem `labelled_subset_count` proves equality with a finite subset-count recurrence. An ordered product chooses its first $s$ labels in $\binom{k}{s}$ ways. The expression on the counting side contains only natural-number recursion, binomial coefficients, divisor sums and rational arithmetic. The theorem `no_finite_cardinality` establishes the ordinary counting obstruction.

## Checks and prior work

The independent program `verify.py` expands the original polylogarithm and performs exact Taylor division. A second path enumerates assignments of individual labels to blocks. These agreed on all 630 combinations of $1\le n\le15$, $-3\le m\le3$, and $0\le k\le5$. At $n=2,m=-1$, the first six values are $1/2,9/4,4,63/8,16,129/4$.

For $n=1$, the defining series is the classical poly-Bernoulli series. Brewbaker gives a cancellation-free interpretation for negative indices by binary matrices determined by their row and column sums. The construction above handles the additional divisor parameter. [Brewbaker, Integers 8 (2008), A02](https://math.colgate.edu/~integers/i2/i2.pdf)
