# What can a commutator tell us about the Golden–Thompson gap?

For Hermitian matrices $A,B$ in any fixed positive dimension, define
$$f(A,B)=\log\frac{\operatorname{Tr}(e^Ae^B)}{\operatorname{Tr}(e^{A+B})}.$$
Golden–Thompson gives $f\geq0$. Karen H. asked whether one can improve this to a useful lower bound depending only on $C=i[A,B]$. Bedovlat questioned the possibility in the original comments. [MathOverflow question](https://mathoverflow.net/questions/459296/is-there-a-sharper-golden-thompson-inequality)

**The sharp lower bound on each attainable commutator is zero.** This includes each nonzero $C$, even with dimension fixed. By the strict Golden–Thompson theorem, the infimum at a nonzero commutator is never attained. [Petz, *A survey of certain trace inequalities*](https://doi.org/10.4064/-30-1-287-298)

For $t>0$, put $X=tA$ and $Y=B/t$. Their commutator is constant. In an eigenbasis of $A$, write $a_j$ for its eigenvalues and $S_t=\sum_j e^{ta_j}$. Fix any $\varepsilon>0$. For all sufficiently large $t$, every diagonal entry of $e^Y$ is below $e^{\varepsilon/2}$ and every diagonal entry of $Y$ is above $-\varepsilon/2$. The numerator is therefore less than $e^{\varepsilon/2} S_t$. For every Hermitian $H$, scalar Jensen's inequality applied to its spectral decomposition gives $(e^H)_{jj}\ge e^{H_{jj}}$. Taking $H=X+Y$ shows that the denominator is greater than $e^{-\varepsilon/2}S_t$. Hence $0\le f(tA,B/t)<\varepsilon$. The Lean proof checks the upper estimate, the fixed commutator and the resulting obstruction to every commutator-only lower bound.

## A lower bound using both input matrices

Set $X=e^{A/2}$, $Y=e^{B/2}$ and $K=XY-YX$. The classical dyadic proof of Golden–Thompson also gives $\operatorname{Tr}(e^{A+B})\leq\operatorname{Tr}((XY)^2)$. The exact trace identity
$$
\operatorname{Tr}(X^2Y^2)-\operatorname{Tr}((XY)^2)
  = \tfrac12\operatorname{Tr}(K^*K)
$$
then implies
$$
f(A,B)\geq\log\left(1+
  \frac{\lVert[e^{A/2},e^{B/2}]\rVert_{\mathrm{HS}}^2}
       {2\operatorname{Tr}(e^{A+B})}\right).
$$
The square of the Hilbert–Schmidt norm is the sum of the squares of the absolute values of the matrix entries. This gives a computable positive correction whenever the two exponentials do not commute. The Lean file also proves the displayed trace identity. The dyadic inequality comes from the cited proof. [Vershynin, *Golden-Thompson Inequality*, last page](https://www.math.uci.edu/~rvershyn/papers/golden-thompson.pdf#page=3)
