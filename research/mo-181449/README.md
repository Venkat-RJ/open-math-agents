# Alternating integer coefficients and extrapolation at −1

Kevin Smith asks which conditions prevent exponential amplification when a degree-d polynomial is evaluated one step outside the interpolation nodes 0,…,d. In particular he asks about coefficients of the form (−1)ʲνⱼ with νⱼ nonnegative integers and ν₀=1. This coefficient class alone still has exponential amplification. In fact we can locate its worst possible amplification to an error tending to zero. [Original question](https://mathoverflow.net/questions/181449)

For a nonzero polynomial f of this class, put M=max₀≤ⱼ≤d |f(j)| and m=|f(−1)|/M. Because f(0)=1, M≥1. Define A_d=2^(d+1)−d−2. For every d≥1,

A_d ≤ sup m ≤ A_d + (d+1) 2^d/d!,

where the supremum ranges over degree exactly d. In particular the quotient of the supremum and 2^(d+1) tends to one.

For a concrete construction put

Q_d(X) = ∑ₖ₌₁ᵈ binom(d,k) ∏_{0≤j≤d, j≠k}(X+j),     
f_{d,N}(z) = 1+N Q_d(−z),    N=1,2,….

All coefficients of Q_d are nonnegative integers. Its constant coefficient is zero and its leading coefficient is positive. At the node z=k≥1 only the kth term survives and Q_d(−k)=(−1)ᵏ d!. At z=−1 its kth term is binom(d,k)(d+1)!/(k+1) = d! binom(d+1,k+1), giving Q_d(1)=d! A_d. Thus m≥(1+N d! A_d)/(1+N d!), and letting N tend to infinity proves the lower bound.

Smith’s interpolation identity gives |f(−1)|≤(d+1)+A_d M, because f(0)=1. The dth forward difference of f is d! times its nonzero leading coefficient and is a signed sum of the nodal values with total absolute weight 2^d. Hence M≥d!/2^d. Substitution proves the upper bound.

### A sufficient condition for two-sided subexponential growth

There is a coefficient condition giving the literal two-sided conclusion log m=o(d), with no bound on the size of the integer coefficients. Write f(z)=P(−z) and assume

P(X) = 1 + X(X+1)⋯(X+r−1) H(X),  r=d−s≥1,

where H has nonnegative integer coefficients and degree s. Thus only the quotient of the specified rising factorial has small degree. The coefficients of H can be arbitrarily large. Then

(d+1)^(−2s) ≤ m ≤ 1+2(s+1)(d+1)^s.

For the lower bound, f(−1)=1+r! H(1). At every k<r we have f(k)=1. For r≤k≤d the product of the r linear factors has absolute value r! binom(k,r), and binom(k,r)=binom(k,k−r)≤(d+1)^s. Nonnegative coefficients give |H(−k)|≤H(1)(d+1)^s. Hence |f(k)|≤f(−1)(d+1)^(2s) for all grid nodes.

For the upper bound apply Smith’s interpolation formula to g=f−1. The first r nodal values of g vanish. Each remaining weight has magnitude binom(d+1,k+1)=binom(d+1,d−k)≤(d+1)^s. There are s+1 such nodes, and |g(k)|≤M+1≤2M at each. Therefore |f(−1)|≤1+2(s+1)(d+1)^s M. Since M≥1 this gives the displayed bound.

In particular, any fixed s works, and s log(d+1)=o(d) suffices as d tends to infinity. The logarithm of the ratio is then o(d) on both sides.

For the one-sided upper-growth question, a different sufficient hypothesis is ∑νⱼ ≤ (d!/2^d) exp(o(d)), since |f(−1)|=∑νⱼ. For example, a fixed exponential bound C^d on each coefficient more than suffices for this one-sided conclusion.

The existing Left to Solve submissions formalize Smith’s interpolation identity and his stated unrestricted complex upper bound. The alternating-integer extremal construction addresses the subsequent question about his intended class. [Existing statement PR](https://github.com/lefttosolve2/open-math-agents/pull/107858) · [Existing proof of the background estimate](https://github.com/lefttosolve2/open-math-agents/pull/107905)

Venkat-RJ and Codex produced the integer-coefficient construction and formalization. Lean 4.33.1 checked 36 named theorems with only standard axioms. [Worst-case supremum](SharpGrowth.lean#L525) · [Additive asymptotic](SharpGrowth.lean#L549) · [Two-sided subexponential growth](SharpGrowth.lean#L558)
