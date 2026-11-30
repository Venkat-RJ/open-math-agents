# The first change of direction in Stanley's permutation problem

Let $L_m$ be the longest subsequence of a uniform permutation of $n$ letters whose comparisons follow $m$ ascents, then $m$ descents, repeating from the beginning. A subsequence may end in the middle of a run. Richard Stanley asked whether growing run lengths always produce a Gaussian or Tracy–Widom limit. [Original question](https://mathoverflow.net/questions/210098/extrapolation-between-longest-increasing-and-longest-alternating-subsequences)

## A limiting law with an atom

Let $F_2$ denote the GUE Tracy–Widom distribution function and let $W$ have this law. If

$$
m=2\sqrt n+s n^{1/6}+o(n^{1/6}),
$$

then the proposed first-turn limit is

$$
\frac{L_m-m}{n^{1/3}}\ \Longrightarrow\ 2\sqrt{(W-s)_+}.
$$

Its distribution function is zero below zero and is $F_2(s+x^2/4)$ for $x\ge0$. It assigns mass $F_2(s)$ to zero and has a continuous positive part of mass $1-F_2(s)$. Taking $m=\lfloor2\sqrt n\rfloor$ already gives a limiting law with both parts. This window addresses the first completed change of direction. The corresponding fluctuation laws at $m=\lfloor\log n\rfloor$ and $m=\lfloor\sqrt n\rfloor$ remain open in this analysis.

The one-run input is the Baik–Deift–Johansson theorem for the longest increasing subsequence (LIS). In particular, the LIS of a uniform permutation on $q$ letters divided by $\sqrt q$ converges in probability to two. Reversing the order of the values gives the same results for the longest decreasing subsequence (LDS). Abrams, Babson, Landau, Landau and Pommersheim previously proved the central limit theorem for fixed repeated up/down patterns. [Baik, Deift and Johansson](https://arxiv.org/abs/math/9810105) · [Fixed-pattern theorem](https://arxiv.org/abs/1204.2872)

## Proof

Fix $x>0$ and let $r=\lfloor x n^{1/3}\rfloor$. The event $H$ that $L_m>m+x n^{1/3}$ asks for a subsequence of length $m+1+r$. Eventually $1\le r\le m$. It suffices to examine one increasing run and the beginning of the first decreasing run.

For fixed $u>0$ take the cut $j=n-\lfloor u n^{2/3}\rfloor$. Write $A$ for the event that the prefix ending at $j$ has an increasing subsequence of length $m+1$. Its relative order is uniform. Since

$$
\frac{m-2\sqrt j}{j^{1/6}}
=\frac{m-2\sqrt n}{j^{1/6}}+
  \frac{2(n-j)}{(\sqrt n+\sqrt j)j^{1/6}}
\longrightarrow s+u,
$$

the BDJ theorem and continuity give $\Pr(A)\to 1-F_2(s+u)$.

If an $H$-witness peaks in the prefix, then $A$ holds. If it peaks after the cut, the suffix has a decreasing subsequence of length at least $r$. The suffix is uniformly ordered and has length asymptotic to $u n^{2/3}$. Its LDS divided by $n^{1/3}$ tends in probability to $2\sqrt u$. Thus for $0<u<x^2/4$ we have $\limsup\Pr(H)\le1-F_2(s+u)$.

For $u>x^2/4$, choose $0<c<1$ with $cu>x^2/4$. Call the bottom $\lfloor cn\rfloor$ values low. The low values of the entire permutation in their original order form a uniform permutation of $\lfloor cn\rfloor$ letters. Their LIS divided by $\sqrt n$ tends to $2\sqrt c<2$. With probability tending to one, every increasing subsequence of length $m+1$ therefore ends above all low values.

The suffix has a hypergeometric number $K$ of low values. Its mean is $(n-j)\lfloor cn\rfloor/n$ and its variance is at most $n-j$. Consequently $K/(u n^{2/3})\to c$ in probability. Conditional on $K$, the order of its low values is uniform by exchangeability. Since $K$ tends to infinity in probability, the one-run shape law applied conditionally gives an LDS of length $(2\sqrt{cu}+o_P(1)) n^{1/3}$. This exceeds $r$ with probability tending to one. On these two high-probability events the prefix witness for $A$ can be followed by $r$ low descending elements from the suffix, so $\liminf\Pr(H)\ge1-F_2(s+u)$. This uses a union bound and requires no independence between the three events.

Taking $u$ up to or down to $x^2/4$ identifies the positive tail. For $k\le m+1$ an admissible subsequence of length $k$ is exactly an increasing subsequence. In particular $\Pr(L_m\le m)=\Pr(\mathrm{LIS}_n\le m)\to F_2(s)$. For fixed $x<0$, $m+x n^{1/3}$ lies below the ordinary LIS centre by an unbounded number of $n^{1/6}$ units. The same initial-run identity and BDJ tightness give a limiting left-tail probability of zero.

## Reproducible finite checks

The deterministic upper and lower event inclusions for the original repeated comparison pattern are in [Turns.lean](Turns.lean). The corresponding inequalities for the uniform measure on actual permutations are in [TurnProbability.lean](TurnProbability.lean).

The independent C++ check computes a rising length ending at every possible peak and a falling length starting there. If no peak finishes the first ascending run, the capped length is the ordinary LIS. Otherwise take the largest descending length at such a peak, add $m$, and cap at $2m+1$. Brute-force comparison with every subsequence, for every permutation and every run length through $n=8$, checked 362,879 cases. Compile with `c++ -O3 -std=c++17 check.cpp -o check`, then run `./check --check`.

For numerical checks at shift $s=-2$, run `./check 4096 4800 -2 210098` and `./check 32768 2000 -2 210099`. The output gives sample counts at thresholds $x=0,0.5,1,1.5,2$. These are finite samples. Integer rounding of the run length changes the effective shift at these sizes.

[TurnLimit.lean](TurnLimit.lean) checks the positive-threshold limiting distribution from the four monotone rectangle probabilities. The derivation of those inputs from BDJ and hypergeometric sampling is the written argument above. The primary BDJ theorem itself is cited.
