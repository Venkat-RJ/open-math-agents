# How a large gap constrains an integer set

H. A. Helfgott asks what a macroscopic gap says about a thick set of integers. Part (a) concerns gaps in three sums minus three sums. Part (b) concerns signed sums of a set of generators, observed inside a fixed window. The results below give a frequency bound for (a) and an exact test at any chosen gap length for finite generator sets in (b). [Original question](https://mathoverflow.net/questions/480408/gaps-in-sumsets-and-difference-sets)

## A long gap forces a low frequency

Let $S\subseteq[1,N]$ be nonempty. Suppose $3S-3S$ misses the integer interval $[t-h+1,t+h-1]\subseteq[1,N]$. Choose any integer $M>5N$, set $\alpha=|S|/M$, and write $r=\alpha/(1-\alpha)$. Put $e(x)=\exp(2\pi i x)$ and $A(k)=|S|^{-1}\sum_{s\in S} e(ks/M)$. There is a single nonzero frequency $k\bmod M$ satisfying

$$
|A(k)|\ge r^{1/4},\qquad
\cos(2\pi kt/M)\le-r,\qquad
\|k/M\|_{\mathbb R/\mathbb Z}\le\frac{1}{2h\sqrt r}.
$$

In particular, choose $M=5N+1$. If $|S|\ge N^{1-\epsilon}$ and $h\ge N^{1-\delta}$, a representative with $|k|=O(N^{\delta+\epsilon/2})$ has normalized amplitude $\gg N^{-\epsilon/4}$. The same frequency sees both the density of the set and the location of the hole. [Lean proof of all three simultaneous bounds](Inverse.lean)

To see why, let $B=\{0,\ldots,h-1\}$, and write $K(k)=h^{-1}\sum_{u\in B}e(ku/M)$. Two points of $3S+B$ cannot differ by $t$ modulo $M$. An equality modulo $M$ lifts to an integer equality by the size bounds, and $B-B=[-h+1,h-1]$. Orthogonality, applied to the multiplicities of the ordered sums, therefore gives

$$\sum_k |A(k)|^6 |K(k)|^2 e(-kt/M)=0.$$

The zero mode contributes one. Parseval gives $\sum_{k\ne0}|A(k)|^2=\alpha^{-1}-1$. Taking real parts and averaging with these nonnegative weights shows that some nonzero $k$ has $|A(k)|^4|K(k)|^2[-\cos(2\pi kt/M)]\ge r$. Each positive factor is at most one, giving a lower bound on each. The geometric series yields $h|K(k)|\,|1-e(k/M)|\le2$. The chord bound $|1-e(x)|\ge4\|x\|_{\mathbb R/\mathbb Z}$ gives the frequency bound. [Finite orthogonality](Spectrum.lean) · [Transfer from integers](IntegerSpectrum.lean) · [Geometric series and chord bounds](Scale.lean)

Finite Fourier methods for iterated sumsets have a long history. For example, Kościuszko and Schoen prove a Bohr-set containment theorem for the same $3A-3A$ operation. The estimate above extracts a single frequency from a specified missing interval and its center. Historical priority for this particular formulation is unverified. [Kościuszko and Schoen](https://arxiv.org/abs/2311.04125)

## Coarsening an arbitrary set

Partition the integers into blocks $[mq,mq+m-1]$. Let $C$ be the indices of blocks meeting $S$, and $P$ the union of those full blocks. Then
$$3P-3P=m(3C-3C)+[-3(m-1),3(m-1)].$$
If $3S-3S$ misses $[a,b]$, then $3P-3P$ misses $[a+6(m-1),b-6(m-1)]$. Thus every example is contained in a union of complete blocks with a comparable gap if the block width is a sufficiently small fraction of the original gap. The theorem allows arbitrary holes inside those blocks. It does not classify which coarse sets $C$ can occur. [Lean proof](Coarse.lean)

## Signed sums

Sort the absolute generator sizes increasingly as $w_1,\ldots,w_n$, and write $T_i=\sum_{j<i} w_j$. For positive weights the largest distance between consecutive attainable signed sums over their full span equals
$$\max_i (w_i-2T_i).$$
Equivalently, padding each signed sum on the right by $[0,L]$ fills the full span exactly when $w_i\le 2T_i+L+1$ for every $i$. On adjoining $w_i$, three translates of the previous padded interval cover the larger interval when this inequality holds. If the first failure occurs, translating by the sum of all weights turns the digits into $0,1,2$. The point $2T_i+L+1$ is beyond the reach of smaller digits and below the first possible use of any remaining digit. This argument includes all subsequent weights and proves necessity. [Exact Lean threshold](Spacing.lean)

Inside a clipped window there is a stronger practical test. Take the longest initial segment of small weights satisfying the inequalities at resolution $L$, with total $T$, and let $C$ be the signed sums of the remaining weights. For $a+L\le b$, the entire signed sumset misses $[a,b]$ **if and only if** every $c\in C$ satisfies $c+T<a$ or $c-T>b$. Thus testing long gaps requires enumeration of only the unabsorbed weights. These weights can still exhibit cancellations, and the local criterion makes no assumption about their separation. For example, with weights $1,3,20$ and $L=0$, the first two weights fill $[-4,4]$. The three remaining centers are $-20,0,20$, so the missing positive integers between the first two nonnegative bands are exactly $5$ through $15$. [Lean proof of the local equivalence](Signed.lean)

The finite coverage argument is related to classical work on subsums and interval coverage. The formal result here is for finite signed integer sums and a specified observation window. [Achievement sets and earlier references](https://link.springer.com/article/10.1007/s00025-024-02158-8)

## Checks

The independent program exhaustively compares 63,252 signed-window decisions against literal enumeration. It also checks the exact largest-spacing formula on each tested weight set. A separate seeded calculation verifies 360 block completions with integer arithmetic and checks the Fourier product bound numerically on 246 intervals with actual gaps. The Lean proofs establish the assertions for all admissible inputs. [Executable checks](check.py)
