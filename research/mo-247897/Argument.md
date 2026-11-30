# Spanning-tree weight versus total pairwise distance

Venkateshwar Reddy Jambula (@Venkat-RJ), with Codex. November 30, 2026.

For a finite set of $k\ge2$ points, let $L$ be the weight of a minimum spanning tree in the complete graph on the points. Let $W$ be the sum of the distances over unordered pairs. The spanning tree uses only those points as vertices. The ambient tree that realizes a tree metric may have other vertices. For subset optimization, we compare subsets with the same prescribed size. [Original question](https://mathoverflow.net/questions/247897)

## Sharp bounds

For every metric,

$$\frac{k}{2}L\ \le\ W\ \le\ \left\lfloor\frac{k^2}{4}\right\rfloor L.$$

For the lower bound, a star centered at any of the $k$ points is a spanning tree. Each star weighs at least $L$. Adding the star weights counts each pair twice. If all nonzero distances are 1, equality holds.

For the upper bound, take a minimum spanning tree. The distance between two points is at most the sum of the edge lengths on their tree path. Deleting an edge separates $s$ points from the remaining $k-s$. Its length appears in $s(k-s)$ unordered paths, and $s(k-s)\le\lfloor k^2/4\rfloor$. This is the edge-cut argument for the Wiener index. [Gutman, *A New Hyper-Wiener Index*, equation (1)](https://hrcak.srce.hr/file/151128)

To see sharpness, form two clusters of sizes $\lfloor k/2\rfloor$ and $\lceil k/2\rceil$. Give distinct points inside either cluster distance $\varepsilon$ and cross-cluster pairs distance 1, where $0<\varepsilon<1$. The resulting metric is an ultrametric. The MST has weight $1+(k-2)\varepsilon$ and $W$ tends to $\lfloor k^2/4\rfloor$ as $\varepsilon$ tends to zero. This can even be realized in Euclidean space. Give each cluster a centered regular simplex of side $\varepsilon$ in its own orthogonal subspace. Choose their centers along a third orthogonal axis at distance $\sqrt{1-r_1^2-r_2^2}$, where $r_1,r_2$ are their circumradii. A singleton has radius zero. All cross distances are then 1 for sufficiently small $\varepsilon$.

If the tree distances satisfy $a d_0\le d_T\le b d_0$ for $0<a\le b$, then

$$\frac{k}{2b}L_T\ \le\ W_0\ \le\ \frac{\lfloor k^2/4\rfloor}{a}L_T.$$

The minimum separation $\rho$ satisfies $(k-1)\rho\le L$ since every tree has $k-1$ edges. For $k\ge3$, a cluster of $k-1$ points with internal distance 1 together with a point at arbitrarily large constant distance shows why $\rho$ alone supplies no upper bound.

## Every greedy tie leads away from the maximum MST

Take five leaves of two types. There are three A leaves and two B leaves. Two A leaves have distance 2, the B leaves have distance 1, and every cross distance is 5. An exact realizing tree consists of a root at height $5/2$, two child cluster nodes at heights 1 and $1/2$, and their leaves at height zero. Each edge length equals the drop in height.

| Four selected leaves | Minimum spanning tree | Sum over pairs |
| --- | ---: | ---: |
| Three A and one B | $5+2+2=9$ | $3\cdot5+3\cdot2=21$ |
| Two A and two B | $5+2+1=8$ | $4\cdot5+2+1=23$ |

In both rows an MST uses one cross edge and the internal cluster trees. Each additional cross edge would replace a cheaper internal edge. So the optimum four-subsets for the two objectives are disjoint.

Consider greedy maximization of the pairwise sum, starting with any leaf and repeatedly adding a remaining leaf with the largest marginal increase. The first pair is always mixed. With one leaf of each type, a new A gains $5+2=7$ against $5+1=6$ for a new B. With two A and one B, the remaining A gains $2+2+5=9$ and the remaining B gains $5+5+1=11$. Every such run selects two of each. Starting from a farthest pair gives the same result.

The example also has an exact Euclidean realization. Before dividing every coordinate by $\sqrt2$, take $2e_0,2e_1,2e_2$ and $e_3+3e_5+6e_6,e_4+3e_5+6e_6$ in $\mathbb{R}^7$. The squared distances are 8, 2, and 50 in the three cases.

## Lean coverage and literature

The Lean theorem proves the two-sided distortion inequality for arbitrary finite indexed lists in pseudometric spaces and the five-point counterexample in Euclidean space. It verifies the ultrametric inequalities, all five four-subset MSTs and distance totals, and every order compatible with greedy tie breaking. Both the general theorem and the example use the same definition of minimum spanning tree. A labeled tree is represented by choosing a vertex order and attaching each new vertex to an earlier one. The argument for optimality of the constants by limiting example is given above.

The maximum-MST and maximum-sum objectives are known as remote-tree and remote-clique. Halldórsson, Iwano, Katoh and Tokuyama study remote-MST. Ceccarello, Pietracaprina, Pucci and Upfal compare the two diversity measures. The bounds and example here answer the particular question. [Remote-MST](https://doi.org/10.1137/S0895480196309791) · [Diversity maximization](https://www.research.unipd.it/bitstream/11577/3228063/2/p469-ceccarello.pdf)
