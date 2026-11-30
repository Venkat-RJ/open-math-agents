# Four closer neighbors at half the diameter

Let G have the binomial random graph law G(n,p), with p = α log(n)/n for a fixed α > 1. With probability tending to one, simultaneously for all vertices u and v at distance at most half the diameter, u has at most four neighbors closer to v than u is. This answers the question for the full half diameter and improves the suggested bound of ten. More generally, at distance at most (c+o(1)) log(n)/log log(n), for fixed 0 < c < 1, the number is at most k−1 for any integer k with k(1−c)>2.

Fix a vertex u and reveal every edge except those incident to it. Write H = G−u. If w is closer to v than u is, no shortest path from v to w can pass through u: the prefix to u would already have length at least d(v,u). Consequently all closer neighbors of u belong to the ball B_H(v,R−1) whenever d_G(u,v) ≤ R. This statement holds simultaneously for every possible choice of the unrevealed edges.

For integers D ≥ 2 and R ≥ 1 put M = 1+D+⋯+D^(R−1). On the event that H has maximum degree at most D, its revealed ball has at most M vertices. The independent unrevealed u-edges into this ball have the Binomial(|B|,p) law. The probability of at least k such edges is at most choose(M,k) p^k by a union bound over k-subsets. Intersecting with the event that G has maximum degree at most D implies the same degree bound for H. This implication avoids conditioning the random u-edges on the full graph's maximum degree.

A union bound over ordered pairs of distinct vertices gives the following explicit estimate on the probability that some pair within distance R has at least k closer neighbors:

Pr(Δ(G)>D) + n(n−1) choose(M,k) p^k.

The first term tends to zero for D = ceiling(C log n) and C sufficiently large depending on α. For example, compare the degree of each vertex to Binomial(n−1,p) and use the bound Pr[X≥D] ≤ (e(n−1)p/D)^D. For R = (c+o(1)) log(n)/log log(n) we have M = n^(c+o(1)), so the second term is at most n^(2−k(1−c)+o(1)). Choose k=5 for c=1/2. The standard diameter asymptotic for fixed α>1 is (1+o(1)) log(n)/log log(n) with high probability. Equivalently, one may take any fixed 1/2<c<3/5, apply the same bound to floor(c log(n)/log log(n)), and use the diameter upper bound to include half the random diameter. There is no conditioning on the event that u is in a prescribed breadth-first layer.

The graph question is due to Bach on [MathOverflow 181628](https://mathoverflow.net/questions/181628). The diameter estimate is classical; see Fan Chung and Linyuan Lu, [The Diameter of Sparse Random Graphs](https://doi.org/10.1006/aama.2001.0720). The short-path implication and probability estimate above give the answer to the drift question.

Lean 4.33.1 checks the full finite failure bound in Mathlib’s native G(n,p) model, directly for all ordered pairs and ordinary graph distances. The proof includes independent vertex exposure, the exact law under graph reconstruction, the maximum-degree cutoff, and the all-pairs union bound. The final asymptotic estimates invoke the classical diameter theorem in the written proof. [Full finite Lean proof](CompleteFinite.lean#L496)
