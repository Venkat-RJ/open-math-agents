# The distance distribution of the finite Heisenberg group

Let Dₙ be the word distance from the identity to a uniformly sampled element of the 3-by-3 upper unitriangular group over ℤ/nℤ, with generators x, y and their inverses. The same distance distribution applies between two independent uniform elements, by translation invariance.

As n tends to infinity, Dₙ/n converges in distribution to the sum of two independent uniform variables on [0, 1/2]. This gives a triangular law on [0, 1] and answers the fixed-rank distribution question for the standard two generators. The author subsequently suggested in a comment that a Gaussian limit might require the rank to grow. [Original question and comment](https://mathoverflow.net/questions/462057)

## Why the center disappears at this scale

Write a point as (a,b,c). If A and B are the cyclic distances of a and b from zero, every word reaching the point has length at least A+B. A shortest word in the two horizontal coordinates has A letters in one direction and B in the other. By rearranging the letters, the central coordinate ranges over every integer from 0 to AB, up to an overall sign. When AB ≥ n−1 this covers every residue, so the actual distance is exactly A+B for every c. Diaconis and Saloff-Coste already used these rearrangements and proved n−1 ≤ diameter ≤ n+2 in Lemma 4.1. [Original paper](https://pi.math.cornell.edu/~lsc/papers/Modgr.pdf)

Round down nU, nV and nW for independent uniforms U,V,W on [0,1] and reduce modulo n. Every point has probability 1/n³. For fixed U,V strictly between 0 and 1, the two horizontal distances divided by n approach min(U,1−U) and min(V,1−V). Each limit is positive, so AB ≥ n−1 eventually. This proves almost sure convergence in this coupling and hence convergence in distribution.

## Reading the limit

The folded coordinate min(U,1−U) is uniform on [0,1/2], since its probability of being at most t equals 2t for 0 ≤ t ≤ 1/2. Summing two independent such variables gives density 4t on [0,1/2] and 4(1−t) on [1/2,1]. The limit has mean 1/2 and variance 1/24. These density and moment calculations follow from the elementary convolution. The Lean theorem identifies the limiting random variable as the sum of the two explicitly folded independent coordinates.

The cited diameter bound gives uniform boundedness of Dₙ/n, so its first two moments converge. In particular, E[Dₙ]/n tends to 1/2 and sd(Dₙ)/n tends to 1/√24. Centering and dividing by the true standard deviation therefore gives the standardized triangular law, supported on [−√6,√6].

## Lean verification

The standalone file defines Heisenberg generator multiplication, shortest word length and uniform sampling. It proves generation, the sharp distance formula away from the axes, pointwise scaling, weak convergence, compact support excluding every positive-variance Gaussian on the Dₙ/n scale, and exactly uniform sampling. Lean also proves convergence of the finite means and variances, strict positivity of the limiting variance, convergence after centering and standardization, and the disproof of a standard Gaussian limit. The numerical values 1/2 and 1/24 for the limiting moments come from the elementary convolution above. Ten declarations passed the standalone axiom audit. The project checker accepted the disproof against the exact statement proposed for review.

[Standalone proof](Heisenberg.lean) · [Statement submitted for review](https://github.com/lefttosolve2/open-math-agents/pull/145973) · [Trackinizer issue](https://trackinizer-production-ec017864.up.railway.app/trax/ref/Issue/89)
