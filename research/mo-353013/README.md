# Minimum-total-weight cycle bases of 3-uniform hypergraphs

Computing a basis of minimum total Hamming weight in the binary incidence kernel of a simple 3-uniform hypergraph is NP-hard. A polynomial-time algorithm returning such a basis would compute the minimum distance of an arbitrary binary linear code. [Anthony Mann's question](https://mathoverflow.net/questions/353013) · [Vardy's minimum-distance theorem](https://doi.org/10.1109/18.641542)

## Reduction

Start with an m-by-n binary parity-check matrix H, with m at least two. Append zero rows if needed. Replace coordinate j by 2m copies indexed by (i,b), where i runs cyclically over the row positions and b is zero or one.

Each new hyperedge has exactly three vertices. Two private vertices tie consecutive copies together around a ring. A local check joins (i,0) to (i,1). The next check joins (i,1) to (i+1,0). For the third vertex, use original check i if b is zero and H(i,j) is one. Otherwise use a common padding vertex. The private check pair distinguishes every hyperedge.

Any incidence-kernel vector is constant on each ring. Reading one value per ring gives an original word x. At an original check the parity condition is precisely Hx=0. The padding check follows from those constraints because each selected original coordinate contributes an even total of 2m marked edges. The construction has exactly 2mn edges and 2mn+m+1 vertices. A single pass over the matrix and its coordinate copies produces the edge list.

All nonzero word weights are multiplied by 2m. Every minimum-total-weight binary basis contains a word of minimum nonzero weight. To see this, expand a minimum word in the basis and exchange it for any basis vector with nonzero coefficient. If every basis vector were heavier, the exchange would lower the total cost. Thus reading the lightest returned basis vector solves binary minimum distance. A zero-dimensional code is recognized directly by elimination.

## Terminology and special cases

The binary incidence kernel is the cycle space of the binary matroid represented by the incidence matrix. A circuit is conventionally a support-minimal nonzero cycle. Shahrooz Janbaz recognized the binary-code formulation in a comment on Mann's question. Rytíř earlier constructed geometric triangular representations relating binary codes and cycle-space weight enumerators. [Question and comments](https://mathoverflow.net/questions/353013) · [Rytíř's construction](https://arxiv.org/abs/0805.1742)

There are tractable special cases. At bounded nullity d, Gaussian elimination gives a kernel basis. Enumerate its 2^d linear combinations in increasing weight and keep each that increases the span. For hypergraphs whose incidence matroid is regular, Golynski and Horton provide a polynomial algorithm without a bound on d. [Golynski and Horton, SWAT 2002](https://doi.org/10.1007/3-540-45471-3_21)

## Verification

The complete Lean file proves the polynomial size formulas, three-element hyperedges, injectivity of the edge encoding, characterization of every kernel vector, exact weight scaling and recovery from an arbitrary optimal basis. Vardy's published hardness theorem supplies the complexity-theoretic starting point. Lean checks the reduction itself.

The Python program constructs the hypergraph and solves the bounded-nullity case. It checked all matrices with two or three rows and one to three columns, plus 100 fixed-seed examples up to 10 rows and 10 columns, for 768 matrices in total. It compares the entire encoded kernel with direct parity tests. For nullity two or three it independently enumerates all candidate input bases and checks the minimum cost.
