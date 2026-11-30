# Balanced independent sets on even rectangular grids

Give the vertices of a $2m$ by $2n$ grid their checkerboard colors, with $1\le m\le n$. Select equally many vertices of each color, with no two selected vertices joined by an edge. Question 2 asks how large the selected set can be. [Original MathOverflow question](https://mathoverflow.net/questions/141686/bipartite-independence-number)

| Boundary | Maximum total number selected | Proof |
| --- | --- | --- |
| Ordinary rectangle | $2mn-2\lceil m/2\rceil$ | [Rectangle argument](./RectangleProof.md) |
| Torus, with opposite sides joined | $2mn-2m$ | [Torus argument](./TorusProof.md) |

On a $6$ by $8$ grid the maximum drops from $20$ to $18$ when the sides are joined. The proofs give sets attaining both bounds.

For the rectangle, partition the grid into $2$ by $2$ blocks. A row and column of full blocks impose the same checkerboard phase. A block of the opposite phase yields a pair of distinct defective blocks, giving an upper bound by counting pairs. For the torus, a full row and full column allow the neighbors of one color class to be counted in the ordinary square lattice. The lower bounds use two regions with opposite checkerboard phases, an idea suggested in Boris Bukh's comment on the question.

The standalone Lean file imports Mathlib. The project proof imports the corresponding statement. Both theorems quantify over all positive even side lengths, with no ordering assumption on the formal parameters. [Standalone Lean proof](./Complete.lean) · [Project proof](../../proofs/mo-141686.lean) · [Project statement](../../statements/mo-141686.lean)
