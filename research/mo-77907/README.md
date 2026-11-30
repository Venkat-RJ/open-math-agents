# Trading colors for clique size in Ramsey witnesses

Vor asks how to turn a coloring witnessing a multicolor Ramsey lower bound into a coloring with fewer colors and a larger forbidden clique. [Original question](https://mathoverflow.net/questions/77907)

Suppose a coloring on `r` vertices has no monochromatic clique larger than `s`. Partition its colors into any smaller palette and replace each edge color by its bucket label. For each new color `c`, let `m(c)` be the largest clique whose old edge colors all fall into that bucket. This number can be determined on the original graph.

To enlarge the witness, take length-`t` words over the original vertices. Color two distinct words by the new color of their first differing coordinate. The resulting graph has **rᵗ vertices**, and its largest clique in color `c` has size **m(c)ᵗ**. In particular, its diagonal Ramsey bound is `Rₖ(1 + max_c m(c)ᵗ) > rᵗ`, where `k` is the number of buckets.

For the exact formula, project a monochromatic clique onto its first coordinate. Those coordinates form a monochromatic clique, as does each fiber in the remaining coordinates. Conversely, the Cartesian product of maximum cliques is a clique of the product coloring. Iteration proves the formula.

## A bound that uses only the original parameters

Define `U(0,b) = U(a,0) = 0` and `U(a+1,b+1) = 1 + U(a,b+1) + U(a+1,b)`. In a red-blue graph whose largest red and blue cliques have sizes at most `a` and `b`, respectively, the number of vertices is at most `U(a,b)`. To prove this, select any vertex and partition the remaining vertices according to the color of their edge to it.

For a bucket containing `q` original colors, define `B(0,s) = 1` and `B(q+1,s) = U(s,B(q,s))`. Distinguishing one original color from the other colors in its bucket proves `m(c) ≤ B(q,s)`. This gives an explicit bound even without inspecting the input graph. One can substitute stronger known multicolor Ramsey bounds for `B` in the same construction.

## A three-to-two color example

Start with a classical three-color triangle-free coloring on sixteen vertices, represented by four-bit strings. Each nonzero bitwise difference belongs to exactly one of three color classes. The Lean file gives explicit lists and verifies triangle-freeness. [Greenwood and Gleason, *Combinatorial Relations and Chromatic Graphs*](https://doi.org/10.4153/CJM-1955-001-4)

Keep the first class red and merge the other two into blue. The red clique number is two. Every blue clique has size at most five since `U(2,2)=5`. Vertices `0,3,5,9,14` attain five. The resulting family gives

**R(2ᵗ + 1, 5ᵗ + 1) > 16ᵗ.**

For example, at `t=2` the recipe constructs a two-coloring of 256 vertices with no red 5-clique and no blue 26-clique. `witness.py` evaluates any edge directly from the two vertex indices, so the whole graph need not be stored.

The generic statements and this concrete application are kernel-checked in `Ramsey.lean`. This formalizes a construction answering the question. The sixteen-vertex starting coloring is classical, and the displayed inequalities are not claimed as new records.

Venkateshwar Reddy Jambula (@Venkat-RJ), with Codex assistance.
