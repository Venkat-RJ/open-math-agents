# Minimum edge-colorings under a local palette bound

[The original MathOverflow question](https://mathoverflow.net/questions/283886) asks how few colors a finite simple graph needs when at most (s) colors may touch a vertex and three consecutive edges may never have the same color. The discussion asks whether triangles count as sequences. The construction below handles both simple paths on four vertices and trails of three distinct edges. These differ exactly on triangles.

[Complete.lean](Complete.lean) proves the exact result for every finite graph and every local bound. [solve.py](solve.py) computes the minimum and returns a coloring, or reports infeasibility. Its search is exponential.

## Computing the minimum

Let (F(S,b,k)) mean that the remaining edge set (S) can use (k) colors with remaining vertex budgets (b). With zero colors the answer is true precisely when (S) is empty. For (k+1), try every subset (C) of (S) as the last color class. Reject (C) if it contains a forbidden monochromatic sequence or touches a vertex with zero remaining budget. Remove (C), subtract one from the budget of each vertex it touches, and run (F) with (k) colors. The minimum is the first successful (k) from zero through the number of edges. If all fail, the graph is infeasible. Each color appearing in a genuine solution is used by at least one edge, so this range is sufficient.

The Lean proof establishes the recurrence in both directions by splitting a coloring at its highest color and, conversely, extending a solution on the remaining edges. It proves that the local palette changes by exactly one at the vertices touched by (C). Families of three monochromatic edges that would straddle the split are excluded because the new color occurs nowhere in the remaining graph. The Python implementation tries nonempty classes containing a fixed remaining edge and memoizes the subproblems.

This is also a coloring problem for a [mixed hypergraph in Voloshin's sense](https://www.math.md/en/publications/csjm/issues/v1-n1/7747/). Take the edges of the original graph as vertices. Each prohibited three-edge sequence supplies a hyperedge requiring two different colors. Every (s+1)-subset of edges incident to a vertex supplies a co-edge requiring two equal colors. With triangles counted as trails, each monochromatic component is a star. This connects the feasibility question to [local star arboricity](https://arxiv.org/abs/1205.1627).

| Graph | Local bound | Four-vertex paths forbidden | Three-edge trails forbidden |
| --- | ---: | ---: | ---: |
| Triangle | 1 | 1 | Infeasible |
| Four-cycle | 1 | Infeasible | Infeasible |
| Three-spoke star | 1 | 1 | 1 |
| Complete graph on four vertices | 2 | 2 | Infeasible |
| Complete bipartite graph with three vertices on each side | 2 | Infeasible | Infeasible |
| Triangular prism | 2 | 2 | Infeasible |

## Cubic graphs with two local colors

Here is a separate structural characterization. Under the simple-path convention, a finite cubic graph admits a coloring exactly when it has a collection of vertex-disjoint triangles whose vertex deletion leaves a pseudoforest, meaning every remaining connected component has at most one cycle. Under the trail convention every nonempty cubic graph is infeasible. The argument in this section is a mathematical proof. The Lean theorem above checks the exact minimum by the color-class recurrence.

For necessity, take all monochromatic triangles. Two sharing a vertex would share an edge because the graph is cubic. They would have the same color and their union would contain a four-vertex monochromatic path. Thus they are disjoint. At every remaining vertex choose two incident edges of the same color, which exist by the local bound. An edge cannot be chosen at both ends. The two other chosen edges would extend it to a three-edge monochromatic trail. This is either a forbidden path or a monochromatic triangle, and its middle edge has endpoints outside the deleted triangles. For a set of remaining vertices (U), the choices therefore use (2|U|) distinct edges incident to (U). There are (3|U|-|E(U)|) such edges. It follows that (|E(U)|le |U|). In particular every remaining component has at most one cycle.

Conversely, give each selected triangle its own color. Orient each tree component in the complement toward a root, and each unicyclic component toward and then around its unique cycle. Each remaining vertex has at most one outgoing edge within the complement. Assign every edge between a triangle vertex and a remaining vertex to the remaining vertex. Assign every edge within the complement to its head. Each remaining vertex now owns at least two incident edges. Give all edges owned by each such vertex one fresh color, and give every still-uncolored edge its own fresh color. Every color forms a star, a triangle, or a single edge, and every vertex sees at most two colors.

Under the trail convention there can be no monochromatic triangle, so feasibility would require the cubic graph itself to be a pseudoforest. This is impossible when it is nonempty, since its number of edges is (3|V|/2>|V|).
