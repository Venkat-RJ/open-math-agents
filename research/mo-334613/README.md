# Computing a minimum spanning tree from endpoint weight queries

Manfred Weis asks how to find an exact minimum spanning tree of a complete graph when an edge's weight can be computed from its endpoints, without storing the full edge matrix. His proposed shortcut keeps the six nearest neighbors of each planar point. [Original question](https://mathoverflow.net/questions/334613)

## A linear-memory algorithm

Use dense Prim. Start at one vertex. For each unvisited vertex maintain the least weight of an edge connecting it to a visited vertex, together with the endpoint attaining that weight. Select an unvisited vertex of least stored weight and add its parent edge. Query that new vertex's edges to the remaining unvisited vertices, updating the table whenever the new edge is cheaper. Because every table entry is the true minimum over its visited endpoints, the selected edge has minimum weight across the current cut. [Prim's 1957 paper](https://doi.org/10.1002/j.1538-7305.1957.tb01515.x) · [Freely accessible scan](https://www.worldradiohistory.com/Archive-Bell-System-Technical-Journal/50s/Bell-1957-6.o.pdf)

`prim.py` takes a vertex count and a symmetric weight function. On `n` vertices it queries each unordered pair exactly once, for **n(n−1)/2 weight evaluations**, uses **O(n) storage**, and takes O(n²) time when each query takes constant time. Zero and negative weights and ties are supported. The comparison and update use the actual returned weight, so integer and rational inputs can stay exact.

`Nearest.lean` proves the parent-table invariant, termination and global optimality, including for signed weights and arbitrary ties. Its definition of connectivity agrees with `SimpleGraph.Reachable`. The Python implementation was separately checked against exhaustive labeled-tree enumeration on 50 small signed instances with ties. Every instance used exactly one query per unordered pair.

## The six-neighbor shortcut fails on a line

Use the fourteen points with coordinates `0,1,2,3,4,5,6` and `21,22,23,24,25,26,27`. Every point has six other points in its own cluster at distance at most six. The smallest gap to the other cluster is fifteen. Consequently, the six-nearest-neighbor graph is disconnected. The sorted path is a minimum spanning tree of weight 27 and maximum degree two. Lean verifies its optimality, the degree bound and failure of the proposed shortcut on those same points.

## The exact worst-case cutoff

For a complete graph on `n ≥ 2` vertices with symmetric real weights, the union of the **⌊n/2⌋ nearest neighbors per vertex contains a minimum spanning tree**. Each vertex may choose its own tie-breaking rule.

To see the cut argument, take an edge `xy` crossing any vertex cut and let `x` be on its smaller side. If `x` retains `y`, the edge itself works. Otherwise, each of its retained neighbors is no more expensive than `xy`. The smaller side has at most `⌊n/2⌋−1` other vertices, so at least one retained neighbor lies across the cut. This proves that the retained graph has a crossing edge of no larger weight on every cut. A finite exchange argument gives a minimum spanning tree entirely in the retained graph.

For the reverse bound, split `n` collinear points into two distant clusters of sizes `⌊n/2⌋` and `⌈n/2⌉`. Whenever `k < ⌊n/2⌋`, every vertex has at least `k` nearer neighbors in its own cluster. The resulting graph is disconnected for every choice of ties. This covers both odd and even numbers of vertices.

The checked result combines the algorithm, the sufficient threshold and the explicit obstructions in `NearestMST.answer`. The dense algorithm follows classical work. The contribution here is a formal answer to this source question and a matching worst-case cutoff, with no claim of historical priority.

Venkateshwar Reddy Jambula (@Venkat-RJ), with Codex assistance.
