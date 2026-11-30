# How large must a zero-area-free grid be?

Dömötör Pálvölgyi asks for the least m such that n lattice points in [0,m]² have no self-crossing polygon with zero signed area. The bounded regions must be colored oppositely when their closures meet, even at a single point. We use transverse intersections in the relative interiors of edges as proper crossings. The question allows collinear sites. [Original post and the author's clarification](https://mathoverflow.net/questions/381751/zero-area-free-embedding-of-points-on-the-grid)

Write M(n) for the minimum. The grid side grows linearly with n. For n ≥ 7 we obtain

    floor(n/2) ≤ M(n) ≤ n−3.

The upper bound can be achieved by a configuration admitting a proper crossing. The strict inequalities between the lobe areas are part of the construction. The exact formula for arbitrary n remains open here.

## Why two occupied rows give a lower bound

Suppose two distinct rows both contain two points. Join those four points in bow-tie order so that the two pairs in the rows are the diagonals of the polygon. Write the row coordinates as (a,y), (b,y) and (c,z), (d,z) with a<b, c<d, y<z. The segments from (a,y) to (d,z) and from (b,y) to (c,z) meet at the same parameter

    t = (b−a) / ((b−a)+(d−c)).

The two triangular lobes have equal positive twice-area t(d−c)(z−y), and touch each other at the crossing. Thus at most one row can contain two or more selected points. That row contains at most m+1 points, and the other m rows have at most one each. Hence n≤2m+1. The same obstruction works for any two parallel lines by an affine change of coordinates.

## A configuration with a genuine crossing

For m≥4 put every point of the row y=1 in the set. Add L=(q,0) and U=(q,m), where q=floor(m/2). This gives m+3 points. The polygon running from L to U, then to (q−1,1), then to (q+1,1) and back to L has a proper crossing.

Consider any polygon on these points with a proper crossing. Two edges ending at U cannot cross transversely in their interiors, and the same is true at L. An edge from the top to the row and an edge from the bottom to the row have interiors on opposite sides. Hence one of the two crossing edges must be LU and the other must be horizontal. After orienting the cycle from L to U, all the remaining vertices occur in one run along the row, with ends (a,1) and (b,1). Its image is a single horizontal interval. It contains q because it crosses LU.

There is one triangular lobe above the row and one below whenever both have positive area. Their twice-areas are (m−1)|a−q| and |b−q|. The first positive value is at least m−1, whereas the second is at most ceil(m/2)<m−1. If a neighbor is q the corresponding lobe collapses, and the other has positive area since the two base neighbors are distinct. Horizontal backtracking only extends the horizontal trace. The bounded complementary regions of the nondegenerate trace are exactly the two triangles: outside them a horizontal ray escapes to infinity. The two nonempty triangular regions touch at the crossing, so the required coloring exists and its two area totals differ. Assigning a single color to the only face when one lobe collapses also gives unequal totals.

If one instead places L and U at the left endpoint of the row, the same count gives a configuration with no proper crossings. The separate Lean theorem `tee_attainable` proves this latter bound directly against the submitted face-area predicate. It explains why a search that requires an actual crossing can give a different answer. There is also a taller construction on n sites in [0,n]². Its upper triangular cell has greater twice-area than any lower triangular cell with feet at any of its row coordinates. This last estimate holds independently of whether the two off-row vertices are consecutive.

## Exact small cases

These numbers are exhaustive computer results with exact rational segment intersections and areas. For n=11 the whole lower search exhausted the smaller grids. The explicit middle-column construction supplies the upper bound, including a four-site crossing witness. Coordinates run from 0 through m inclusive.

| n | Minimum m | Minimum m with an actual proper crossing |
| --- | --- | --- |
| 4 | 2 | 2 |
| 5 | 2 | 3 |
| 6 | 3 | 4 |
| 7 | 4 | 4 |
| 8 | 5 | 5 |
| 9 | 6 | 6 |
| 10 | 7 | 7 |
| 11 | 8 | 8 |
| 12 | 9 | 9 |
| 13 | 10 | 10 |

At 12 points, side 8 left 5,212 candidate sets after parallel-line pruning. Its 668 symmetry classes all failed. Side 9 admits the explicit construction with a proper crossing. The exact run is in search-11-12.txt.

The search rejects configurations with the parallel-line obstruction, and identifies sets related by a symmetry of the square. For each remaining set, it tests all subsets and cyclic orders up to reversal. It splits the polygon into elementary edges at intersections, traces bounded faces, builds their point-contact graph and checks every possible area difference allowed by a two-coloring. A separate implementation using GEOS matched all face counts, areas and possible coloring differences on 677 test cycles, including nonsimple polygons.

The point-contact rule matters. For the star with cyclic order (0,0), (6,3), (0,4), (4,0), (3,6), the central pentagon and two neighboring tips are pairwise touching. No two-coloring exists. All six bounded faces are recovered by the rational program. The determinant sum usually called algebraic area would define a different question.

## Files and verification

`Complete.lean` is the standalone research proof. It includes the equal-area obstruction, the row count, the classification of proper crossings in the construction, the area inequalities, and the description of bounded connected components in the normalized polygon trace. `ExactPredicate.lean` works against the exact proposed statement and proves the upper bound using a configuration with no proper crossings. For a normalized trace it also proves that its two bounded faces touch and have unequal Lebesgue area for every legal coloring. The identification of an arbitrary original cyclic polygon trace with that normalized model and a Lean proof of the exact search's computability remain open. The theorem target_of_fixed_grid proves the full proposed statement conditional only on computability of testing feasibility for one prescribed grid.

Use the pinned Lean/Mathlib environment of Left to Solve for the Lean files. Build GridStatement.lean and Complete.lean first and place their compiled modules on LEAN_PATH before building ExactPredicate.lean. The sole placeholder is the proposed problem statement. Both proof files pass the axiom audit. The two main Python commands use only the standard library.

```sh
python3 check_faces.py
python3 minima.py 4 5 6 7 8 9 10 11 12
```


## Thirteen points

The minimum at thirteen points is ten under both conventions in the table. Five sites in strictly convex position are already forbidden. The pentagram formed from their diagonals has a central pentagon touching each tip, and adjacent tips touch each other at a crossing. Those three bounded faces form a triangle in the face-contact graph and cannot be two-colored.

The C++ program enumerates increasing subsets, pruning two different parallel occupied lines and convex five-point subsets. Both obstructions persist in every superset. It detects strict convexity by two monotone chains. An independent test on the grid of side three used point-in-triangle tests and exact polygon faces. All 848 strictly convex five-site subsets failed the face-coloring check, and both enumerators returned the same 96 six-point candidate sets.

For thirteen sites, sides six and seven left no candidates. Side eight left 20 candidates in five square-symmetry classes. Side nine left 1,704 candidates in 213 classes. For every class, a certificate gives a cyclic order of selected vertices with a proper crossing for which two-coloring is impossible or a legal coloring gives equal areas. The certificates can be rechecked with exact rational coordinates. The published construction on side ten contains thirteen sites and admits a proper crossing.

For example, reproduce the largest exclusion from this directory using the following commands. Site ID equals x times the number of sites on a side plus y.

```sh
c++ -std=c++17 -O3 prune.cpp -o prune
./prune 9 13 > sites-9-13.txt
python3 verify_survivors.py 9 sites-9-13.txt recreated-9-13.jsonl
cmp recreated-9-13.jsonl certificates-9-13.jsonl
./prune 3 6 > sites-3-6.txt
python3 verify_pruning.py sites-3-6.txt
```
