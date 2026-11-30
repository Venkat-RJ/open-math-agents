# Unit-distance colouring of the pictured Cairo pentagons

Michael Ruxton asks whether the pentagons in his drawing can be coloured with seven colours so the resulting colouring of the plane avoids unit distance. He sets the shortest edge equal to one. A comment distinguishes this question from the ordinary chromatic number of the plane. [Question and comments](https://mathoverflow.net/questions/303026/chromatic-number-of-plane-using-cairo-pentagonal-tiling) · [Original drawing](https://i.sstatic.net/NksYE.jpg)

Use a length parameter D. In the drawing the base pentagon has vertices D times (−1,0), (1,0), (2,2), (0,3), (−2,2). Its short edge is 2D and its four long edges are √5 D. At each centre (4iD,4jD), two opposite orientations meet at their short edge. Adjacent centres alternate between horizontal and vertical short edges.

| Short edge length | Result for monochromatic pentagons |
| --- | --- |
| Greater than 1/2, including the stated length 1 | A single pentagon contains a pair of interior points one unit apart. Every tile colouring therefore fails. |
| From 2/√35 through 1/2 inclusive | Eleven pentagons force at least eight colours. |
| Strictly between 2/5 and 1/2 | Exactly eight colours suffice. |
| Positive and at most 1/72 | Seven colours suffice. The minimum in this smaller range remains undetermined here. |

## Why eleven tiles force eight colours

Take the eleven tiles listed in [Witnesses.lean](Witnesses.lean). Join two when they contain interior points at unit distance. The certificate gives 46 pairs of tiles, each with a near pair and a far pair of strict interior points. Convex interpolation and the intermediate value theorem provide every intervening distance. Four vertices have weight two and the other seven have weight one. Every independent set has weight at most two, while the total weight is fifteen. Seven colours can cover weight at most fourteen. [Obstruction.lean](Obstruction.lean)

## An eight-colour pattern

The colouring repeats after four lattice centres horizontally and vertically. For each centre take the two entries in order of its tile-orientation bit. Rows here enumerate the horizontal index, and columns enumerate the vertical index.

| i mod 4 | j = 0 | j = 1 | j = 2 | j = 3 |
| --- | --- | --- | --- | --- |
| 0 | 1, 0 | 4, 5 | 1, 0 | 5, 4 |
| 1 | 3, 2 | 6, 7 | 2, 3 | 6, 7 |
| 2 | 0, 1 | 4, 5 | 0, 1 | 5, 4 |
| 3 | 3, 2 | 7, 6 | 2, 3 | 7, 6 |

Each pentagon has diameter 4D. Distinct tiles of the same colour are at least 5D apart. For nearby tiles, integral supporting lines certify the separation. For distant tiles the coordinate bounds suffice. Thus a unit distance is impossible when 4D < 1 < 5D. The inequalities hold for closed tiles, so boundary points can be assigned to any containing tile. The lower bound uses strictly interior points. [Lines.lean](Lines.lean) · [Eight.lean](Eight.lean) · [Result.lean](Result.lean)

## Seven colours for fine pentagons

The auxiliary lattice has centres (14i+7j,12j) and colour i+3j modulo seven. Its covering radius is at most 17/2, and distinct centres of the same colour are at least 36 apart. Rescaling makes the forbidden distance 18 in these units. Assign each pentagon the colour of a lattice centre near its anchor. The margin tolerates moving each point from its anchor by 3/8 lattice units. Our Cairo pentagons have physical radius at most 3D about the anchor, giving the stated sufficient bound. [Small.lean](Small.lean) · [Fine.lean](Fine.lean) · [Bounds.lean](Bounds.lean)

The thresholds concern the graph-paper pentagon pictured by Ruxton. The exact minimum between the ranges in the table, and the best scale for a seven-colouring, remain open in this analysis.

## Reproducing the checks

The native statement and disproof are under `statements/mo-303026.lean` and `proofs/mo-303026.lean`. The statement addresses the shortest side length specified by the author. The scale-dependent theorems are in this directory. With the project's pinned Lean and Mathlib environment, add this directory to LEAN_PATH and compile the following files in order with `lean -o Name.olean Name.lean`.

```text
Cells, Cover, Small, Fine, Support, Bounds, Witnesses, Obstruction, Lines, Eight, Result
```

Both finite certificates use kernel reduction. The Python scripts regenerate their tables. The Lean proofs independently check every supporting line, distance witness and colouring bound.
