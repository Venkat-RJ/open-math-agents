# Balanced independent sets in even rectangular grids

Let both dimensions be positive and write the side lengths as $2m,2n$, with $m\le n$. Color the cells as on a checkerboard and join cells sharing a side. The maximum size of an independent set containing equally many cells of the two colors is

$$
2mn-2\lceil m/2\rceil.
$$

For example, the maximum is 14 on a $6\times6$ grid and 20 on a $6\times8$ grid. The theorem concerns the ordinary rectangular grid. The periodic variant in the original question has additional edges. [MathOverflow question 141686](https://mathoverflow.net/questions/141686/bipartite-independence-number)

## Upper bound

Tile the grid by $mn$ disjoint $2\times2$ blocks. An independent set occupies at most two cells in each block. A block containing two cells uses one of its two diagonals, so its cells have the same color. Adjacent blocks that both contain two cells must use the same checkerboard color. Call every block containing at most one cell a hole, and let $s$ be the number of holes.

If $s\ge m$, the independent set has at most $2mn-m$ cells. Otherwise choose a block row and a block column without holes. Their union is connected, so every block on this cross uses a common color.

Consider a full block $u$ of the opposite color. Walking along its row to the clean column must encounter a hole $H$. Walking along its column to the clean row must encounter another hole $V$. Of the two holes, $H$ is farther from the clean row. Thus the unordered pair $\{H,V\}$ determines which hole is $H$. The row of $H$ and the column of $V$ together recover $u$. Distinct full blocks of the opposite color therefore yield distinct unordered pairs of holes.

The total number of selected cells of the opposite color is at most $2\binom{s}{2}+s=s^2$. Balance gives at most $2s^2\le2(m-1)^2\le2mn-m$ cells in total. In both cases, the total is even. Rounding the upper bound down to an even integer gives $2mn-2\lceil m/2\rceil$.

## Matching construction

Split the physical grid into two slabs of $n$ columns. Choose one checkerboard color throughout the left slab and the other throughout the right slab. This uses $mn$ cells of each color. In each adjacent pair of physical rows, exactly one edge across the interface would have both endpoints chosen. Retain the left seam vertex in the first $\lfloor m/2\rfloor$ row pairs and the right seam vertex in the next $\lfloor m/2\rfloor$ pairs. Drop both seam vertices in the last row pair if $m$ is odd. All other chosen cells remain. This retains $m(n-1)+\lfloor m/2\rfloor$ cells of each color and attains the bound.

Boris Bukh suggested splitting the grid into opposite checkerboard regions in a comment on the original question. The argument above determines the exact interface loss and proves its optimality. The source also mentions the previously studied hypercube case. [Source discussion](https://mathoverflow.net/questions/141686/bipartite-independence-number) · [Ben Barber’s hypercube paper](https://ajc.maths.uq.edu.au/pdf/52/ajc_v52_p205.pdf)

## Lean files

`CompleteRectangle.lean` is standalone and imports Mathlib. The native proof file imports the corresponding Left to Solve statement. Both express independence using pairs of physical integer coordinates and adjacency by Manhattan distance one.
