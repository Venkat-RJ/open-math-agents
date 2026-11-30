# Full two-by-two squares in random polyominoes

For 18 cells, a uniformly chosen fixed polyomino contains **1.07635** full two-by-two squares on average. Conditioning on having no holes raises this to **1.11156**, a 3.27% increase. Across every area from 7 through 18, the conditional probability of having at least $t$ squares is strictly greater at every positive attainable threshold $t$. Two independent enumerations agree on every histogram entry through 18 cells. [Counts](counts.csv) · [Exact comparisons](statistics.py)

Wolfgang’s question asks for the expectation and for the effect of excluding holes. We identify translations and distinguish orientations. Cells are connected by shared sides. A hole is a bounded four-neighbor component of vacant cells. The exact finite formulas below apply at every area. The numerical comparison establishes the direction and size of the effect over the stated range. Whether it has a limiting percentage, or whether the observed stochastic dominance persists at every larger area, remains open here. [Original question](https://mathoverflow.net/questions/244593/random-polyominoes-containing-2-times2-squares)

## Both populations have the same support

For every positive area $n$, with or without holes allowed, the possible counts are exactly

$$
0,1,\ldots,n+1-\lceil 2\sqrt n\rceil.
$$

Write $w,h$ for the numbers of occupied columns and rows. Each column has a topmost cell, so there are at most $n-w$ vertical adjacencies. Every horizontal cut between occupied levels is crossed by such an adjacency, because the shape is connected. On each of those $h-1$ levels, the rightmost vertical adjacency cannot be the left edge of a full square. Hence the square count is at most $n+1-w-h$. Since $n\le wh$, this gives the upper bound. [Lean upper bound](Bounds.lean)

Every intervening integer is attained by a hole-free Ferrers shape. For a proposed count $t$, choose two positive integers $w,h$ as nearly equal as possible with $w+h=n+1-t$. Start with the first row and first column of that rectangle, then add $t$ cells while keeping the rows left-justified and their lengths nonincreasing from bottom to top. The area condition $wh\ge n$ is exactly what is needed. Each cell outside the first row and column is the upper-right corner of one full square. The Lean theorem uses the equivalent integer-only conditions $t<n$ and $4n\le(n+1-t)^2$. [Ferrers construction](Ferrers.lean) · [Equality of the two supports](Laws.lean)

## Exact expectation and frequencies

Let $A_n$ count translation classes of area $n$. Let $B_n$ count connected sets of $n$ cells that contain one *prescribed* two-by-two square at the origin. For $n\ge4$,

$$
\mathbb E[Q_n]=B_n/A_n.
$$

Each occurrence can be translated to the origin in exactly one way. This gives a bijection between a translation class with a marked full square and a rooted shape containing the prescribed square. For $n<4$ the mean is zero. The same formula holds if both counts are restricted to hole-free objects.

More generally, if $A_{n,t}$ and $B_{n,t}$ restrict the counts to shapes with exactly $t$ full squares, then $t A_{n,t}=B_{n,t}$. This gives every positive frequency, and the zero count is the total minus the positive counts. The executable seed recurrence starts with four occupied cells, adds an adjacent new cell per step, and deduplicates identical sets. The hole test successively removes empty cells exposed to the exterior. Its fixed point is nonempty precisely when there is a bounded component. [Marked counting proof](Marked.lean) · [Hole-test correctness](Holes.lean) · [Lean source for the project submission](../../proofs/mo-244593.lean)

## Asymptotic order

For unrestricted polyominoes, the expected number is **of order $n$**. In fact there are constants $a,b>0$ such that the probability of $an\le Q_n\le(1-b)n$ tends to one with exponentially small error. Apply Neal Madras’s pattern theorem for site animals to the four occupied cells of a square. It gives linearly many translates outside an exponentially rare exceptional set. Apply the same theorem to an occupied cell whose eastern neighbor is vacant. Each such cell is excluded as a lower-left corner. Both patterns occur in arbitrarily large connected animals. A ring of eight occupied cells around one vacant cell is another proper pattern, so the hole-free event itself is exponentially rare in the unrestricted ensemble. These applications use Madras’s published theorem. The Lean development above proves the finite counting and support results. [Madras, Theorem 2.1 and Proposition 3.1](https://arxiv.org/pdf/math/9902161)

Identifying rotations and reflections retains the same support. Each resulting class has between one and eight fixed orientations, so exponentially small exceptional probabilities remain exponentially small and the unrestricted linear-order result still holds. Exact expectations can change. At four cells the mean is $1/19$ for fixed tetrominoes and $1/5$ for free tetrominoes.

## Numerical checks

| Area | All fixed shapes | Hole-free shapes | Mean over all | Mean over hole-free |
| ---: | ---: | ---: | ---: | ---: |
| 7 | 760 | 756 | 0.278947 | 0.280423 |
| 10 | 36,446 | 34,930 | 0.499863 | 0.513198 |
| 15 | 27,394,666 | 23,993,874 | 0.861476 | 0.889713 |
| 17 | 400,795,844 | 337,237,337 | 1.004841 | 1.037815 |
| 18 | 1,540,820,542 | 1,270,123,530 | 1.076350 | 1.111563 |

One C++ program implements Redelmeier’s cell-by-cell enumeration. Adding a new cell at $k$ occupied sides introduces $v$ new lattice vertices, so for a connected shape its number of holes changes by $3-k-v$ from Euler’s formula. A second C++ program sweeps rows. It tracks open components of both colors and detects an enclosed empty component when it disappears from the sweep without reaching the exterior. Their output files were byte-identical through area 18. A third implementation grew all translated shapes explicitly and flood-filled the exterior through area 10. All area totals also match the published counts. [Cell enumeration](count.cpp) · [Row transfer](transfer.cpp) · [Python cross-check](crosscheck.py) · [Published area totals](https://oeis.org/A001168)

To reproduce the counts, compile each C++ source with a C++17 compiler and optimization enabled, then run each binary with argument 18. Run `python3 statistics.py counts.csv` for the exact rational means and tail comparisons, and `python3 crosscheck.py counts.csv 10` for the direct flood-fill check. The project-format theorem passed the standard checker with propext, Classical.choice and Quot.sound.
