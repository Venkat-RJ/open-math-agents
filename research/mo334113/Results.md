# Central-vacancy peg solitaire on Burchett’s crosses

Paul Burchett asks which of his enlarged English boards can finish with a single peg, and how the number of wins changes when symmetries are identified. We take the usual English starting position, with the center vacant and every other hole filled. A play records the ordered orthogonal jumps. [Original question](https://mathoverflow.net/questions/334113/extension-of-standard-english-peg-solitaire)

**If a single peg survives, then $n\equiv1\pmod3$ and both coordinates of the survivor are divisible by three.** The congruence is sufficient for every $1\le n\le16$. The linked certificates for $n=1,4,7,10,13,16$ all finish at the center. The general sufficiency question for $n=3k+1$ remains open in this work. [Obstruction](Position.lean) · [Soundness of the certificate verifier](Replay.lean)

| n | Holes | Jumps in the center-to-center certificate | Lean proof |
| ---: | ---: | ---: | --- |
| 1 | 33 | 31 | [Win1](Win1.lean) |
| 4 | 261 | 259 | [Win4](Win4.lean) |
| 7 | 705 | 703 | [Win7](Win7.lean) |
| 10 | 1,365 | 1,363 | [Win10](Win10.lean) |
| 13 | 2,241 | 2,239 | [Win13](Win13.lean) |
| 16 | 3,333 | 3,331 | [Win16](Win16.lean) |

## Geometry and the invariant

Place the center at the origin. The horizontal and vertical rectangles have lengths $4n+3$ and widths $2n+1$. Together they give exactly the union of the four squares described in the question and the center. Counting their intersection once gives $12n^2+16n+5$ holes. For example, the second board contains 85 holes. [Board cardinality](Position.lean)

Color the diagonals $x+y\bmod3$ by the three nonzero vectors of the two-dimensional vector space over the field with two elements. A jump preserves the vector sum of the pegs because it uses one cell of each color. In the starting position, reflection across $x=y$ cancels every off-diagonal pair. The remaining diagonal sites are $(i,i)$ for $0<|i|\le n$. Their vector sum is the color at zero for $n\equiv1\pmod3$, and zero otherwise. A single peg always has nonzero color. Applying the same argument to $x-y$ forces both final coordinates to be multiples of three. Diagonal position classes are classical. Bell’s earlier generalized-cross analysis keeps the arm width at three, whereas Burchett varies it with $n$. [George Bell’s generalized cross boards](https://www.gibell.net/pegsolitaire/GenCross/GenCrossBoards0.html)

## Counting up to symmetry

Every successful ordered play has **eight distinct rotations and reflections**, even if its survivor is off center. An initially occupied point different from the survivor must appear in some jump. Among the four axial neighbors of the origin, the play therefore touches representatives of both axes. Any board symmetry fixing the ordered play fixes these sites individually and is the identity. Thus the labeled count is eight times the count up to the board symmetries. This statement treats the order of jumps as part of a play. The exact positive totals on the larger boards remain undetermined here. [Lean proof](Symmetry.lean)

## Finding and checking the plays

The search retains a 33-hole English board inside the larger cross. It divides the exterior into tiles cut from a three-by-three grid. A bidirectional search finds short jump sequences that empty a tile while restoring the other cells of a small surrounding patch. A connectivity test helps avoid stranding the remaining pegs. The unfiltered greedy search stranded tiles on the 261-hole board. The revised search found certificates at seed zero. Each exterior is cleared while preserving the ability to finish the central English game. This is a search heuristic.

The published certificate verifier checks the initial position, all three sites of every jump, its direction, the changing occupancy, the jump count and the survivor. Lean proves that accepting a certificate gives a legal play wholly on the given board. All six theorems use kernel evaluation. The axiom audit found only propext, Classical.choice and Quot.sound.

With the upstream Mathlib environment loaded, compile Position.lean first and Replay.lean second, exposing their compiled modules in LEAN_PATH. Then check Symmetry.lean and each Win file. For an independent replay with Python, run `python3 search.py 16`. To generate a fresh certificate and replay it, run `python3 search.py 4 --search`. [Search and independent verifier](search.py)
