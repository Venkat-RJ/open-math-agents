# Twelve freely rotatable equilateral triangles

Twelve signed-edge equilateral triangles tile the plane, and every such edge-to-edge tiling has no nonzero translation period. This improves the 18-piece example in Andrew Bayly’s question. The smallest possible number is still unknown. The construction uses the aperiodic hexagon theorem of James J. Walton and Michael F. Whittaker. [Original question](https://mathoverflow.net/questions/512428) · [Walton and Whittaker, Figure 1 and Theorem 1.1](https://doi.org/10.1017/S1474748021000517)

## The tiles

Read each row clockwise around one unit equilateral triangle. Rotations are allowed. On a shared edge the two integers must sum to zero.

| First edge | Second edge | Third edge |
|---:|---:|---:|
| 3 | −2 | −4 |
| 3 | −1 | −4 |
| 4 | −2 | −5 |
| 4 | −1 | −7 |
| 5 | 1 | −6 |
| 6 | −2 | −7 |
| 6 | −1 | −7 |
| 6 | 1 | −3 |
| 7 | 2 | −8 |
| 8 | −2 | −5 |
| 8 | −1 | −5 |
| 8 | 2 | −3 |

## Which hexagons these triangles encode

The two edges of absolute value at least 3 meet at a distinguished corner of every triangle. Picture this corner at the center of a regular unit-side hexagon. Reading the triangle clockwise gives an outward radius labeled +s, the rim edge labeled z and the returning radius labeled −t. Record that sector as a transition from s to t with rim label z.

The possible six-sector boundary sequences are shown below. Move clockwise from the top in each of the two reference orientations.

| Boundary data | First | Second | Third | Fourth | Fifth | Sixth |
|---|---:|---:|---:|---:|---:|---:|
| A, radial label at start of each sector | 3 | 4 | 5 | 6 | 7 | 8 |
| A, possible rim labels | −1 or −2 | −2 | 1 | −1 or −2 | 2 | 2 |
| B, radial label at start of each sector | 8 | 5 | 6 | 3 | 4 | 7 |
| B, possible rim labels | −1 or −2 | 1 | 1 | −1 or −2 | −1 | 2 |

![The two sector rings, showing radial keys and signed rim options](hexagons.png)

Path A returns from 8 to 3. Path B returns from 7 to 8. Their shared transitions give the twelve rows above. The following finite check accounts for every other way the radial labels might close. There are 208 directed walks with six steps when the starting radial label ranges from 3 to 8. Exactly 48 return to their initial label. They yield 48 distinct rim words. These are precisely the six cyclic shifts of the eight words in the two displayed templates, with four independent wildcard combinations per template. This uniquely recovers the physical orientation and chirality from a ring.

The enumeration starts with one empty word per radial state. Each step from current label s with word w appends z for every listed transition (s,z,t) and continues from t. After six steps it retains precisely the entries whose final state equals their initial state. The eight template words and their six shifts can be generated independently. [Executable enumeration](verify.py) · [Lean proof](Complete.lean)

We now recover the decorations in Walton and Whittaker’s Figure 1. Their first rule, R1, says that the black lines on two adjacent hexagons meet continuously. On each edge the line meets a fixed distance from the midpoint, in one of two directions. Traverse the boundary clockwise, and write o = + if the intersection is towards the end of the edge and o = − if it is towards the start. The same physical crossing requires opposite values of o on the two incident hexagons.

Their second rule, R2, applies when **both** incident edges carry clockwise arrows. Their charges must then be opposite. Call an edge active if it has a clockwise arrow, including one bearing both directions. On an active edge keep the displayed charge c. On an inactive edge allow either auxiliary charge c. This lets matched edges always carry opposite auxiliary charges. An inactive edge adjacent to an active edge takes its opposite charge. When both are inactive, each can use its own o, which has opposite signs on the two sides.

Encode (o,c) by the signed integer with sign o and magnitude 1 when o = c, or 2 otherwise. Two such integers sum to zero exactly when both the offsets and the auxiliary charges are opposite.

In Figure 1, begin at the top vertex and traverse the six sides clockwise, starting with the upper right side. The offset signs, active flags, and displayed charges are

| Figure 1 | First | Second | Third | Fourth | Fifth | Sixth |
|---|---:|---:|---:|---:|---:|---:|
| Offset | − | − | + | − | + | + |
| Clockwise arrow present | no | yes | yes | no | yes | yes |
| Printed charge | + | + | + | − | − | − |

This gives template A. Reflect the drawn hexagon across its vertical axis. Its black-line drawing is symmetric in this axis. Reflection reverses arrow direction, and moving the reflected charges to their new positions interchanges the signs in the displayed row. The two edges bearing only counterclockwise arrows end up at the same positions as before. Rotating this reflected hexagon through 180 degrees now gives template B. These are exactly the two physical chiralities permitted by Walton and Whittaker. All their rotations are available. [Figure 1 and matching rules](https://arxiv.org/abs/1907.10139)

## Why a tiling exists and every tiling is aperiodic

By Theorem 1.1 of Walton and Whittaker, a legal tiling by these hexagons exists. Subdivide each hexagon into six sectors. Give each shared rim its pair of opposite auxiliary charges by the rule above. The resulting triangles all appear in the table. Their radial labels match by the state sequence, and their rim labels match by R1 and R2. This yields a tiling by the twelve triangles.

Conversely, take any legal edge-to-edge tiling by the freely rotated triangles. Across a radial edge the neighboring triangle must present the opposite radial label. Because the triples occur in clockwise order, a returning radius on one triangle meets an outgoing radius whose start is the same distinguished corner. Moving around that corner therefore passes through six legal transitions. Six angles of 60 degrees fill the neighborhood, and the sixth transition closes against the first. The closed-walk check above shows that the ring has one of the allowed A or B rim words in a unique orientation. This recovers one complete unit-side hexagon.

Every triangle has exactly one distinguished corner. Thus these rings partition all the triangles. A rim edge can meet only another rim edge, and the two auxiliary charges and offsets decoded there obey R1 and R2. The resulting hexagons form a legal Walton–Whittaker tiling. Their chirality and orientation are determined by the six-sector ring. In particular, translating the triangle tiling translates its decoded hexagon tiling. A nonzero translation preserving the triangle tiling would preserve a legal decorated hexagon tiling, contrary to their Theorem 1.1. [Published aperiodicity theorem](https://doi.org/10.1017/S1474748021000517)

## Lean files

[Complete.lean](Complete.lean) certifies the twelve signed triples, the charge rule, all closed six-sector boundary words, both directions of the lattice construction and preservation of nonzero translation periods. The final theorem assumes just existence and aperiodicity for the original Walton–Whittaker hexagon in exact axial coordinates. Those two clauses are established in their published Theorem 1.1. A formal Lean proof of that prior theorem remains open here.

[ForcedPeriod.lean](ForcedPeriod.lean) gives a separate obstruction to improving the original Wang construction. For each of the three published aperiodic 11-tile Jeandel–Rao sets, every direct fixed-diagonal split with separate left-half and right-half types that allows all original Wang tiles and uses at most 17 halves also allows a doubly periodic tiling. The fundamental rectangles have sizes 3 × 5, 3 × 5 and 3 × 15. [Jeandel and Rao](https://doi.org/10.19086/aic.18614)
