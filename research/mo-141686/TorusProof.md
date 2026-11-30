# Balanced independent sets on even rectangular tori

Let the side lengths of a toroidal grid be $2m,2n$, where $1\le m\le n$. The maximum total size of an independent set with equal numbers of both checkerboard colors is $2mn-2m$.

For the lower bound, leave columns $0$ and $n$ empty. Select the even checkerboard vertices in columns 1 through $n-1$ and the odd ones in columns $n+1$ through $2n-1$. Each color contributes $m(n-1)$ vertices.

Suppose a balanced independent set has $B$ vertices of each color and $2B>2mn-2m$. Every row contains at most $n$ occupied vertices, since it is a cycle of length $2n$. If every row fell short by at least one, the total would be at most $2m(n-1)$. Consequently at least one row is full. The same argument on columns applies because $m\le n$. A full cycle must alternate. The checkerboard phases of the full row and the full column agree, since both prescribe whether their intersection is selected.

Translate the two axes to this row and this column, and let $A$ consist of the $B$ selected vertices whose color is opposite to the full axes. None can occur in either full axis. None can occur one step from either axis, since its neighbor on that axis has the occupied color. Cut the torus along these axes. The whole set $A$ and every vertex adjacent to it now lie strictly inside the cut rectangle. In particular, the number of neighbors of $A$ equals the number of neighbors of its lift to the ordinary square lattice.

For a finite nonempty set of one parity in the square lattice, use diagonal coordinates. For a suitable $e\in\{0,1\}$, its points have the form $(u+v+e,u-v)$ for a finite set $F$ of integer pairs. The neighbors of these points are precisely $(u+v+e-1,u-v)$ with $(u,v)$ ranging over $F+\{(0,0),(1,0),(0,1),(1,1)\}$.

Let $a,b$ be the two coordinate projection sizes of $F$. Expanding $F$ one step right adds at least one new point on each of its $b$ occupied horizontal lines. The resulting set meets at least $a+1$ vertical lines. Expanding one step up adds a new point on each of these vertical lines. Thus $|N(A)|\ge B+a+b+1$, while $B\le ab$.

If $a+b\le2m-2$, then $ab\le(m-1)^2$. This contradicts $B>mn-m\ge m^2-m$. Hence $a+b+1\ge2m$. All neighbors lie on the opposite checkerboard parity and are forbidden to the other $B$ selected vertices. There are $2mn$ available vertices on that parity. Therefore $2mn\ge B+|N(A)|\ge2B+2m$, contrary to the assumption.

The source asks for the rectangular and toroidal square grids. Boris Bukh suggested using opposite checkerboard regions for the asymptotic lower bound. Full alternating rows and columns are called bridges in the hard-core model literature. The planar vertex-isoperimetric problem for one parity of the square lattice also has published stronger solutions. [MathOverflow question and comment](https://mathoverflow.net/questions/141686/bipartite-independence-number) · [Nardi, Zocca and Borst on grid bridges and energy barriers](https://doi.org/10.1007/s10955-015-1391-x) · [den Hollander, Nardi and Taati, Example 2.7](https://doi.org/10.1214/18-EJP210)
