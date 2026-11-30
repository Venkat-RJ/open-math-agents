# Perfect matchings of order a power of two

For a nonempty simple bipartite graph, let \(T_{n,g}\) be the smallest size of either color class among genus-\(g\) graphs having exactly \(2^n\) perfect matchings. We use orientable genus and the convention \(T_{0,0}=1\) from the question. Turbo asked for a formula and suggested fixed positive constants bounding \(T_{n,g}\) above and below by constant multiples of \(n/\log g\). [Original question and Fedor Petrov’s comment](https://mathoverflow.net/questions/273408)

We obtain

\[
T_{n,0}=n+1,\qquad
T_{n,g}>n-2g,\qquad
T_{n,g}\le n+O(1+\sqrt g).
\]

In particular, \(T_{n,g}/n\to1\) whenever \(g=o(n)\), including each fixed genus. For any positive \(c\), choose a fixed \(g\) with \(c\log g>4\). Then arbitrarily large exponents violate the proposed upper bound \(T_{n,g}<n/(c\log g)\). The exact values for general positive genus remain open here.

## The planar extremizer

Take consecutive layers of sizes \(1,2,\ldots,2,1\) with \(n\) layers of size two. Put every possible edge between successive layers. Both color classes have size \(n+1\). Exactly one matched edge crosses each cut between consecutive layers. This follows inductively from the first singleton and the fact that every interior layer has two vertices. At each interior layer choose which vertex is matched to the preceding layer. These \(n\) binary choices determine the matching bijectively.

There is a straight-line drawing. Put each layer at antipodal points of radius \(i+1\), alternating horizontal and vertical axes, and use one endpoint for each singleton. An interior point at parameter \(0<u<1\) along an edge going from layer \(i\) to \(i+1\) has taxicab radius \(i+1+u\). Its open quadrant determines both endpoint signs. Consequently two edge interiors meet only on the same edge, and no graph vertex lies inside an edge.

For the opposite inequality, Behmaram and Friedland proved a strict bound of \(2^{|V|/2}\) for planar graphs of facial girth at least four. Equivalently, give a plane bipartite graph its Kasteleyn signing, apply Hadamard’s determinant inequality and use the strict planar edge budget. Single-edge components have one matching and can be removed or treated separately. Thus \(2^n<2^T\). The kernel checks the attaining construction, its cardinality and its crossing-free drawing. The cited planar determinant bound supplies the converse. [Behmaram and Friedland, Theorems 3 and 6](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i1p64/pdf/)

## An elementary disproof at arbitrary genus

In a cellular bipartite embedding with \(C\) components, write \(E,F\) for the edge and face counts. Every face traverses an even number of darts. A two-dart face of a simple bipartite graph traverses an isolated edge twice, so there are at most \(C\) of them. Hence \(2F\le E+C\). Euler’s identity \(2T+F+2g=E+2C\) gives

\[
E+3C\le4T+4g.
\]

This argument allows bridges and disconnected inputs. In the Lean rotation system a positive half-dart is a left-to-right edge. Faces are the cycles of the product of the two vertex rotations. A singleton cycle fixes the edge under both rotations, so it occupies a whole component.

Let \(d_i\) be the left degrees. Following Petrov’s planar counting argument, a matching injects into the product of the neighbor sets. For every integer \(d\ge0\),

\[
d\le\frac{1024}{625}\left(\frac54\right)^d.
\]

Equality holds at four and five. Multiplying over the left vertices and using their degree sum gives

\[
\#M\le4^T(5/4)^{4g}\le 2^{2T+2g}.
\]

Thus \(n\le2T+2g\), which alone refutes the proposed uniform upper bound. All results in this section are kernel-checked. [Petrov’s original planar argument](https://mathoverflow.net/questions/273408)

## Sharp asymptotics at fixed and sublinear genus

Cimasoni and Reshetikhin express the surface partition function as \(2^{-g}\) times a signed sum of \(4^g\) Pfaffians. In the bipartite case each is, up to sign, the determinant of a signed biadjacency matrix. Hadamard gives

\[
(\#M)^2\le 4^g\prod_i d_i.
\]

The same inequality applies componentwise to a disconnected minimum-genus embedding. Since a graph with a perfect matching and \(T>0\) has a component, the edge budget is strict at \(4T+4g\). The preceding degree estimate now gives \((\#M)^2<4^{T+2g}\), hence \(n<T+2g\). Lean checks this implication from the displayed surface inequality. The surface Pfaffian and Hadamard theorems are cited mathematical inputs. [Cimasoni and Reshetikhin, Theorem 5.3](https://www.unige.ch/~cimasoni/spinI.pdf)

For an upper bound at **exact** positive genus, write \(g=k^2+r\), with \(k=\lfloor\sqrt g\rfloor\) and \(0\le r\le 2k\). Take \(K_{2k+2,2k+2}\), of genus \(k^2\). If \(r>0\), adjoin \(K_{3,4r+2}\), of genus \(r\). The genus formula is \(\lceil(a-2)(b-2)/4\rceil\) for \(K_{a,b}\), and orientable genus adds over components. Attach a private leaf to every core vertex. All pendant edges are forced, giving exactly one perfect matching and the same genus. The resulting two color classes each have at most \(4k+4+4r+5\le12k+9\) vertices. Add the planar chain, giving \(T_{n,g}\le n+12\lfloor\sqrt g\rfloor+10\). If connected graphs are required, join the balanced components by bridges forming a tree. Each bridge separates two unions of balanced components and cannot occur in a perfect matching. These genus constructions are mathematical deductions in this note. [Complete bipartite genus](https://www.sciencedirect.com/science/article/pii/0095895678900734) · [Additivity of orientable genus](https://doi.org/10.1090/S0002-9904-1962-10847-7)

Containment in the complete bipartite graph gives a complementary bound when genus is large. For \(g>1\), the genus formula gives \(g\le\lceil(T-2)^2/4\rceil\), so \(T>2+2\sqrt{g-1}\). Together with the construction, this gives \(T_{n,g}=\Theta(\sqrt g)\) whenever \(n=O(\sqrt g)\). The intermediate regime is a separate extremal question.

## Lean files

`Complete.lean` includes the rotation-system bound, the elementary disproof, the explicit graph family, the matching bijection and the nonintersection proof. `Statement.lean` and `PendingDisproof.lean` target the fixed-constant conjecture in the final sentence of the source. `sharp_exponent_of_surface_bound` takes the published surface determinant estimate as an explicit hypothesis.
