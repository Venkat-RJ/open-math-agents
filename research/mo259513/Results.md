# Lattice connectivity in polytopes

For a bounded polytope given by rational halfspaces in any dimension, there is a terminating decision algorithm. In two dimensions the decision takes polynomial time in the binary input length. In variable dimension the problem is PSPACE-complete, even for polytopes in the unit cube. A lattice step changes one standard integer coordinate by one, as in the questioner's example. Empty and singleton sets satisfy the pairwise path condition. [Original question and author's clarification](https://mathoverflow.net/questions/259513/lattice-paths-in-polytopes)

## Decision algorithm from facet inequalities

Start with an integer radius $R=0$. For each coordinate, use rational Fourier–Motzkin elimination to test whether a feasible rational point has that coordinate at least $R+1$ or at most $-R-1$. If any such point exists, increase $R$ and repeat. Boundedness guarantees eventual success. At a successful cutoff, all integral sites lie in the box. Retain exactly the sites satisfying every closed inequality and test connectivity in their finite unit-step graph. If there are no sites, return true.

The project checker accepted both the proposed statement and the full proof staged against it. The latter verifies elimination, the cutoff tests, eventual termination, and correctness for paths anywhere in the original lattice. A separate Lean implementation proves that expanding reached vertices to a fixed point yields the same answer. The author's parallelogram with vertices $(0,0),(5,0),(20,10),(15,10)$ returns true. The diagonal segment joining $(0,0)$ to $(3,3)$ returns false.

## A planar criterion with a short certificate

Fix an integer height $y$. The sites on this row form an interval of integers, so they can all reach one another. Contract each occupied row to a vertex. The only possible edges in the contracted graph join successive heights. A link from $y$ to $y+1$ exists exactly when some integer $x$ belongs to both rows. Consequently, the number of connected components is the number of occupied rows minus the number of links. In particular, every height between the first and last occupied rows must have a link to the next row, excluding the last height itself.

Clear denominators and write each facet as $a x+b y\le c$. Put $D(y)=c-by-\max(b,0)$. A link at $y$ is equivalent to an integer $x$ satisfying $a x\le D(y)$ for every facet. A missing link has one of two finite certificates.

- A facet with $a=0$ has $D(y)<0$.
- Two facets $l,u$, with $a_l<0<a_u$, and an integer $z$ satisfy $D_l(y)<a_l z$ and $D_u(y)<a_u(z+1)$. The lower facet excludes every integer at most $z$. The upper facet excludes every integer at least $z+1$.

For the converse, take the largest lower integer threshold and the smallest upper integer threshold. If no constant constraint fails and the interval is empty, these two thresholds are attained by some pair of facets in the second case. If one side has no threshold, the other side alone permits an integer.

To decide connectivity, first find the lowest and highest *occupied* heights by two-dimensional integer programming. Handle an empty polytope of lattice points immediately. Enumerate single-facet and ordered opposite-sign facet pairs and ask whether either certificate occurs at an integer height from the lowest height up to one less than the highest. Each pair requires an integer program in only $y,z$. Strict inequalities become ordinary integral inequalities after a shift of one. There are at most quadratically many programs in the number of facets. Their coefficients have polynomial bit length. Lenstra's fixed-dimensional integer programming theorem gives polynomial time, even when a direct scan of all heights would be exponentially long. [Lenstra, Mathematics of Operations Research 8 (1983)](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1983i/art.pdf)

## Why variable dimension is harder

For a Boolean formula with three literals per clause, give variable $i$ a coordinate $0\le x_i\le1$. Each integer point of the cube is a truth assignment. For each clause require that the sum of its three literal values is at least one, using $x_i$ for a positive literal and $1-x_i$ for a negative one. Repeated literals cause no problem. Short nonempty clauses can be padded by repeating a literal. Tautologies may be retained.

This is a polynomial-size rational halfspace description, and the lattice graph is isomorphic to the satisfying-assignment graph, with single-bit flips as edges. Lean checks this isomorphism for every formula. Gopalan, Kolaitis, Maneva and Papadimitriou proved PSPACE-completeness of deciding whether the solution graph of a 3-CNF is connected in Lemma 3.6. The same lower bound transfers to these polytopes. Geometric vertices of the polytope may have fractional coordinates. [Gopalan et al., The Connectivity of Boolean Satisfiability](https://arxiv.org/abs/cs/0609072)

For the upper bound, a bounded rational input has a coordinate box whose endpoints have polynomial bit length. To see this, clear denominators by row, take the maximum coefficient magnitude $H\ge1$, and use Cramer's rule on an independent set of tight constraints at each vertex. Each coordinate magnitude is at most $d!H^d$ in dimension $d$. Linear functions attain their extrema at vertices when the bounded polytope is nonempty. Enumerating pairs of sites in this box uses polynomial space. Unit-step reachability in the implicitly described graph also uses polynomial space, by the usual divide-and-conquer reachability algorithm on paths of length at most the number of sites. This proves PSPACE membership. The complexity argument does not require running the cutoff implementation in polynomial space.

## Verification scope

- `Eliminate.lean`, `Solver.lean` and `Trial.lean` verify the general rational halfspace algorithm. `Flood.lean` verifies finite graph search by repeatedly adding neighbors.
- `Planar.lean` proves both directions of the row criterion and the facet certificate for a missing bridge.
- `BooleanCube.lean` proves a graph isomorphism between satisfying assignments and lattice sites. The external complexity theorems and their asymptotic deductions above are written arguments.
- `Examples.lean` executes the verified cutoff on the source example, a square, a disconnected diagonal, and a rational polytope with no lattice points.
- `verify.py` compared all 8,000 row-link tests in 1,000 generated polygons with direct lattice enumeration. The number of connected components agreed in every case. Another 256 Boolean formulas agreed with an independent halfspace encoding.

In a lattice supplied with a basis, the same unit-step convention allows positive and negative basis moves. Applying the inverse basis matrix gives the standard lattice. The computational statement applies when the transformed halfspaces are rational. Diaconis and Sturmfels' work cited by a commenter concerns a prescribed set of moves for entire families of integer fibers. [Original discussion](https://mathoverflow.net/questions/259513/lattice-paths-in-polytopes)
