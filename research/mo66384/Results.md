# Minimum edges in diameter-two graphs of degree at most four

Let e(n) be the fewest edges in a simple undirected graph on n vertices with diameter exactly two and maximum degree at most four.

| Vertices | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Minimum edges | 2 | 3 | 4 | 7 | 9 | 11 | 14 | 15 | 18 | 21 | 24 | 28 | 30 |

The theorem `practical_table` in `VerifiedTable.lean` gives each edge count, a graph attaining it, and a proof that every competing graph has at least as many edges. Lean checked the entire table with propext, Classical.choice and Quot.sound. A separate enumeration reproduced every minimum. The three counting arguments below cover the orders where the basic degree-sum inequalities are insufficient.

The MathOverflow question reports a search through order eight. The degree cap follows the usual definition of the extremal function e(n, k, 2). At order ten, the Petersen graph has fifteen edges and maximum degree three. Requiring maximum degree *equal* to four at order ten raises the minimum to sixteen. Adding any missing edge to the Petersen graph achieves it, and any ten-vertex candidate with fifteen edges must have degree three everywhere by the two-step bound. [MathOverflow 66384](https://mathoverflow.net/questions/66384) · [Fan Chung, section 3](https://fanchung.ucsd.edu/mypaps/fanpap/85docn.PDF)

## Finding a minimum graph for any order and degree bound

The theorem `SparseGraphSearch.whole` in `Complete.lean` proves that the finder works for every pair of natural numbers n and D, and returns the tabulated optimum when D = 4 and 3 ≤ n ≤ 15. The file runs with Mathlib alone.

The finder examines integer codes from zero through 2^(n²) − 1. Bit u·n + v represents the potential edge between u and v when u < v. For each code, it checks the degree cap, verifies that each pair has distance at most two, and requires a distinct nonadjacent pair to ensure that the diameter is exactly two. It retains a passing code with the smallest degree sum. Every simple graph on n labeled vertices has such a code, and the degree sum is twice the edge count. The finder returns zero precisely when no graph qualifies. Otherwise it returns one plus a code for a minimum graph.

The proof establishes computability and optimality. The algorithm has an exponential search space and is intended as a reference implementation. The degree-four values use explicit witnesses and counting arguments rather than running this search. The question and the cited survey do not establish whether these particular sharp values were previously published.

## Counting two-step paths

Write N(u) for the neighbors of u. Apart from u, a first step to a neighbor w can cover w and at most deg(w) − 1 further vertices. Consequently n − 1 is at most the sum of the degrees of the neighbors of u, and this sum is at most 4 deg(u). Equality in the first inequality gives every vertex other than u exactly one possible first step along a path of length at most two. Summing over u shows that n(n − 1) is at most the sum of the squared degrees.

For n = 9, suppose there are at most thirteen edges. Every degree is 2, 3, or 4. Let x,y,z count vertices of each degree, in that order. The degree sum gives x ≥ z+1. Every degree-two vertex has two degree-four neighbors and attains equality in the two-step bound. The neighbor pairs of distinct degree-two vertices are distinct and meet in one vertex. Their endpoints have distance at most two, and two shared neighbors would violate equality. A family of pairwise intersecting two-element subsets on z vertices has at most z members. Indeed, if there are two different edges sharing a vertex, then either every edge contains that vertex or the family consists of edges of the triangle on the three endpoints. This contradicts x>z.

For n = 12, suppose there are at most twenty edges. All degrees are 3 or 4. If z vertices have degree four, the degree sum gives z ≤ 4. Each vertex of degree three must have at least two degree-four neighbors to reach the other eleven vertices. Counting incidences gives 2(12-z) ≤ 4z, hence z = 4. Equality forces every degree-three vertex to have exactly two degree-four neighbors, and its third neighbor has degree three. Its neighbor degrees sum to eleven, so it attains equality in the two-step bound. Two different degree-three vertices cannot have the same degree-four neighbor pair. The eight degree-three vertices would therefore need eight distinct pairs drawn from four vertices, which have only six pairs.

For n = 13, suppose there are at most twenty-three edges. Again all degrees are 3 or 4. If x vertices have degree three, the degree sum gives x ≥ 6 and x even. Each degree-three vertex must have three degree-four neighbors, giving 3x ≤ 4(13-x) and hence x = 6. There are seven degree-four vertices. Each degree-three vertex attains equality in the two-step bound. The three pairs among its three neighbors cannot be adjacent pairs, and two different triples cannot contain the same pair. Thus at least eighteen of the twenty-one pairs of degree-four vertices are nonedges. However, the seven degree-four vertices need twenty-eight incidences, eighteen of which go to degree-three vertices, leaving five edges between degree-four vertices. Only three such edges are available.

## Reproducing the enumeration

Compile the C++ graph6 checker and run the Python script with the path to nauty 2.9.3's `geng`.

```sh
c++ -O3 -std=c++17 check_graph6.cpp -o check_graph6
python3 enumerate.py /path/to/geng ./check_graph6 3 4 5 6 7 8 9 10 11 12 13 14 15
```

The generator visits each connected, unlabeled graph with the prescribed edge count and degree bounds. The checker decodes every graph independently and verifies its edge count, maximum degree, and exact diameter. The outer loop starts from the handshaking and two-step lower bounds and stops after the first edge count admitting a witness. The output gives the order, edge count, graphs tested, qualifying graphs and a graph6 witness. At order fifteen it tests 805,491 connected 4-regular graphs and finds one qualifying graph, in agreement with Szádóczki's independent census. [nauty and Traces](https://pallini.di.uniroma1.it/) · [Szádóczki, section 2.3](https://phd.lib.uni-corvinus.hu/1368/1/SzadoczkiZsombor_dhu.pdf)
