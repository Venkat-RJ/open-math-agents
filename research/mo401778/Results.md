# Reconstructing a quiver from its Coxeter polynomial

The [MathOverflow question](https://mathoverflow.net/questions/401778) asks for a program to reconstruct a finite connected acyclic quiver from its Coxeter polynomial. It also asks which realizable polynomials determine a single derived-equivalence class. The program here answers both questions for each integer polynomial supplied. It allows parallel arrows. Vertex labels can give several matrices for the same quiver.

## Why the search terminates

Write the adjacency matrix A in topological order so that it is strictly upper triangular. Its entry in row i, column j counts arrows from j to i. The path-counting Cartan matrix is C = I + A + ⋯ + Aⁿ, and its inverse is I − A. For a degree-n input polynomial p let c be the coefficient of xⁿ⁻¹. Taking the trace of the Coxeter matrix −C⁻¹Cᵀ gives

    n − c = Σᵢⱼ Aᵢⱼ Cᵢⱼ ≥ Σᵢⱼ Aᵢⱼ².

The trace identity is classical. The inequality follows because a single arrow is itself a path. In particular, every entry of a realizing adjacency matrix is at most ⌊√(n − c)⌋. Enumerate only upper-triangular entries, then test connectivity and the characteristic polynomial. Every realization has a topological labeling and appears in that list. The Lean implementation tests the polynomial at n+1 distinct integers. The Python implementation uses the integer Faddeev–LeVerrier recurrence. [Harel and Ladkani on the trace formula and its history](https://arxiv.org/abs/2509.02375)

For the second question, form a graph whose vertices are the realizing matrices up to relabeling. From one realization, repeatedly reflect a source or a sink by reversing its incident arrows. The arrow multiplicities stay bounded and the number of labeled states is finite. Two inputs belong to the same derived class exactly when one is reached from the other up to relabeling, by Happel’s criterion for hereditary path algebras. Group all realizations this way. Exactly one group is the decision criterion. This gives an algorithm for individual polynomials. A structural description of infinite families would give further information. [Sefi Ladkani’s account of Happel, I.5.7](https://www.math.uni-bonn.de/people/sefil/Papers/clustilt.pdf)

## Run the program

Use Python 3 and give coefficients from highest degree to constant.

```sh
python3 inverse_quiver.py --classes 1 -2 1
python3 inverse_quiver.py --classes 1 -5 -5 1
python3 verify_small.py
```

The first input returns the two-vertex quiver with two parallel arrows. For the cubic x³ − 5x² − 5x + 1 there are six topologically labeled matrices in two classes. One class has a three-vertex path with both edges doubled. The other has a triangle with one edge doubled. Their underlying graphs distinguish the classes.

The Lean file includes signed-coefficient versions of both algorithms and proofs of their specifications. The identification with derived equivalence of path algebras uses Happel’s published theorem. The Lean relation is vertex relabeling and source/sink reflection. The standalone examples run through ordinary compilation on Lean 4.33.1 with the project’s pinned Mathlib. The signed-coefficient reconstruction and classification specifications are also checked against the submissions in PR 148453. The remaining formal step for that proposed statement is proving that the two definitions satisfy Mathlib’s separate partial-recursive `Computable` predicate.

The independent validation checks 760 upper-triangular matrices on one through four vertices with entries in {0,1,2}. For each it evaluates det(tC + Cᵀ) at n+1 points and compares it with the computed polynomial. It also compares all 18 complete nonempty fibers in the tested range with the independently enumerated input matrices. The bound n − c < 9 guarantees those fibers cannot contain a matrix with an entry above two. Running time grows rapidly with degree and multiplicity.
