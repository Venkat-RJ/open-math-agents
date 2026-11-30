# Partitioning a finite irreducible orbit into bases

Gjergji Zaimi asked whether the orbit of a sufficiently generic vector in a finite complex irreducible representation can be partitioned into bases. The answer is yes for every nonzero vector. The orbit is indexed by group elements, as the author clarified in the comments. Distinct indices may give equal vectors. [Original question](https://mathoverflow.net/questions/253135)

Let the representation have dimension d and the group have order n. The formal theorem gives a function from the group to n/d colors. The vectors indexed by each color form a basis.

## Argument

1. The linear span of the orbit is invariant. A nonzero vector in an irreducible representation therefore has a spanning orbit. Select d group indices B giving a basis.
2. Let S be any set of group indices and r(S) the dimension of the span of its vectors. For every g, the vectors indexed by S intersected with gB form an independent family in this span. The intersection has at most r(S) elements.
3. Sum over the group. Every index of S occurs in exactly d translates, counted with multiplicity. Hence d times the size of S is at most n times r(S).
4. Frobenius's degree-divisibility theorem gives an integer k = n/d. The preceding inequality is the matroid partition criterion for k independent sets. Their total size is kd and none contains more than d indices. Each has exactly d and therefore spans.

The proof also treats a representation over any field when d divides n. The degree-divisibility step in the complex theorem uses character theory. The argument does not give an independent combinatorial proof of divisibility.

## Lean and attribution

The complete file includes the finite matroid partition theorem, the double count, the vector-space and group-action arguments, and an adaptation of the ATLAS Lean proof of Frobenius's theorem. It compiles with Lean 4.33.1 and the Left to Solve mathlib pin. The public contribution is the formal answer and its orbit-specific proof. The partition and divisibility theorems are classical.

- Gjergji Zaimi posed the question. Darij Grinberg raised the multiplicity issue, and the author confirmed the interpretation. [Source discussion](https://mathoverflow.net/questions/253135)
- The independent-set partition criterion goes back to Rado and Horn for vectors and to Edmonds for matroids. The proof here handles different rank functions for different colors by restricting to tight sets and contracting them. [Edmonds, 1965](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn1-2p67_A1b.pdf) · [Edmonds and Fulkerson, 1965](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn3p147_A1b.pdf)
- The finite-frame literature gives related decompositions through the Rado-Horn theorem. The translate count used here applies over general fields and needs no inner product. [Casazza and Speegle, *Spanning and Independence Properties of Finite Frames*](https://math.slu.edu/~speegle/papers/20_75.pdf)
- The Frobenius formalization belongs to Meta Platforms, Inc. and affiliates. We ported the ATLAS implementation to the project mathlib pin and supplied the missing integral-character lemma for an algebraically closed field. The license is included in this directory. [ATLAS source and exact revision](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/MathlibExt/RepresentationTheory/IrreducibleDimension.lean)
