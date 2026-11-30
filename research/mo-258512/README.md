# Permutation relations in quantum complete intersections

Mare asks which generator powers, two-letter swaps and higher permutation relations give a finite-dimensional local algebra with a one-dimensional socle. For the displayed swap presentation, the following test is necessary and sufficient. [Original question](https://mathoverflow.net/questions/258512)

1. Every unordered pair of different generators has a scalar swap relation.
2. After using those swaps to put both sides of each higher relation in the same order, their coefficients agree.

The exponents of the generator power relations may be arbitrary integers at least two, and the base field is arbitrary. The familiar quantum complete intersection obtained when these conditions hold is a classical Frobenius algebra. [Bergh and Oppermann](https://arxiv.org/abs/0710.2606)

## Why these two checks work

If generators x and y have no swap relation, send x to the elementary matrix E₁₂, y to E₂₁, and all other generators to zero. All generator power relations hold. Any higher permutation relation has at least three distinct letters, so both sides vanish. But every positive power of xy maps to E₁₁. No bound on the lengths of surviving words exists.

Now suppose every pair has a swap. Choose units sᵢⱼ so that xᵢxⱼ = (sᵢⱼ/sⱼᵢ)xⱼxᵢ. For a word w define c(w) as the product of sᵢⱼ over ordered pairs of letter positions with the earlier letter i and the later letter j. The corrected word c(w)⁻¹w is unchanged by permuting the letters. Consequently a proposed relation u = λv is redundant when c(u) = λc(v). When the coefficients differ, the relation forces the entire exponent monomial to vanish.

Consider the box of exponents 0 ≤ aᵢ < dᵢ, where xᵢᵈⁱ = 0. For each inconsistent higher relation, remove the exponents that are positive on every letter in its support. The ordered monomials indexed by the remaining exponents form a basis of the actual quotient of the free associative algebra. The dimension of its left socle is **exactly the number of coordinatewise maximal surviving exponent vectors**. If no support is removed the unique maximum is the top corner.

Every pure axis still reaches its original height because each forbidden support contains at least two distinct variables. In a finite down-set with a unique maximal vector, that vector dominates every axis endpoint. It must therefore be the top corner of the entire box. Any genuine forbidden support removes that corner. Thus even one nonredundant higher relation makes the socle dimension at least two.

For example, start from three commuting square-zero generators in characteristic different from two and impose xyz = −zyx. The top monomial dies. The resulting seven-dimensional algebra has the three-dimensional socle spanned by xy, xz and yz.

## Reading the degree-two rule

The displayed rule in the question exchanges two different letters. The prose following it also speaks of an arbitrary permutation. Allowing the identity in degree two permits the additional input xy = λxy, which can kill just one ordering when λ differs from 1. Such an input can give further Frobenius algebras.

Here is an eight-dimensional example over the rationals. For three square-zero generators X,Y,Z, kill YX, ZY and XZ, and identify XYZ = YZX = ZXY. A basis is 1, X, Y, Z, XY, YZ, ZX, T, where T denotes the common cubic. Words that avoid the zero pairs follow the directed cycle. A length-four word such as XYZX equals ZXYX and vanishes, and the other two starting positions follow by cyclic relabeling. The multiplication table on those eight monomials realizes the relations and is associative, proving that the stated basis survives. The coefficient of T in a product defines a symmetric nondegenerate pairing. In particular X pairs with YZ, Y with ZX, and Z with XY. The Lean file also verifies the eight-element table, the products of four generators, and the pairing.

## Lean verification

The proof constructs the presented algebra with Lean's quotient of the free algebra. It constructs explicit linear operators on the surviving exponent vectors, proves that the ordered monomials form a basis, and transfers the simultaneous kernel of left multiplication back to the original quotient. This proves both directions of the test for the displayed presentation. The separate eight-dimensional example illustrates why the two-letter input convention matters.
