# The displayed pair-exchange presentation in MO 258512

The formula for degree two in the question uses the exchange relation xy + qyx = 0, where q is nonzero. Under that convention, this classification applies for every field and all allowed higher permutation relations. [Original question](https://mathoverflow.net/questions/258512)

* Every unordered pair of distinct generators must occur in a quadratic exchange.
* Choose one exchange for each pair. Sort words using these exchanges. Every other defining permutation relation must have coefficient zero after its two words are sorted.

These conditions are necessary and sufficient for the quotient to be finite dimensional, local and self-injective.

If a pair x,y has no exchange, set every other letter to zero. The image is the free algebra on x,y with just the two pure-power relations. No higher relation survives since it uses at least three distinct letters. Every alternating word (xy)^j survives and these words are linearly independent. Thus the original algebra is infinite dimensional.

With all exchanges present, the selected exchanges and the pure powers give a quantum complete intersection. Its ordered monomials have exponents 0 ≤ eᵢ < nᵢ. Sorting changes a coefficient by the product of the corresponding pair scalars over inversions. In particular, the coefficient is independent of sorting order. Multiplication of basis elements either adds exponents with nonzero coefficient or vanishes when an exponent reaches its bound. This is the usual PBW description of quantum complete intersections. [Bergh and Oppermann](https://opperman.folk.ntnu.no/RepDimQuantumCI.pdf)

Every supplementary permutation relation becomes a scalar times one squarefree mixed ordered monomial. A nonzero scalar deletes that monomial and all its multiples. The surviving exponent vectors form an order ideal in the original box and include every pure axis up to its original bound. Multiplication by one generator shifts live exponent vectors in that coordinate with nonzero coefficients. Two distinct input monomials cannot cancel under this shift. The left socle therefore has a basis consisting of the maximal surviving exponent vectors. If it is simple, it has one maximal element. All maximal pure powers must lie below it, forcing the top corner of the original box to survive. Downward closure then gives the entire box. Conversely, when all supplementary relations vanish, the full quantum complete intersection has one top monomial generating its socle and the nonzero products with complementary exponents give a nondegenerate Frobenius pairing.

The final sentence defining the relation data also allows an r-permutation at r = 2. If that is intended to include identity permutations, it permits arbitrary individual forbidden pairs via xy + qxy = 0. The displayed exchange-only classification does not cover that reading. For instance, over the rationals take x²=y²=z²=0, allow only the three directed adjacencies xy, yz, zx, and identify xyz=yzx=zxy. Every word of length four vanishes by replacing its first three letters by a cyclic rotation that ends with the fourth letter. The resulting algebra has basis 1,x,y,z,xy,yz,zx,c, where c=xyz. Its socle is spanned by c. It is a finite-dimensional local Frobenius algebra although it has no nontrivial pairwise exchange. This example distinguishes the readings.

The Lean file verifies the two finite-order-ideal lemmas. The algebra presentation, PBW reduction and the three-generator example are written arguments.

Lean 4.33.1 checked both combinatorial lemmas with only standard axioms. [Lean proof](Monomials.lean#L11)
