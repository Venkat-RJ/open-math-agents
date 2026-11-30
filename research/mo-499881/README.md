# When recoupling with equal outside factors is an involution

Ian Gershon Teixeira asks about the recoupling map for three unitary representations whose first and third factors coincide. There are two possible identifications of its domain and codomain. They give different answers. [Original question](https://mathoverflow.net/questions/499881) · [Author’s crosspost](https://math.stackexchange.com/questions/5092483)

Write A and B for the two representations. Reassociation α takes (A⊗B)⊗A to A⊗(B⊗A). The symmetric tensor structure gives a second isomorphism J between those spaces, taking (a⊗b)⊗c to c⊗(b⊗a). Then J⁻¹α takes (a⊗b)⊗c to (c⊗b)⊗a. Applying it twice gives the identity. It commutes with g acting on each factor, so it restricts to the multiplicity space Hom_G(M,(A⊗B)⊗A) by postcomposition. Conjugating by any decomposition of that space yields the same involution in left-channel coordinates. Finite multiplicities of any size are allowed, including the adjoint representation of SU(3).

For independently chosen orthonormal bases of the left and right fusion channels, the bare numerical square can instead be −1. Take G=U(1), its one-dimensional characters z↦z^a, and outside labels 1,2,1 with output label 4. In the fusion a,b→a+b use the linear isometry whose value on elementary tensors x⊗y is γ(a,b)xy, where γ(1,2)=i and all other γ are 1. The two compositions have values ixyz and xyz. The recoupling coefficient is consequently i or −i according to the direction used for the change of coordinates, with square −1 in both cases. The one altered phase preserves unitarity and respects the unit object. Each fusion is equivariant because z^(a+b)=z^a z^b.

Thus the symmetry-compatible identification answers the intrinsic question affirmatively. An unfixed numerical identification does not force the result, even with distinct one-dimensional channels. In particular an SU(3) example is unnecessary for the coordinate issue.

Lean 4.33.1 checked each of seventeen audited theorems with only standard axioms. [Lean proof](Recoupling.lean#L182)
