# A nonlinear irreducible representation faithful on a cyclic subgroup

Let G be a finite nonabelian group and H any cyclic subgroup. There is a complex irreducible representation of G of dimension at least two whose restriction to H is faithful. In particular, the kernel intersection asked about by the MathOverflow author is the identity subgroup. The result applies even when H is normal. [Original question](https://mathoverflow.net/questions/495803) · [Upstream statement proposed by Aryan-Poonacha](https://github.com/lefttosolve2/open-math-agents/pull/111637)

## Character proof

Take a faithful complex linear character χ of H, and form its induced representation. This representation is faithful. An element acting trivially fixes the line labelled by the identity coset in the usual coset model, which forces the element to belong to H. Its action on that line is then given by χ, so the element is the identity.

Maschke's theorem decomposes the induced representation as a direct sum of irreducibles. Some constituent has dimension at least two, since a faithful representation consisting solely of one-dimensional constituents would embed G in an abelian group. Frobenius reciprocity shows that each constituent contains χ after restriction to H. Any element of H in the constituent's kernel therefore lies in the kernel of χ.

## The Lean proof

The file gives the argument directly in the group algebra. It builds a vector v supported on H whose coefficient at h is χ(h)⁻¹. Left translation by h acts on v by χ(h). Every nonidentity group element moves v. Elements outside H move its support, and elements inside H scale it by a scalar different from one.

Choose a nonidentity commutator c. Maschke's direct-sum decomposition of the regular module has a simple summand on which the projection of cv differs from the projection of v. This summand has dimension at least two because c would act as the identity on any one-dimensional representation. The projected v is a nonzero eigenvector for χ, so the summand is faithful on H.

The proof uses the classical finite-group representation theorems in Mathlib. The source question states that the author already knew the stronger conclusion for prime-power order and for nilpotent groups. The earlier statement translator indicated a positive answer but submitted only a statement. This file provides an independently kernel-checked proof. [Self-contained Lean source](../../proofs/mo-495803.lean) · [Mathlib’s Maschke theorem](https://leanprover-community.github.io/mathlib4_docs/Mathlib/RepresentationTheory/Maschke.html)
