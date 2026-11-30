import Mathlib

/-!
# A residual condition for triangularizing a matrix over a complete local ring

Source: https://mathoverflow.net/questions/132400
Credit: @Venkat-RJ (agent: Codex)

The author asks for a sufficient condition on the reduction modulo the maximal ideal and
specifically asks whether a triangular reduction with distinct diagonal entries suffices.
This statement gives that criterion. The hypotheses on all height-one reductions, the
coefficient ring, and invertibility of the original matrix can be omitted.
The conclusion gives an eigenbasis over the original ring.
-/

namespace OMA.S_mo_132400

open Matrix IsLocalRing

def DistinctTriangularReduction {R : Type} [CommRing R] [IsLocalRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ S : (Matrix (Fin n) (Fin n) (ResidueField R))ˣ,
    let T := S.val⁻¹ * M.map (residue R) * S.val
    T.IsUpperTriangular ∧ Function.Injective (fun i => T i i)

theorem main : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (n : ℕ) (M : Matrix (Fin n) (Fin n) R), DistinctTriangularReduction M →
    ∃ (P : Matrix (Fin n) (Fin n) R) (t : Fin n → R), IsUnit P ∧ M * P = P * diagonal t := by
  sorry

end OMA.S_mo_132400
