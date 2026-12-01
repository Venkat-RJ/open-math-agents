import OMAStatements.S_mo_338748

/-!
An inversion crossing is paired with a crossing of the other type by
sending both endpoints to their modular inverses. Thus it suffices to
study only the crossings with both endpoints on the left of their inverses.
-/

namespace OMA.R_mo_338748_R1

open OMA.S_mo_338748

private def leftCrossings (p : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Icc 1 (p - 1) ×ˢ Finset.Icc 1 (p - 1)).filter fun ij =>
    ij.1 < ij.2 ∧ ij.2 ≤ inv p ij.1 ∧ inv p ij.1 < inv p ij.2)

/-- Inverting the two endpoints pairs the two types of crossings. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → cr p = 2 * (leftCrossings p).card

/-- The count of the first type is nonzero modulo the prime. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p → ¬ p ∣ (leftCrossings p).card

theorem main : H1 → H2 → type_of% @OMA.S_mo_338748.main := by
  intro h1 h2 p hp hp5 hd
  rw [h1 p hp] at hd
  rcases hp.dvd_mul.mp hd with ht | ht
  · have hle := Nat.le_of_dvd (by decide : 0 < 2) ht
    omega
  · exact h2 p hp hp5 ht

end OMA.R_mo_338748_R1
