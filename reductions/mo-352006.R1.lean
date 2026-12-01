import OMAStatements.S_mo_352006

/-!
Square the two radical equations to reduce the conjecture to a finite
interval for an integer t. When q is three modulo four, both reconstructed primes have residue one
modulo four exactly when t is a multiple of four.
Since the reconstructed primes cannot equal three, testing them for divisibility
by three excludes two residue classes when q is one modulo three and one
class when q is two modulo three.
-/

namespace OMA.R_mo_352006_R1

private def Radical (q : ℕ) : Prop :=
  ∃ p₁ p₂ : ℕ, p₁.Prime ∧ p₂.Prime ∧ p₁ % 4 = 1 ∧ p₂ % 4 = 1 ∧
    (q : ℝ) = Real.sqrt ((p₁ : ℝ) + Real.sqrt ((p₂ : ℝ) + (q : ℝ)))

private def PrimePair (q : ℕ) : Prop :=
  ∃ k : ℕ, 4 * k < q ^ 2 ∧ q < (4 * k) ^ 2 ∧
    (q ^ 2 - 4 * k).Prime ∧ ((4 * k) ^ 2 - q).Prime ∧
    (q % 3 = 1 → k % 3 = 0) ∧ (q % 3 = 2 → k % 3 ≠ 1)

/-- The two radical equations are equivalent to a bounded integer prime-pair search. -/
def H1 : Prop := ∀ q : ℕ, q % 4 = 3 → (Radical q ↔ PrimePair q)

/-- An admissible prime pair exists for every prime input. -/
def H2 : Prop := ∀ q : ℕ, q.Prime → q % 4 = 3 → PrimePair q

theorem main : H1 → H2 → type_of% @OMA.S_mo_352006.main := by
  intro h1 h2 q hq hmod
  exact (h1 q hmod).mpr (h2 q hq hmod)

end OMA.R_mo_352006_R1
