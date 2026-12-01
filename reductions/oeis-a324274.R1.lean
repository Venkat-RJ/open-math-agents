import OMAStatements.S_oeis_a324274

namespace OMA.R_oeis_a324274_R1

open OMA.S_oeis_a324274

/-- The reference walk is infinite, and first contact at (1,0) determines its tail. -/
def H1 : Prop :=
  Infinite (1, 0) ∧ ∀ (p : Square) (t : ℕ),
    squareAt p t = some (1, 0) →
    (∀ j < t, ∀ x : ℕ, squareAt p j ≠ some (x, 0)) →
    ∀ n : ℕ, squareAt p (t + n) = squareAt (1, 0) n

/-- Every infinite walk first reaches the top row at (1,0). -/
def H2 : Prop :=
  ∀ p : Square, Infinite p →
    ∃ t : ℕ, squareAt p t = some (1, 0) ∧
      ∀ j < t, ∀ x : ℕ, squareAt p j ≠ some (x, 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a324274.main := by
  intro h₁ h₂
  refine ⟨h₁.1, fun p hp => ?_⟩
  obtain ⟨t, ht, hne⟩ := h₂ p hp
  exact ⟨t, ht, hne, h₁.2 p t ht hne⟩

end OMA.R_oeis_a324274_R1
