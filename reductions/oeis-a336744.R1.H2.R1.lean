import OMAReductions.R_oeis_a336744_R1

/-!
Separate the bases with explicit fixed points or period-two cycles. The fixed points
are obtained by propagating the one-digit fixed point. The two-cycle families are
Example 2.1 and Example 2.9 of Lorenzini et al., https://arxiv.org/abs/2105.14361.
-/

namespace OMA.R_oeis_a336744_R1_H2_R1

open OMA.S_oeis_a336744

/-- Explicit cycles of period dividing two, including all odd bases. -/
def H1 : Prop :=
  ∀ b : ℕ, 2 ≤ b →
    ((∃ a t : ℕ, 0 < a ∧ 0 < t ∧ b = a + (a ^ 2 + 1) * t) ∨
      b % 5 = 3 ∨ ∃ c : ℕ, 2 ≤ c ∧ b = c ^ 3) →
    ∃ m : ℕ, 1 < m ∧ (Ssq b)^[2] m = m

/-- A nontrivial periodic point in each remaining base. -/
def H2 : Prop :=
  ∀ b : ℕ, 2 ≤ b → b ≠ 2 → b ≠ 4 →
    (∀ a t : ℕ, 0 < a → 0 < t → b ≠ a + (a ^ 2 + 1) * t) →
    b % 5 ≠ 3 → (∀ c : ℕ, 2 ≤ c → b ≠ c ^ 3) →
    ∃ m : ℕ, m ≠ 1 ∧ PerPt b m

theorem main : H1 → H2 → OMA.R_oeis_a336744_R1.H2 := by
  intro h1 h2 b hb h2b h4b
  by_cases h : (∃ a t : ℕ, 0 < a ∧ 0 < t ∧ b = a + (a ^ 2 + 1) * t) ∨
      b % 5 = 3 ∨ ∃ c : ℕ, 2 ≤ c ∧ b = c ^ 3
  · obtain ⟨m, hm, hcycle⟩ := h1 b hb h
    exact ⟨m, by omega, by omega, 2, by decide, hcycle⟩
  · push Not at h
    exact h2 b hb h2b h4b h.1 h.2.1 h.2.2

end OMA.R_oeis_a336744_R1_H2_R1
