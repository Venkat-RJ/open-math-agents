import OMAReductions.R_oeis_a357377_R1

/-!
The decimal-word saturation of the greedy sequence gives a quantitative separation
of successive terms. This excludes new fixed points whose preceding term is too close
to their index, leaving only fixed point candidates with a distant preceding term.
-/

namespace OMA.R_oeis_a357377_R1_H2_R1

open OMA.S_oeis_a357377

/-- Successive terms are separated at scale `B` after the explicit threshold `10 * B^2`. -/
def H1 : Prop :=
  ∀ B k : ℕ, 10 * B ^ 2 ≤ k → B ≤ Int.natAbs ((a (k + 1) : ℤ) - (a k : ℤ))

/-- The six fixed points listed in the registered statement actually occur. -/
def H2 : Prop :=
  ∀ n ∈ ({0, 1, 20, 24, 43, 115} : Set ℕ), a n = n

/-- Exclude additional fixed points among indices sufficiently far from their preceding terms. -/
def H3 : Prop :=
  ∀ n : ℕ, n ∉ ({0, 1, 20, 24, 43, 115} : Set ℕ) →
    (∀ B : ℕ, 10 * B ^ 2 ≤ n - 1 → B ≤ Int.natAbs ((n : ℤ) - (a (n - 1) : ℤ))) → a n ≠ n

theorem main : H1 → H2 → H3 → OMA.R_oeis_a357377_R1.H2 := by
  intro h1 h2 h3
  ext n
  change (a n = n) ↔ n ∈ ({0, 1, 20, 24, 43, 115} : Set ℕ)
  constructor
  · intro hfixed
    by_contra hn
    have hn0 : n ≠ 0 := by
      intro he
      subst n
      exact hn (by simp)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    apply h3 (k + 1) hn ?_ hfixed
    intro B hB
    simpa only [Nat.add_sub_cancel, hfixed] using h1 B k hB
  · exact h2 n

end OMA.R_oeis_a357377_R1_H2_R1
