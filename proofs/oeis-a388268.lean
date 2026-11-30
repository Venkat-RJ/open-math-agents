import OMAStatements.S_oeis_a388268

open OMA.S_oeis_a388268

-- Evaluate the divisor count and sum from the prime factorization of
-- the deficient integer from @CubeJerry's counterexample (commit 566a2e22).
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a388268.main) := by
  let k : ℕ := 26900273673
  have count : k.divisors.card = 162 := by
    rw [Nat.card_divisors (by decide : k ≠ 0)]
    decide +kernel
  have total : ∑ d ∈ k.divisors, d = 50272642602 := by
    rw [Nat.sum_divisors (by decide : k ≠ 0)]
    decide +kernel
  intro claim
  have bound := claim k (by decide) (by unfold abNum; rw [total, count]; decide +kernel)
  rw [total] at bound
  exact (by decide : ¬ 2*k ≤ 50272642602) bound
