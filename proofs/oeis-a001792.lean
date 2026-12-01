import OMAStatements.S_oeis_a001792

open Finset OMA.S_oeis_a001792

private theorem pascal (n : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ range (n + 1 + 1), (n + 1).choose k * f k =
      ∑ k ∈ range (n + 1), n.choose k * (f k + f (k + 1)) := by
  have shift := sum_range_succ' (fun k ↦ n.choose k * f k) (n + 1)
  rw [sum_range_succ, Nat.choose_eq_zero_of_lt n.lt_succ_self, zero_mul, add_zero,
    Nat.choose_zero_right, one_mul] at shift
  rw [sum_range_succ']
  simp only [Nat.choose_zero_right, one_mul, Nat.choose_succ_succ, add_mul, mul_add,
    sum_add_distrib, shift]
  ac_rfl

-- Applying the Pascal shift twice removes the parity dependence.
private theorem adjacent (k : ℕ) :
    interleaved k + interleaved (k + 1) +
      (interleaved (k + 1) + interleaved (k + 2)) = 3 * k + 5 := by
  unfold interleaved
  split <;> split <;> split <;> omega

private theorem transformed (n : ℕ) :
    a098156 (n + 2) = 3 * (n * 2 ^ (n - 1)) + 5 * 2 ^ n := by
  unfold a098156
  rw [pascal (n + 1) interleaved, pascal]
  simp only [adjacent]
  calc
    _ = ∑ k ∈ range (n + 1), (3 * (k * n.choose k) + 5 * n.choose k) :=
      sum_congr rfl fun k _ => by ring
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum,
      Nat.sum_range_mul_choose, Nat.sum_range_choose]

theorem OMA.solution : type_of% @OMA.S_oeis_a001792.main := by
  rintro (_ | _ | k)
  · decide
  · decide
  · rw [transformed (k + 1)]
    simp only [preceding, a, Nat.add_sub_cancel, pow_succ]
    ring
