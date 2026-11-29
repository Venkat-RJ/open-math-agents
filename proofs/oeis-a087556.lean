import OMAStatements.S_oeis_a087556

/-! Reuses the counterexample 4477 from the existing proof. For suffixes of two,
three or four digits, the whole concatenation has a fixed divisor. -/

open OMA.S_oeis_a087556

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a087556.main) := by
  intro h
  obtain ⟨a, b, ha, hb, hs, hp⟩ := h 4477 (by decide) (by decide)
  unfold concat at hp
  rw [Nat.ofDigits_digits_append_digits] at hp
  have digits (k : ℕ) (lo : 10 ^ k ≤ b) (hi : b < 10 ^ (k + 1)) :
      (Nat.digits 10 b).length = k + 1 := by
    have := (Nat.lt_digits_length_iff (by decide : 1 < 10) b).2 lo
    have := (Nat.digits_length_le_iff (b := 10) (k := k + 1) (by decide) b).2 hi
    omega
  by_cases h1 : b < 10
  · rw [digits 0 (by simpa) (by simpa)] at hp
    have : a = 4477 - b := by omega
    subst a
    interval_cases b <;> norm_num at hp
  by_cases h2 : b < 100
  · rw [digits 1 (by omega) (by simpa)] at hp
    exact (Nat.not_prime_of_dvd_of_lt (m := 11) (by omega) (by decide) (by omega)) hp
  by_cases h3 : b < 1000
  · rw [digits 2 (by omega) (by simpa)] at hp
    exact (Nat.not_prime_of_dvd_of_lt (m := 37) (by omega) (by decide) (by omega)) hp
  rw [digits 3 (by omega) (by omega)] at hp
  exact (Nat.not_prime_of_dvd_of_lt (m := 11) (by omega) (by decide) (by omega)) hp
