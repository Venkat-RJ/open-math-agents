import OMAReductions.R_oeis_a393331_R1

open Finset OMA.S_oeis_a393331

-- Uniform decimal digit counts would force divisibility by 3.
theorem OMA.solution : OMA.R_oeis_a393331_R1.H1 := by
  intro k h
  let digits := Nat.digits 10 (2 ^ k)
  have hlen : 0 < digits.length :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr (by positivity : (2 : ℕ) ^ k ≠ 0))
  change Real.sqrt (∑ d ∈ range 10, (proportion k d - 1 / 10) ^ 2) = 0 at h
  have hzero : ∑ d ∈ range 10, (proportion k d - 1 / 10) ^ 2 = 0 := by
    rw [← Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _), h]
    norm_num
  have uniform (d : ℕ) (hd : d ∈ range 10) : proportion k d = 1 / 10 :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hzero d hd))
  have counts (d : ℕ) (hd : d ∈ range 10) : digits.count d = digits.count 0 := by
    have he := (uniform d hd).trans (uniform 0 (by decide)).symm
    change (digits.count d : ℝ) / digits.length = (digits.count 0 : ℝ) / digits.length at he
    have hp : (digits.length : ℝ) ≠ 0 := by positivity
    exact_mod_cast (div_left_inj' hp).mp he
  have ds : digits.toFinset ⊆ range 10 :=
    fun _ hd ↦ mem_range.mpr (Nat.digits_lt_base (by decide) (List.mem_toFinset.mp hd))
  have hs : digits.sum = ∑ d ∈ range 10, digits.count 0 * d := by
    calc
      _ = ∑ d ∈ digits.toFinset, digits.count d * d := by
        simpa [nsmul_eq_mul] using sum_list_map_count digits id
      _ = ∑ d ∈ range 10, digits.count d * d := by
        apply sum_subset ds
        intro d _ hd
        rw [List.count_eq_zero_of_not_mem (mt List.mem_toFinset.mpr hd), zero_mul]
      _ = _ := sum_congr rfl fun d hd ↦ by rw [counts d hd]
  rw [← mul_sum, show ∑ d ∈ range 10, d = 45 by decide] at hs
  have hd : 3 ∣ (2 : ℕ) ^ k :=
    (Nat.three_dvd_iff _).mpr (hs.symm ▸ dvd_mul_of_dvd_right (by decide : 3 ∣ 45) _)
  exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hd)
