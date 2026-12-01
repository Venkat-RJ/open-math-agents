import OMAReductions.R_oeis_a294647_R1

open OMA.S_oeis_a294647

theorem OMA.solution : OMA.R_oeis_a294647_R1.H1 := by
  intro h a ha
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  obtain ⟨N, hN⟩ := h a ha k
  refine ⟨max N 1, fun n hn => ?_⟩
  have hnpos : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 1) ((le_max_right N 1).trans hn))
  let c := ((Finset.Icc 1 n).filter (fun i => a i = 1)).card
  have hcross :
      ((k : ℝ) + 1) * |2 * (c : ℝ) - (n : ℝ)| < 2 * (n : ℝ) := by
    have hInt : ((k : ℤ) + 1) * |2 * (c : ℤ) - (n : ℤ)| < 2 * (n : ℤ) := by
      simpa only [one_mul, c] using hN n ((le_max_left N 1).trans hn)
    exact_mod_cast hInt
  have hkε : 1 ≤ ε * ((k : ℝ) + 1) := by
    have hk' := (div_lt_iff₀ hε).1 hk
    nlinarith
  rw [Real.dist_eq]
  change |(c : ℝ) / (n : ℝ) - 1 / 2| < ε
  rw [show (c : ℝ) / (n : ℝ) - 1 / 2 =
      (2 * (c : ℝ) - (n : ℝ)) / (2 * (n : ℝ)) by
      field_simp, abs_div, abs_of_pos (by positivity : 0 < 2 * (n : ℝ))]
  apply (div_lt_iff₀ (by positivity)).2
  calc
    |2 * (c : ℝ) - (n : ℝ)| ≤
        ε * (((k : ℝ) + 1) * |2 * (c : ℝ) - (n : ℝ)|) := by
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (abs_nonneg _) hkε
    _ < ε * (2 * (n : ℝ)) := mul_lt_mul_of_pos_left hcross hε
