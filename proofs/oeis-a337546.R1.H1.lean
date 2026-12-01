import OMAReductions.R_oeis_a337546_R1

open Filter OMA.S_oeis_a337546

theorem OMA.solution : OMA.R_oeis_a337546_R1.H1 := by
  unfold OMA.R_oeis_a337546_R1.H1
  rintro ⟨h₁, hcount, h₃, h₄⟩
  refine ⟨h₁, Metric.tendsto_atTop.2 ?_, h₃, h₄⟩
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
  obtain ⟨N, hN⟩ := hcount k
  refine ⟨max N 1, fun n hn => ?_⟩
  let z := ((Finset.Icc 1 n).filter fun i => a i = 0).card
  have hn' : (0 : ℝ) < n := by
    exact_mod_cast (show 0 < n from lt_of_lt_of_le Nat.zero_lt_one ((le_max_right N 1).trans hn))
  have hcast : ((k : ℝ) + 1) * |2 * (z : ℝ) - n| < 2 * n := by
    have h := hN n ((le_max_left N 1).trans hn)
    simp only [one_mul] at h
    exact_mod_cast h
  have hmul : (1 : ℝ) < (k : ℝ) * ε := (div_lt_iff₀ hε).1 hk
  have hε' : 1 / ((k : ℝ) + 1) < ε :=
    (div_lt_iff₀ (by positivity)).2 (by nlinarith)
  change dist ((z : ℝ) / n) (1 / 2) < ε
  rw [Real.dist_eq, show (z : ℝ) / n - 1 / 2 = (2 * z - n) / (2 * n) by
    field_simp
    , abs_div, abs_of_pos (show 0 < 2 * (n : ℝ) by positivity)]
  apply lt_trans _ hε'
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
  simpa only [one_mul, mul_one, mul_comm _ ((k : ℝ) + 1)] using hcast
