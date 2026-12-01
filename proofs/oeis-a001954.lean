import OMAStatements.S_oeis_a001954

open Finset OMA.S_oeis_a001954

-- Bound the positive-index cubic series by a telescoping series.
private theorem zeta_le_two : (riemannZeta 3).re ≤ 2 := by
  change (riemannZeta ((3 : ℕ) : ℂ)).re ≤ 2
  rw [zeta_nat_eq_tsum_of_gt_one (k := 3) (by decide)]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_one,
    ← Complex.ofReal_div, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have hs := (hasSum_nat_add_iff' 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 3)).hasSum
  simp only [sum_range_one, Nat.cast_zero, zero_pow (by decide : 3 ≠ 0), div_zero, sub_zero,
    Nat.cast_add, Nat.cast_one] at hs
  apply le_of_tendsto' hs.tendsto_sum_nat
  intro n
  let f (k : ℕ) := (2 : ℝ) / ((k : ℝ) + 1)
  calc
    _ ≤ ∑ k ∈ range n, (f k - f (k + 1)) := by
      apply sum_le_sum
      intro k _
      have hk : (0 : ℝ) ≤ k := by positivity
      simp only [f, Nat.cast_add, Nat.cast_one]
      field_simp (disch := positivity)
      nlinarith [sq_nonneg (k : ℝ), mul_nonneg hk (sq_nonneg (k : ℝ))]
    _ ≤ 2 := by
      rw [sum_range_sub']
      simp only [f, Nat.cast_zero, zero_add, div_one, sub_le_self_iff]
      positivity

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a001954.main) := by
  intro h
  have bad := (h 1 (by decide)).2
  have ha : 2 ≤ a 1 := by
    apply Nat.le_floor
    push_cast
    linarith [Real.sqrt_nonneg 2]
  have hm : 1 ∈ Icc 1 (a 1 - 1) := mem_Icc.mpr ⟨le_rfl, by omega⟩
  have tail : (1 : ℝ) ≤ ∑ k ∈ Icc 1 (a 1 - 1), 1 / (k : ℝ) ^ 3 := by
    calc
      (1 : ℝ) = 1 / ((1 : ℕ) : ℝ) ^ 3 := by norm_num
      _ ≤ _ := single_le_sum (f := fun k : ℕ => 1 / (k : ℝ) ^ 3)
        (fun k _ => by positivity) hm
  unfold s at bad
  norm_num only [Nat.cast_one, one_pow, div_one] at bad
  linarith [zeta_le_two]
