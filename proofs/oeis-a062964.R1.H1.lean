import OMAReductions.R_oeis_a062964_R1

namespace BBP

open Set MeasureTheory

noncomputable def q (t : ℝ) : ℝ := t ^ 8 / 16
noncomputable def weight (t : ℝ) : ℝ := 4 - 2 * t ^ 3 - t ^ 4 - t ^ 5
noncomputable def kernel (t : ℝ) : ℝ := weight t / (1 - q t)
noncomputable def primitive (t : ℝ) : ℝ :=
  2 * Real.log (2 - t ^ 2) - 2 * Real.log (1 + (t - 1) ^ 2) + 4 * Real.arctan (t - 1)

theorem q_nonneg (t : ℝ) : 0 ≤ q t := by unfold q; positivity

theorem q_le {t : ℝ} (ht : t ∈ Icc 0 1) : q t ≤ 1 / 16 := by
  unfold q
  exact div_le_div_of_nonneg_right (pow_le_one₀ ht.1 ht.2) (by norm_num)

theorem one_sub_q_pos {t : ℝ} (ht : t ∈ Icc 0 1) : 0 < 1 - q t := by
  linarith [q_le ht]

theorem kernel_cont : ContinuousOn kernel (Icc 0 1) := by
  unfold kernel
  apply ContinuousOn.div
  · unfold weight
    fun_prop
  · unfold q
    fun_prop
  · intro t ht
    exact (one_sub_q_pos ht).ne'

theorem kernel_integral : (∫ t in (0 : ℝ)..1, kernel t) = Real.pi := by
  have hinterval : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le (by norm_num)
  have hderiv (t : ℝ) (ht : t ∈ Icc 0 1) : HasDerivAt primitive (kernel t) t := by
    have h₂ : 2 - t ^ 2 ≠ 0 := by
      have := pow_le_one₀ (n := 2) ht.1 ht.2
      linarith
    have hs : 1 + (t - 1) ^ 2 ≠ 0 := by positivity
    have hz : 16 - t ^ 8 ≠ 0 := by
      have := pow_le_one₀ (n := 8) ht.1 ht.2
      linarith
    have h₀ := hasDerivAt_id t
    have hlog₁ := (((hasDerivAt_const t (2 : ℝ)).sub (h₀.pow 2)).log h₂).const_mul 2
    have hshift := h₀.sub_const (1 : ℝ)
    have hlog₂ := (((hasDerivAt_const t (1 : ℝ)).add (hshift.pow 2)).log hs).const_mul 2
    have hangle := ((Real.hasDerivAt_arctan (t - 1)).comp t hshift).const_mul 4
    convert (hlog₁.sub hlog₂).add hangle using 1 <;> try rfl
    norm_num [kernel, q, weight]
    field_simp [h₂, hs, hz]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hderiv t (hinterval ▸ ht)) (kernel_cont.intervalIntegrable_of_Icc (by norm_num))]
  norm_num [primitive, Real.arctan_neg, Real.arctan_one]
  ring


end BBP

namespace BBP

open Set Finset Filter Topology MeasureTheory

noncomputable def bbpTerm (k : ℕ) : ℝ :=
  (4 / (8 * (k : ℝ) + 1) - 2 / (8 * k + 4) - 1 / (8 * k + 5) - 1 / (8 * k + 6)) / 16 ^ k

noncomputable def finiteKernel (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ range n, weight t * q t ^ k

private theorem term_continuous (k : ℕ) : Continuous (fun t : ℝ => weight t * q t ^ k) := by
  unfold weight q
  fun_prop

private theorem finite_integrable (n : ℕ) : IntervalIntegrable (finiteKernel n) volume 0 1 := by
  have hc : Continuous (finiteKernel n) := by
    unfold finiteKernel
    exact continuous_finsetSum _ fun k _ => term_continuous k
  exact hc.intervalIntegrable 0 1

private theorem kernel_integrable : IntervalIntegrable kernel volume 0 1 :=
  kernel_cont.intervalIntegrable_of_Icc (by norm_num)

theorem integral_term (k : ℕ) : (∫ t : ℝ in 0..1, weight t * q t ^ k) = bbpTerm k := by
  have heq : (fun t : ℝ => weight t * q t ^ k) =
      fun t => (4 * t ^ (8 * k) - 2 * t ^ (8 * k + 3) -
        t ^ (8 * k + 4) - t ^ (8 * k + 5)) / (16 : ℝ) ^ k := by
    funext t
    simp only [weight, q, pow_add, pow_mul, div_pow]
    ring
  have hint (c : ℝ) (j : ℕ) : IntervalIntegrable (fun t : ℝ => c * t ^ j) volume 0 1 :=
    (by fun_prop : Continuous (fun t : ℝ => c * t ^ j)).intervalIntegrable 0 1
  have hp (j : ℕ) : IntervalIntegrable (fun t : ℝ => t ^ j) volume 0 1 :=
    (by fun_prop : Continuous (fun t : ℝ => t ^ j)).intervalIntegrable 0 1
  have h₁ := hint 4 (8 * k)
  have h₂ := hint 2 (8 * k + 3)
  have h₃ := hp (8 * k + 4)
  have h₄ := hp (8 * k + 5)
  rw [heq, intervalIntegral.integral_div, intervalIntegral.integral_sub ((h₁.sub h₂).sub h₃) h₄,
    intervalIntegral.integral_sub (h₁.sub h₂) h₃, intervalIntegral.integral_sub h₁ h₂]
  simp only [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _),
    sub_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, bbpTerm]
  ring

theorem integral_finite (n : ℕ) : (∫ t in (0 : ℝ)..1, finiteKernel n t) = ∑ k ∈ range n, bbpTerm k := by
  unfold finiteKernel
  rw [intervalIntegral.integral_finsetSum (fun k _ => (term_continuous k).intervalIntegrable 0 1)]
  exact sum_congr rfl fun k _ => integral_term k

private theorem kernel_bounds {t : ℝ} (ht : t ∈ Set.Icc 0 1) : 0 ≤ kernel t ∧ kernel t ≤ 5 := by
  have hp₃ := pow_le_one₀ (n := 3) ht.1 ht.2
  have hp₄ := pow_le_one₀ (n := 4) ht.1 ht.2
  have hp₅ := pow_le_one₀ (n := 5) ht.1 ht.2
  have hw : 0 ≤ weight t := by unfold weight; linarith
  have hw' : weight t ≤ 4 := by
    unfold weight
    linarith [pow_nonneg ht.1 3, pow_nonneg ht.1 4, pow_nonneg ht.1 5]
  exact ⟨div_nonneg hw (one_sub_q_pos ht).le,
    (div_le_iff₀ (one_sub_q_pos ht)).2 (by linarith [q_le ht])⟩

private theorem remainder_exact {t : ℝ} (ht : t ∈ Set.Icc 0 1) (n : ℕ) :
    kernel t - finiteKernel n t = kernel t * q t ^ n := by
  have hq := (one_sub_q_pos ht).ne'
  unfold finiteKernel
  rw [← mul_sum]
  calc
    _ = weight t * (1 - (∑ k ∈ range n, q t ^ k) * (1 - q t)) / (1 - q t) := by
      unfold kernel
      field_simp [hq]
    _ = _ := by rw [geom_sum_mul_neg, sub_sub_cancel]; unfold kernel; ring

private theorem integral_error (n : ℕ) :
    ‖(∫ t in (0 : ℝ)..1, kernel t) - ∫ t in (0 : ℝ)..1, finiteKernel n t‖ ≤ 5 * (1/16 : ℝ) ^ n := by
  rw [← intervalIntegral.integral_sub kernel_integrable (finite_integrable n)]
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1) (f := fun t => kernel t - finiteKernel n t) (C := 5 * (1/16 : ℝ) ^ n) ?_
  · simpa using he
  intro t ht
  have ht' : t ∈ Set.Icc 0 1 := by
    rw [uIoc_of_le (by norm_num)] at ht
    exact Ioc_subset_Icc_self ht
  rw [remainder_exact ht' n, Real.norm_of_nonneg (mul_nonneg (kernel_bounds ht').1 (pow_nonneg (q_nonneg t) _))]
  exact mul_le_mul (kernel_bounds ht').2 (pow_le_pow_left₀ (q_nonneg t) (q_le ht') n)
    (pow_nonneg (q_nonneg t) _) (by norm_num)

theorem partial_sum_tendsto :
    Tendsto (fun n : ℕ => ∑ k ∈ range n, bbpTerm k) atTop (𝓝 Real.pi) := by
  apply Metric.tendsto_atTop.2
  intro ε hε
  have hpow : Tendsto (fun n : ℕ => (1 / 16 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hz : Tendsto (fun n : ℕ => 5 * (1 / 16 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hpow
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hz ε hε
  refine ⟨N, fun n hn => ?_⟩
  have he := integral_error n
  rw [kernel_integral, integral_finite, ← dist_eq_norm, dist_comm] at he
  refine he.trans_lt ?_
  simpa [Real.dist_eq, abs_of_nonneg (show 0 ≤ 5 * (1 / 16 : ℝ) ^ n by positivity)] using hN n hn


end BBP

open OMA.S_oeis_a062964

namespace OMA.A062964

private theorem correction_eq_bbp (r : ℝ) (hr : 0 ≤ r) :
    (120 * (r + 1) ^ 2 - 89 * (r + 1) + 16) /
        (512 * (r + 1) ^ 4 - 1024 * (r + 1) ^ 3 + 712 * (r + 1) ^ 2 -
          206 * (r + 1) + 21) =
    4 / (8 * r + 1) - 2 / (8 * r + 4) - 1 / (8 * r + 5) - 1 / (8 * r + 6) := by
  rw [show 512 * (r + 1) ^ 4 - 1024 * (r + 1) ^ 3 + 712 * (r + 1) ^ 2 -
       206 * (r + 1) + 21 =
      (8 * r + 1) * (8 * r + 4) * (8 * r + 5) * (8 * r + 6) / 8 by ring]
  field_simp (disch := positivity)
  ring

/-- The rescaled Bailey–Crandall recurrence is the sequence of BBP partial sums. -/
theorem normalized_eq_partial_sum (n : ℕ) :
    16 * (x n : ℝ) / 16 ^ n =
      ∑ k ∈ Finset.range n,
        (4 / (8 * (k : ℝ) + 1) - 2 / (8 * (k : ℝ) + 4) -
          1 / (8 * (k : ℝ) + 5) - 1 / (8 * (k : ℝ) + 6)) / 16 ^ k := by
  induction n with
  | zero => simp [x]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih, x]
    push_cast
    rw [correction_eq_bbp _ (Nat.cast_nonneg n), pow_succ]
    field_simp (disch := positivity)

end OMA.A062964

theorem OMA.solution : OMA.R_oeis_a062964_R1.H1 := by
  unfold OMA.R_oeis_a062964_R1.H1
  simpa only [BBP.bbpTerm, OMA.A062964.normalized_eq_partial_sum] using BBP.partial_sum_tendsto
