import OMAStatements.S_mo_233782

/-!
# The unit-volume ball violates the proposed Poisson energy bound

Use the classical potential of a uniform ball. Its inside formula is
`(r² - 3 R²) / (2 R³)` and its outside formula is `-1/r`. The value and first
derivative match at the sphere. On the whole closed ball the potential is at most
`-1/R`, so its integral is at most `-1/R` because the volume is one. This is strictly
below the proposed `-3/(5R)`.

For the classical formulas see Richard Fitzpatrick, *Potential Due to a Uniform
Sphere*, <https://farside.ph.utexas.edu/teaching/336k/Newton/node107.html>.
-/

open Filter Set MeasureTheory
open scoped Topology BigOperators

namespace PoissonBall

abbrev E := EuclideanSpace ℝ (Fin 3)

noncomputable def scale : ℝ := (4 * Real.pi / 3) ^ (1 / 3 : ℝ)
noncomputable def radius : ℝ := scale⁻¹

theorem scale_pos : 0 < scale := Real.rpow_pos_of_pos (by positivity) _
theorem radius_pos : 0 < radius := inv_pos.mpr scale_pos

theorem scale_cube : scale^3 = 4 * Real.pi / 3 := by
  unfold scale
  rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
  norm_num

theorem radius_cube_mul : radius^3 * (4 * Real.pi / 3) = 1 := by
  unfold radius
  rw [inv_pow, scale_cube, inv_mul_cancel₀ (by positivity)]

theorem radius_inv : radius⁻¹ = scale := inv_inv scale

noncomputable def innerR (R r : ℝ) : ℝ := (r^2-3*R^2)/(2*R^3)
noncomputable def outerR (r : ℝ) : ℝ := -r⁻¹
noncomputable def radial (R r : ℝ) : ℝ := if r ≤ R then innerR R r else outerR r
noncomputable def slope (R r : ℝ) : ℝ := min r R/R^3 + ((max r R)^2)⁻¹ - (R^2)⁻¹
noncomputable def potential (x : E) : ℝ := radial radius ‖x‖

theorem potential_inner {x : E} (hx : ‖x‖ ≤ radius) : potential x = innerR radius ‖x‖ :=
  if_pos hx

theorem potential_outer {x : E} (hx : radius < ‖x‖) : potential x = outerR ‖x‖ :=
  if_neg hx.not_ge

private theorem slope_left {R r : ℝ} (hr : r ≤ R) : slope R r = r/R^3 := by
  simp [slope, min_eq_left hr, max_eq_right hr]

private theorem slope_right {R r : ℝ} (hR : 0 < R) (hr : R ≤ r) :
    slope R r = (r^2)⁻¹ := by
  have h : R/R^3 = (R^2)⁻¹ := by field_simp [hR.ne']
  rw [slope, min_eq_right hr, max_eq_left hr, h]
  ring

private theorem inner_outer_same {R : ℝ} (hR : 0 < R) : innerR R R = outerR R := by
  unfold innerR outerR
  field_simp [hR.ne']
  ring

private theorem innerR_deriv (R r : ℝ) : HasDerivAt (innerR R) (r/R^3) r := by
  have h := ((hasDerivAt_pow 2 r).sub_const (3*R^2)).div_const (2*R^3)
  convert h using 1 <;> try rfl
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  exact (mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)).symm

private theorem outerR_deriv {r : ℝ} (h : r ≠ 0) : HasDerivAt outerR (r^2)⁻¹ r := by
  have H := (hasDerivAt_inv h).neg
  convert H using 1 <;> try rfl
  exact (neg_neg _).symm

private theorem radial_deriv {R : ℝ} (hR : 0 < R) (r : ℝ) :
    HasDerivAt (radial R) (slope R r) r := by
  rcases lt_trichotomy r R with hr | he | hr
  · rw [slope_left hr.le]
    apply (innerR_deriv R r).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hr] with s hs
    exact if_pos hs.le
  · subst r
    have hleft : HasDerivWithinAt (radial R) (slope R R) (Iic R) R := by
      rw [slope_left le_rfl]
      exact (innerR_deriv R R).hasDerivWithinAt.congr (fun s hs ↦ if_pos hs) (if_pos le_rfl)
    have hright : HasDerivWithinAt (radial R) (slope R R) (Ici R) R := by
      rw [slope_right hR le_rfl]
      apply (outerR_deriv hR.ne').hasDerivWithinAt.congr
      · intro s hs
        have hle : R ≤ s := hs
        rcases eq_or_lt_of_le hle with heq | hs'
        · subst s
          exact (if_pos le_rfl).trans (inner_outer_same hR)
        · exact if_neg hs'.not_ge
      · exact (if_pos le_rfl).trans (inner_outer_same hR)
    apply (hleft.union hright).hasDerivAt
    rw [Iic_union_Ici]
    exact univ_mem
  · rw [slope_right hR hr.le]
    apply (outerR_deriv (hR.trans hr).ne').congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact if_neg hs.not_ge

theorem radial_contDiff {R : ℝ} (hR : 0 < R) : ContDiff ℝ 1 (radial R) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun r ↦ (radial_deriv hR r).differentiableAt, ?_⟩
  have hEq : deriv (radial R) = slope R := funext fun r ↦ (radial_deriv hR r).deriv
  rw [hEq]
  have h1 : Continuous (fun r : ℝ ↦ min r R/R^3) := by fun_prop
  have h2 : Continuous (fun r : ℝ ↦ ((max r R)^2)⁻¹) := by
    apply Continuous.inv₀ (by fun_prop)
    intro r
    exact pow_ne_zero _ ((hR.trans_le (le_max_right r R)).ne')
  exact (h1.add h2).sub continuous_const

theorem potential_contDiff : ContDiff ℝ 1 potential := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    have hpoly : ContDiff ℝ 1 (fun y : E ↦ (‖y‖^2-3*radius^2)/(2*radius^3)) :=
      ((contDiff_norm_sq ℝ).sub contDiff_const).div_const _
    apply hpoly.contDiffAt.congr_of_eventuallyEq
    have hsmall : ∀ᶠ y : E in 𝓝 (0 : E), ‖y‖ < radius :=
      continuous_norm.continuousAt.eventually_lt continuousAt_const (by simpa using radius_pos)
    filter_upwards [hsmall] with y hy
    exact potential_inner hy.le
  · exact (radial_contDiff radius_pos).contDiffAt.comp x (contDiffAt_norm ℝ hx)

theorem potential_decay : Tendsto potential (cocompact E) (𝓝 0) := by
  have hnorm : Tendsto (fun x : E ↦ ‖x‖) (cocompact E) atTop := tendsto_norm_cocompact_atTop
  have h := (tendsto_inv_atTop_zero.comp hnorm).neg
  simp only [neg_zero] at h
  apply h.congr'
  filter_upwards [hnorm.eventually_gt_atTop radius] with x hx
  exact (potential_outer hx).symm

open OMA.S_mo_233782

noncomputable def axisLine (x : E) (i : Fin 3) (t : ℝ) : E :=
  x + t • EuclideanSpace.single i (1 : ℝ)

noncomputable def quadratic (x : E) (i : Fin 3) (t : ℝ) : ℝ :=
  ‖x‖^2 + 2 * x.ofLp i * t + t^2

theorem quadratic_eq (x : E) (i : Fin 3) (t : ℝ) : quadratic x i t = ‖axisLine x i t‖^2 := by
  unfold axisLine quadratic
  rw [norm_add_sq_real, real_inner_smul_right, EuclideanSpace.inner_single_right,
    norm_smul]
  have hsingle : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
  rw [hsingle]
  simp [Real.norm_eq_abs, sq_abs]
  ring

private theorem quadratic_deriv (x : E) (i : Fin 3) (t : ℝ) :
    HasDerivAt (quadratic x i) (2 * (x.ofLp i + t)) t := by
  have h0 := hasDerivAt_const t (‖x‖^2)
  have h1 := (hasDerivAt_id t).const_mul (2 * x.ofLp i)
  have h2 := (hasDerivAt_id t).pow 2
  have h := (h0.add h1).add h2
  convert h using 1 <;> try rfl
  simp
  ring

private theorem continuous_axisNorm (x : E) (i : Fin 3) : Continuous (fun t ↦ ‖axisLine x i t‖) := by
  unfold axisLine
  fun_prop

private theorem inside_deriv {x : E} {i : Fin 3} {t : ℝ} (ht : ‖axisLine x i t‖ < radius) :
    HasDerivAt (fun t ↦ potential (axisLine x i t)) ((x.ofLp i + t)/radius^3) t := by
  have h := ((quadratic_deriv x i t).sub_const (3*radius^2)).div_const (2*radius^3)
  have he : (2*(x.ofLp i+t))/(2*radius^3) = (x.ofLp i+t)/radius^3 := by
    rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [he] at h
  apply h.congr_of_eventuallyEq
  have hlt := (continuous_axisNorm x i).continuousAt.eventually_lt continuousAt_const ht
  filter_upwards [hlt] with u hu
  rw [potential_inner hu.le, innerR, quadratic_eq]

private theorem outside_rpow {x : E} {i : Fin 3} {t : ℝ} (ht : radius < ‖axisLine x i t‖) :
    potential (axisLine x i t) = -(quadratic x i t ^ (-(1/2 : ℝ))) := by
  rw [potential_outer ht, outerR, quadratic_eq, Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (norm_nonneg _)]

private theorem outside_deriv {x : E} {i : Fin 3} {t : ℝ} (ht : radius < ‖axisLine x i t‖) :
    HasDerivAt (fun t ↦ potential (axisLine x i t))
      ((x.ofLp i + t) * quadratic x i t ^ (-(3/2 : ℝ))) t := by
  have hpos : 0 < quadratic x i t := quadratic_eq x i t ▸
    sq_pos_of_pos (radius_pos.trans ht)
  have hp := Real.hasDerivAt_rpow_const (p := -(1/2 : ℝ)) (Or.inl hpos.ne')
  have h := ((hp.comp t (quadratic_deriv x i t)).neg)
  have he : -(1/2 : ℝ) - 1 = -(3/2 : ℝ) := by norm_num
  rw [he] at h
  have hf : -(-(1/2 : ℝ) * quadratic x i t ^ (-(3/2 : ℝ)) * (2*(x.ofLp i+t))) =
      (x.ofLp i+t) * quadratic x i t ^ (-(3/2 : ℝ)) := by ring
  rw [hf] at h
  apply h.congr_of_eventuallyEq
  have hlt := continuousAt_const.eventually_lt (continuous_axisNorm x i).continuousAt ht
  filter_upwards [hlt] with u hu
  exact outside_rpow hu

private theorem inside_deriv_twice (x : E) (i : Fin 3) (hx : ‖x‖ < radius) :
    HasDerivAt (deriv (fun t : ℝ ↦ potential (axisLine x i t))) (1/radius^3) 0 := by
  have h := ((hasDerivAt_id (0 : ℝ)).const_add (x.ofLp i)).div_const (radius^3)
  apply h.congr_of_eventuallyEq
  have hlt : ‖axisLine x i 0‖ < radius := by simpa [axisLine] using hx
  have hsmall := (continuous_axisNorm x i).continuousAt.eventually_lt continuousAt_const hlt
  filter_upwards [hsmall] with u hu
  exact (inside_deriv hu).deriv

private theorem outside_deriv_twice (x : E) (i : Fin 3) (hx : radius < ‖x‖) :
    HasDerivAt (deriv (fun t : ℝ ↦ potential (axisLine x i t)))
      ((‖x‖^2) ^ (-(3/2 : ℝ)) - 3 * (x.ofLp i)^2 * (‖x‖^2) ^ (-(5/2 : ℝ))) 0 := by
  have hq0 : quadratic x i (0 : ℝ) = ‖x‖^2 := by simp [quadratic]
  have hpos : 0 < quadratic x i (0 : ℝ) := by
    rw [hq0]
    exact sq_pos_of_pos (radius_pos.trans hx)
  have h1 := (hasDerivAt_id (0 : ℝ)).const_add (x.ofLp i)
  have h2 := (Real.hasDerivAt_rpow_const (p := -(3/2 : ℝ)) (Or.inl hpos.ne')).comp 0
    (quadratic_deriv x i 0)
  have h := h1.mul h2
  have he : -(3/2 : ℝ) - 1 = -(5/2 : ℝ) := by norm_num
  rw [he] at h
  have hgrad : HasDerivAt (fun t : ℝ ↦ (x.ofLp i+t)*quadratic x i t ^ (-(3/2 : ℝ)))
      ((‖x‖^2) ^ (-(3/2 : ℝ)) - 3 * (x.ofLp i)^2 * (‖x‖^2) ^ (-(5/2 : ℝ))) 0 := by
    convert h using 1 <;> try rfl
    simp [hq0]
    ring
  apply hgrad.congr_of_eventuallyEq
  have hlt : radius < ‖axisLine x i 0‖ := by simpa [axisLine] using hx
  have hlarge := continuousAt_const.eventually_lt (continuous_axisNorm x i).continuousAt hlt
  filter_upwards [hlarge] with u hu
  exact (outside_deriv hu).deriv

theorem potential_laplacian_inside (x : E) (hx : ‖x‖ < radius) :
    hasLaplacianAt potential x (4*Real.pi) := by
  refine ⟨fun _ ↦ 1/radius^3,fun i ↦ inside_deriv_twice x i hx,?_⟩
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  have hr : radius^3 ≠ 0 := pow_ne_zero _ radius_pos.ne'
  rw [mul_one_div]
  apply (div_eq_iff hr).mpr
  nlinarith [radius_cube_mul]

theorem potential_laplacian_outside (x : E) (hx : radius < ‖x‖) :
    hasLaplacianAt potential x 0 := by
  let q : ℝ := ‖x‖^2
  have hq : 0 < q := sq_pos_of_pos (radius_pos.trans hx)
  refine ⟨fun i ↦ q ^ (-(3/2 : ℝ)) - 3 * (x.ofLp i)^2 * q ^ (-(5/2 : ℝ)),
    fun i ↦ outside_deriv_twice x i hx,?_⟩
  have hsum : ∑ i : Fin 3, (x.ofLp i)^2 = q := by
    unfold q
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have he : q * q ^ (-(5/2 : ℝ)) = q ^ (-(3/2 : ℝ)) := by
    calc
      _ = q ^ (1 : ℝ) * q ^ (-(5/2 : ℝ)) := by rw [Real.rpow_one]
      _ = q ^ ((1 : ℝ) - 5/2) := by
        simpa only [sub_eq_add_neg] using (Real.rpow_add hq 1 (-(5/2 : ℝ))).symm
      _ = _ := by congr 1; norm_num
  simp only [Finset.sum_sub_distrib, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.sum_mul, ← Finset.mul_sum, hsum]
  rw [mul_assoc, he]
  norm_num

noncomputable def ball : Set E := Metric.ball 0 radius

theorem ball_isOpen : IsOpen ball := Metric.isOpen_ball

theorem ball_simplyConnected : SimplyConnectedSpace ball := by
  let _ : ContractibleSpace ball := Metric.contractibleSpace_ball radius_pos
  exact SimplyConnectedSpace.ofContractible ball

theorem closure_is_closedBall : closure ball = Metric.closedBall (0 : E) radius :=
  closure_ball _ radius_pos.ne'

theorem closure_volume : volume (closure ball) = 1 := by
  rw [closure_is_closedBall, EuclideanSpace.volume_closedBall_fin_three,
    ← ENNReal.ofReal_pow radius_pos.le, ← ENNReal.ofReal_mul (pow_nonneg radius_pos.le 3),
    show Real.pi * 4 / 3 = 4 * Real.pi / 3 by ring, radius_cube_mul, ENNReal.ofReal_one]

theorem laplacian_on_ball (x : E) (hx : x ∈ ball) :
    hasLaplacianAt potential x (4*Real.pi) := by
  apply potential_laplacian_inside
  simpa [ball, Metric.mem_ball, dist_zero_right] using hx

theorem laplacian_off_ball (x : E) (hx : x ∉ closure ball) : hasLaplacianAt potential x 0 := by
  apply potential_laplacian_outside
  rw [closure_is_closedBall, Metric.mem_closedBall, dist_zero_right, not_le] at hx
  exact hx

theorem potential_le_of_mem_closure (x : E) (hx : x ∈ closure ball) :
    potential x ≤ -radius⁻¹ := by
  rw [closure_is_closedBall, Metric.mem_closedBall, dist_zero_right] at hx
  rw [potential_inner hx, innerR]
  have hprod := mul_nonneg (sub_nonneg.mpr hx) (add_nonneg radius_pos.le (norm_nonneg x))
  have hsq : ‖x‖^2 ≤ radius^2 := by nlinarith
  calc
    _ ≤ (radius^2-3*radius^2)/(2*radius^3) := div_le_div_of_nonneg_right (by linarith) (mul_nonneg (by norm_num) (pow_nonneg radius_pos.le _))
    _ = -radius⁻¹ := by field_simp [radius_pos.ne']; ring

theorem wrong_bound : (∫ x in closure ball, potential x) < -(3 / 5 : ℝ) * scale := by
  have hK : IsCompact (closure ball) := by rw [closure_is_closedBall]; exact isCompact_closedBall _ _
  have hF : IntegrableOn potential (closure ball) volume :=
    ContinuousOn.integrableOn_compact hK potential_contDiff.continuous.continuousOn
  have hC : IntegrableOn (fun _ : E ↦ -radius⁻¹) (closure ball) volume :=
    ContinuousOn.integrableOn_compact hK continuousOn_const
  calc
    _ ≤ ∫ _ : E in closure ball, -radius⁻¹ :=
      setIntegral_mono_on hF hC isClosed_closure.measurableSet potential_le_of_mem_closure
    _ = -radius⁻¹ := by simp [measureReal_def, closure_volume]
    _ < -(3/5 : ℝ)*scale := by rw [radius_inv]; linarith [scale_pos]

end PoissonBall

open OMA.S_mo_233782 PoissonBall in
theorem OMA.solution : type_of% @OMA.S_mo_233782.main := by
  intro h
  have hbad := h ball potential ball_isOpen ball_simplyConnected closure_volume potential_contDiff
    potential_decay laplacian_off_ball laplacian_on_ball
  exact wrong_bound.not_ge hbad
