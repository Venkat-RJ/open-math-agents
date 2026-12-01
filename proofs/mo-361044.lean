import OMAStatements.S_mo_361044

open Set Metric
open scoped ENNReal

namespace Smoothing
open OMA.S_mo_361044

variable {X : Type} [MetricSpace X]

private noncomputable def span (x : X) (uv : X × X) : ℝ :=
  dist x uv.1 + dist x uv.2

private def excess (f : X → ℝ) (η : ℝ) (uv : X × X) : ℝ :=
  f uv.1 - f uv.2 - 2 * η

private noncomputable def quotient (f : X → ℝ) (η : ℝ) (x : X) (uv : X × X) : ℝ :=
  excess f η uv / span x uv

private noncomputable def slope (f : X → ℝ) (η : ℝ) (x : X) : ℝ :=
  sSup (range (quotient f η x))

private theorem span_nonneg (x : X) (uv : X × X) : 0 ≤ span x uv :=
  add_nonneg dist_nonneg dist_nonneg

private theorem span_pos_of_excess_pos {f : X → ℝ} {η : ℝ} (hη : 0 < η)
    {x : X} {uv : X × X} (huv : 0 < excess f η uv) : 0 < span x uv := by
  by_contra! h
  have h₁ : x = uv.1 := dist_eq_zero.mp (by
    unfold span at h
    linarith [dist_nonneg (x := x) (y := uv.1), dist_nonneg (x := x) (y := uv.2)])
  have h₂ : x = uv.2 := dist_eq_zero.mp (by
    unfold span at h
    linarith [dist_nonneg (x := x) (y := uv.1), dist_nonneg (x := x) (y := uv.2)])
  unfold excess at huv
  rw [← h₁, ← h₂] at huv
  linarith

private theorem slope_bdd {f : X → ℝ} (hf : Continuous f)
    (hfI : ∀ x, f x ∈ Icc (0 : ℝ) 1) {η : ℝ} (hη : 0 < η) (x : X) :
    BddAbove (range (quotient f η x)) := by
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hf.continuousAt η hη
  refine ⟨1 / δ, ?_⟩
  rintro _ ⟨uv, rfl⟩
  by_cases he : excess f η uv ≤ 0
  · exact (div_nonpos_of_nonpos_of_nonneg he (span_nonneg x uv)).trans (by positivity)
  have hp : 0 < excess f η uv := lt_of_not_ge he
  have hd : δ ≤ span x uv := by
    by_contra! h
    have h₁ : dist uv.1 x < δ := by
      rw [dist_comm]
      unfold span at h
      linarith [dist_nonneg (x := x) (y := uv.2)]
    have h₂ : dist uv.2 x < δ := by
      rw [dist_comm]
      unfold span at h
      linarith [dist_nonneg (x := x) (y := uv.1)]
    have ha := (abs_lt.mp (by simpa [Real.dist_eq] using hnear h₁)).2
    have hb := (abs_lt.mp (by simpa [Real.dist_eq] using hnear h₂)).1
    unfold excess at hp
    linarith
  have h1 : excess f η uv ≤ 1 := by
    unfold excess
    linarith [(hfI uv.1).2, (hfI uv.2).1]
  exact (div_le_div_of_nonneg_right h1 (span_nonneg x uv)).trans
    (div_le_div_of_nonneg_left zero_le_one hδ hd)

private theorem quotient_le_slope {f : X → ℝ} {η : ℝ} {x : X}
    (hb : BddAbove (range (quotient f η x))) (uv : X × X) :
    quotient f η x uv ≤ slope f η x :=
  le_csSup hb (mem_range_self uv)

private theorem slope_nonneg {f : X → ℝ} {η : ℝ} {x : X}
    (hb : BddAbove (range (quotient f η x))) : 0 ≤ slope f η x := by
  have h := quotient_le_slope hb (x, x)
  simpa [quotient, span] using h

private theorem excess_le_slope_mul_span {f : X → ℝ} {η : ℝ} (hη : 0 < η) {x : X}
    (hb : BddAbove (range (quotient f η x))) (uv : X × X) :
    excess f η uv ≤ slope f η x * span x uv := by
  by_cases he : excess f η uv ≤ 0
  · exact he.trans (mul_nonneg (slope_nonneg hb) (span_nonneg x uv))
  · exact (div_le_iff₀ (span_pos_of_excess_pos hη (lt_of_not_ge he))).mp
      (quotient_le_slope hb uv)

private theorem slope_pos {f : X → ℝ} {η : ℝ} (hη : 0 < η) {x : X}
    (hb : BddAbove (range (quotient f η x))) {uv : X × X}
    (huv : 0 < excess f η uv) : 0 < slope f η x :=
  (div_pos huv (span_pos_of_excess_pos hη huv)).trans_le (quotient_le_slope hb uv)

private theorem secant_le_lipConst {f : X → ℝ} {x y : X} (hxy : y ≠ x) :
    ENNReal.ofReal (|f x - f y| / dist x y) ≤ lipConst f x := by
  unfold lipConst
  exact le_iSup_of_le y (le_iSup_of_le hxy le_rfl)

private theorem bound_by_lipConst {f : X → ℝ} {x : X} (hfin : lipConst f x < ⊤) (u : X) :
    |f x - f u| ≤ (lipConst f x).toReal * dist x u := by
  by_cases hu : u = x
  · simp [hu]
  apply (div_le_iff₀ (dist_pos.mpr (Ne.symm hu))).mp
  exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp (secant_le_lipConst hu)

private theorem lipConst_le_of_bound {f : X → ℝ} {x : X} {L : ℝ}
    (h : ∀ u, |f x - f u| ≤ L * dist x u) :
    lipConst f x ≤ ENNReal.ofReal L := by
  unfold lipConst
  apply iSup_le
  intro u
  apply iSup_le
  intro hu
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (dist_pos.mpr (Ne.symm hu))).mpr (h u))

private theorem diff_le_span {g : X → ℝ} {x : X} {L : ℝ}
    (h : ∀ u, |g x - g u| ≤ L * dist x u) (uv : X × X) :
    g uv.1 - g uv.2 ≤ L * span x uv := by
  unfold span
  have ha := (neg_le_abs (g x - g uv.1)).trans (h uv.1)
  have hb := (le_abs_self (g x - g uv.2)).trans (h uv.2)
  linarith only [ha, hb]

private theorem slope_le_of_tube {f g : X → ℝ} {η : ℝ} {x : X}
    (htube : ∀ x, |g x - f x| ≤ η) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ u, |g x - g u| ≤ L * dist x u) :
    slope f η x ≤ L := by
  apply csSup_le ⟨_, mem_range_self (x, x)⟩
  rintro _ ⟨uv, rfl⟩
  by_cases hd : span x uv = 0
  · simpa only [quotient, hd, div_zero] using hL
  have hpos : 0 < span x uv := lt_of_le_of_ne (span_nonneg x uv) (Ne.symm hd)
  apply (div_le_iff₀ hpos).mpr
  have h₁ := (abs_le.mp (htube uv.1)).1
  have h₂ := (abs_le.mp (htube uv.2)).2
  have hspan := diff_le_span h uv
  unfold excess
  linarith only [h₁, h₂, hspan]

private theorem slope_le_lipConst_toReal {f : X → ℝ} {η : ℝ} (hη : 0 ≤ η) {x : X}
    (hfin : lipConst f x < ⊤) : slope f η x ≤ (lipConst f x).toReal :=
  slope_le_of_tube (by simpa using (show ∀ _ : X, (0 : ℝ) ≤ η from fun _ => hη))
    ENNReal.toReal_nonneg (bound_by_lipConst hfin)

private noncomputable def lowerCone (f : X → ℝ) (η L : ℝ) (x u : X) : ℝ :=
  f u - η - L * dist x u

private noncomputable def upperCone (f : X → ℝ) (η L : ℝ) (x v : X) : ℝ :=
  f v + η + L * dist x v

private noncomputable def lower (f : X → ℝ) (η L : ℝ) (x : X) : ℝ :=
  sSup (range (lowerCone f η L x))

private noncomputable def upper (f : X → ℝ) (η L : ℝ) (x : X) : ℝ :=
  sInf (range (upperCone f η L x))

private theorem lower_bdd {f : X → ℝ} (hfI : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (η : ℝ) {L : ℝ} (hL : 0 ≤ L) (x : X) : BddAbove (range (lowerCone f η L x)) := by
  refine ⟨1 - η, ?_⟩
  rintro _ ⟨u, rfl⟩
  unfold lowerCone
  linarith [(hfI u).2, mul_nonneg hL (dist_nonneg (x := x) (y := u))]

private theorem upper_bdd {f : X → ℝ} (hfI : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (η : ℝ) {L : ℝ} (hL : 0 ≤ L) (x : X) : BddBelow (range (upperCone f η L x)) := by
  refine ⟨η, ?_⟩
  rintro _ ⟨v, rfl⟩
  unfold upperCone
  linarith [(hfI v).1, mul_nonneg hL (dist_nonneg (x := x) (y := v))]

private theorem cones_intersect {f : X → ℝ} {η : ℝ} (hη : 0 < η) {x : X}
    (hb : BddAbove (range (quotient f η x))) :
    lower f η (slope f η x) x ≤ upper f η (slope f η x) x := by
  apply le_csInf ⟨_, mem_range_self x⟩
  rintro _ ⟨v, rfl⟩
  apply csSup_le ⟨_, mem_range_self x⟩
  rintro _ ⟨u, rfl⟩
  have h := excess_le_slope_mul_span hη hb (u, v)
  simp only [excess, span] at h
  unfold lowerCone upperCone
  linarith only [h]

private theorem cones_agree {f : X → ℝ} (hfI : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    {η : ℝ} (hη : 0 < η) {x : X} (hb : BddAbove (range (quotient f η x)))
    (hL : 0 < slope f η x) :
    lower f η (slope f η x) x = upper f η (slope f η x) x := by
  apply le_antisymm (cones_intersect hη hb)
  by_contra! hlt
  let L := slope f η x
  let gap := upper f η L x - lower f η L x
  have hg : 0 < gap := sub_pos.mpr hlt
  have hd : 0 < 1 + gap := by positivity
  have hq : L / (1 + gap) < L := by
    apply (div_lt_iff₀ hd).mpr
    nlinarith only [mul_pos hL hg]
  obtain ⟨_, ⟨uv, rfl⟩, huv⟩ := exists_lt_of_lt_csSup (show (range (quotient f η x)).Nonempty from
    ⟨_, mem_range_self (x, x)⟩) hq
  let q := quotient f η x uv
  have hqpos : 0 < q := (div_pos hL hd).trans huv
  have hqL : q ≤ L := quotient_le_slope hb uv
  have hspan : 0 < span x uv := by
    by_contra! h
    have heq := le_antisymm h (span_nonneg x uv)
    simp [q, quotient, heq] at hqpos
  have hproduct : q * span x uv = excess f η uv := div_mul_cancel₀ _ hspan.ne'
  have hmax : q * span x uv ≤ 1 := by
    rw [hproduct]
    unfold excess
    linarith [(hfI uv.1).2, (hfI uv.2).1]
  have hlo := le_csSup (lower_bdd hfI η hL.le x)
    (mem_range_self (f := lowerCone f η L x) uv.1)
  have hhi := csInf_le (upper_bdd hfI η hL.le x)
    (mem_range_self (f := upperCone f η L x) uv.2)
  change lowerCone f η L x uv.1 ≤ lower f η L x at hlo
  change upper f η L x ≤ upperCone f η L x uv.2 at hhi
  have hgap : gap ≤ (L - q) * span x uv := by
    unfold gap
    unfold lowerCone at hlo
    unfold upperCone at hhi
    unfold excess at hproduct
    unfold span at hproduct ⊢
    linarith only [hlo, hhi, hproduct]
  have hm := mul_le_mul_of_nonneg_left hgap hqpos.le
  have hm' := mul_le_mul_of_nonneg_left hmax (sub_nonneg.mpr hqL)
  have hcross := (div_lt_iff₀ hd).mp huv
  nlinarith only [hm, hm', hcross]

private noncomputable def smooth (f : X → ℝ) (η : ℝ) (x : X) : ℝ :=
  lower f η (slope f η x) x

private theorem smooth_in_tube {f : X → ℝ} (hfI : ∀ x, f x ∈ Icc (0 : ℝ) 1) {η : ℝ}
    (hη : 0 < η) (hb : ∀ x, BddAbove (range (quotient f η x))) (x : X) :
    |smooth f η x - f x| ≤ η := by
  have hL := slope_nonneg (hb x)
  have hlo := le_csSup (lower_bdd hfI η hL x)
    (mem_range_self (f := lowerCone f η (slope f η x) x) x)
  have hup := csInf_le (upper_bdd hfI η hL x)
    (mem_range_self (f := upperCone f η (slope f η x) x) x)
  change lowerCone f η (slope f η x) x x ≤ smooth f η x at hlo
  change upper f η (slope f η x) x ≤ upperCone f η (slope f η x) x x at hup
  have hcross := cones_intersect hη (hb x)
  change smooth f η x ≤ upper f η (slope f η x) x at hcross
  simp only [lowerCone, upperCone, dist_self, mul_zero, sub_zero, add_zero] at hlo hup
  exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hup, hcross]⟩

private theorem smooth_span {f : X → ℝ} (hfI : ∀ x, f x ∈ Icc (0 : ℝ) 1) {η : ℝ}
    (hη : 0 < η) (hb : ∀ x, BddAbove (range (quotient f η x)))
    (hL : ∀ x, 0 < slope f η x) (x y : X) :
    |smooth f η x - smooth f η y| ≤ slope f η x * dist x y := by
  have directed (a b : X) (hab : slope f η a ≤ slope f η b) :
      |smooth f η a - smooth f η b| ≤ slope f η a * dist a b := by
    let L := slope f η a
    let M := slope f η b
    have hLp : 0 ≤ L := (hL a).le
    have hMp : 0 ≤ M := (hL b).le
    have hU : smooth f η b ≤ smooth f η a + L * dist a b := by
      apply csSup_le ⟨_, mem_range_self b⟩
      rintro _ ⟨u, rfl⟩
      have hu : lowerCone f η L a u ≤ smooth f η a :=
        le_csSup (lower_bdd hfI η hLp a) (mem_range_self u)
      change lowerCone f η M b u ≤ smooth f η a + L * dist a b
      unfold lowerCone at hu ⊢
      have hdist := mul_le_mul_of_nonneg_left (dist_triangle a b u) hLp
      have hm := mul_le_mul_of_nonneg_right hab (dist_nonneg (x := b) (y := u))
      linarith only [hu, hdist, hm]
    have hB : smooth f η b = upper f η M b := cones_agree hfI hη (hb b) (hL b)
    have hA : smooth f η a = upper f η L a := cones_agree hfI hη (hb a) (hL a)
    have hD : smooth f η a - L * dist a b ≤ smooth f η b := by
      rw [hB]
      apply le_csInf ⟨_, mem_range_self b⟩
      rintro _ ⟨u, rfl⟩
      have hu : smooth f η a ≤ upperCone f η L a u := hA.le.trans
        (csInf_le (upper_bdd hfI η hLp a) (mem_range_self u))
      unfold upperCone at hu ⊢
      have hdist := mul_le_mul_of_nonneg_left (dist_triangle a b u) hLp
      have hm := mul_le_mul_of_nonneg_right hab (dist_nonneg (x := b) (y := u))
      linarith only [hu, hdist, hm]
    exact abs_sub_le_iff.mpr ⟨by linarith only [hD], by linarith only [hU]⟩
  rcases le_total (slope f η x) (slope f η y) with h | h
  · exact directed x y h
  · rw [abs_sub_comm, dist_comm]
    exact (directed y x h).trans (mul_le_mul_of_nonneg_right h dist_nonneg)

private theorem smooth_lipConst {f : X → ℝ} (hfI : ∀ x, f x ∈ Icc (0 : ℝ) 1) {η : ℝ}
    (hη : 0 < η) (hb : ∀ x, BddAbove (range (quotient f η x)))
    (hL : ∀ x, 0 < slope f η x) (x : X) :
    lipConst (smooth f η) x = ENNReal.ofReal (slope f η x) := by
  have hup := lipConst_le_of_bound (smooth_span hfI hη hb hL x)
  have hfin := hup.trans_lt ENNReal.ofReal_lt_top
  apply le_antisymm hup
  have hlo := slope_le_of_tube (smooth_in_tube hfI hη hb)
    ENNReal.toReal_nonneg (bound_by_lipConst hfin)
  exact (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mpr hlo

private theorem slope_modulus {f : X → ℝ} {η : ℝ} (hη : 0 < η)
    (hb : ∀ x, BddAbove (range (quotient f η x))) (x y : X)
    (hx : lipConst f x < ⊤) (hy : lipConst f y < ⊤) :
    |slope f η x - slope f η y| ≤
      η⁻¹ * dist x y * (max (lipConst f x).toReal (lipConst f y).toReal)^2 := by
  have one_side (a b : X) (ha : lipConst f a < ⊤) (hb' : lipConst f b < ⊤) :
      slope f η a ≤ slope f η b +
        ((lipConst f a).toReal * (lipConst f b).toReal * dist a b) / η := by
    let A := (lipConst f a).toReal
    let B := (lipConst f b).toReal
    let C := A * B * dist a b / η
    have hA : 0 ≤ A := ENNReal.toReal_nonneg
    have hB : 0 ≤ B := ENNReal.toReal_nonneg
    have hC : 0 ≤ C := by positivity
    apply csSup_le ⟨_, mem_range_self (a, a)⟩
    rintro _ ⟨uv, rfl⟩
    by_cases he : excess f η uv ≤ 0
    · exact (div_nonpos_of_nonpos_of_nonneg he (span_nonneg a uv)).trans
        (add_nonneg (slope_nonneg (hb b)) hC)
    have ep := lt_of_not_ge he
    have hsa : 0 < span a uv := span_pos_of_excess_pos hη ep
    have hsb : 0 < span b uv := span_pos_of_excess_pos hη ep
    have hdist : span b uv ≤ span a uv + 2 * dist a b := by
      unfold span
      have hd₁ := dist_triangle b a uv.1
      have hd₂ := dist_triangle b a uv.2
      rw [dist_comm b a] at hd₁ hd₂
      linarith only [hd₁, hd₂]
    have hp : 0 < quotient f η b uv := div_pos ep hsb
    have hprod : quotient f η b uv * span b uv = excess f η uv := div_mul_cancel₀ _ hsb.ne'
    have hqB : quotient f η b uv ≤ B :=
      (quotient_le_slope (hb b) uv).trans (slope_le_lipConst_toReal hη.le hb')
    have hspan := diff_le_span (bound_by_lipConst ha) uv
    have hweight : 2 * η ≤ A * span a uv := by
      unfold excess at ep
      linarith only [ep, hspan]
    have hcoef : 2 * B * dist a b ≤ C * span a uv := by
      have h := mul_le_mul_of_nonneg_right hweight
        (mul_nonneg hB (dist_nonneg (x := a) (y := b)))
      have hCeq : C * η = A * B * dist a b := div_mul_cancel₀ _ hη.ne'
      apply (le_of_mul_le_mul_right · hη)
      calc
        (2 * B * dist a b) * η ≤ (A * span a uv) * (B * dist a b) := by
          linarith only [h]
        _ = (C * span a uv) * η := by
          calc
            _ = (A * B * dist a b) * span a uv := by ring
            _ = _ := by rw [← hCeq]; ring
    have hbnd := mul_le_mul_of_nonneg_left hdist hp.le
    have hlin := mul_le_mul_of_nonneg_right hqB (show 0 ≤ 2 * dist a b by positivity)
    have hqSlope := mul_le_mul_of_nonneg_right (quotient_le_slope (hb b) uv) hsa.le
    apply (div_le_iff₀ hsa).mpr
    change excess f η uv ≤ (slope f η b + C) * span a uv
    nlinarith only [hprod, hbnd, hlin, hcoef, hqSlope]
  have h₁ := one_side x y hx hy
  have h₂ := one_side y x hy hx
  rw [mul_comm (lipConst f y).toReal, dist_comm y x] at h₂
  have hxy : (lipConst f x).toReal * (lipConst f y).toReal ≤
      (max (lipConst f x).toReal (lipConst f y).toReal)^2 := by
    rw [sq]
    exact mul_le_mul (le_max_left _ _) (le_max_right _ _)
      ENNReal.toReal_nonneg (ENNReal.toReal_nonneg.trans (le_max_left _ _))
  have hc :
      (lipConst f x).toReal * (lipConst f y).toReal * dist x y / η ≤
      η⁻¹ * dist x y * (max (lipConst f x).toReal (lipConst f y).toReal)^2 := by
    calc
      _ ≤ (max (lipConst f x).toReal (lipConst f y).toReal)^2 * dist x y / η :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hxy dist_nonneg) hη.le
      _ = _ := by rw [div_eq_mul_inv]; ring
  exact abs_sub_le_iff.mpr ⟨by linarith only [h₁, hc], by linarith only [h₂, hc]⟩

/-- Every continuous `[0,1]`-valued function has a uniformly close approximation with
pointwise slopes given by the explicit two-endpoint formula. -/
theorem regular_approximation {X : Type} [MetricSpace X] (f : X → ℝ)
    (hf : Continuous f) (hfI : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (η : ℝ) (hη : 0 < η) :
    ∃ g : X → ℝ, (∀ x, |g x - f x| ≤ η) ∧ (∀ x, lipConst g x ≤ lipConst f x) ∧
      (∀ x y, lipConst f x < ⊤ → lipConst f y < ⊤ →
        |(lipConst g x).toReal - (lipConst g y).toReal| ≤
          η⁻¹ * dist x y * (max (lipConst f x).toReal (lipConst f y).toReal)^2) := by
  have hb := slope_bdd hf hfI hη
  by_cases hbig : ∃ uv : X × X, 0 < excess f η uv
  · obtain ⟨uv, hv⟩ := hbig
    have hL : ∀ x, 0 < slope f η x := fun x => slope_pos hη (hb x) hv
    have hEquality x := smooth_lipConst hfI hη hb hL x
    refine ⟨smooth f η, smooth_in_tube hfI hη hb, ?_, ?_⟩
    · intro x
      rw [hEquality x]
      by_cases ht : lipConst f x < ⊤
      · exact (ENNReal.ofReal_le_iff_le_toReal ht.ne).mpr
          (slope_le_lipConst_toReal hη.le ht)
      · exact (le_top : _ ≤ ⊤).trans (le_of_not_gt ht)
    · intro x y hx hy
      rw [hEquality x, hEquality y, ENNReal.toReal_ofReal (hL x).le,
        ENNReal.toReal_ofReal (hL y).le]
      exact slope_modulus hη hb x y hx hy
  · let c := sSup (range f) - η
    refine ⟨fun _ => c, ?_, ?_, ?_⟩
    · intro x
      have hfB : BddAbove (range f) := ⟨1, by
        rintro _ ⟨u, rfl⟩
        exact (hfI u).2⟩
      have hlo : f x ≤ sSup (range f) := le_csSup hfB (mem_range_self x)
      have hup : sSup (range f) ≤ f x + 2 * η := by
        apply csSup_le ⟨_, mem_range_self x⟩
        rintro _ ⟨u, rfl⟩
        have h := le_of_not_gt (fun hh => hbig ⟨(u, x), hh⟩)
        unfold excess at h
        linarith only [h]
      apply abs_le.mpr
      dsimp [c]
      exact ⟨by linarith only [hlo], by linarith only [hup]⟩
    · intro x
      simp [lipConst]
    · intro x y _ _
      have hz (w : X) : lipConst (fun _ : X => c) w = 0 := by simp [lipConst]
      rw [hz, hz]
      simp only [ENNReal.toReal_zero, sub_self, abs_zero]
      positivity

end Smoothing

namespace MetricSmoothing

open scoped ENNReal
open OMA.S_mo_361044

private theorem extended_bound (a b c d : ℝ≥0∞) (r : ℝ) (hr : 0 ≤ r)
    (ha : a ≤ c) (hb : b ≤ d) (hr0 : r = 0 → a = b)
    (h : c < ∞ → d < ∞ → |a.toReal - b.toReal| ≤ r * (max c.toReal d.toReal) ^ 2) :
    max (a - b) (b - a) ≤ ENNReal.ofReal r * (max c d) ^ 2 := by
  by_cases hz : r = 0
  · simp [hz, hr0 hz]
  have hne : ENNReal.ofReal r ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (lt_of_le_of_ne hr (Ne.symm hz))
  by_cases hc : c = ∞
  · simp [hc, pow_two, hne]
  by_cases hd : d = ∞
  · simp [hd, pow_two, hne]
  have hc' : c < ∞ := lt_top_iff_ne_top.2 hc
  have hd' : d < ∞ := lt_top_iff_ne_top.2 hd
  have hoa := ENNReal.ofReal_toReal (lt_of_le_of_lt ha hc').ne
  have hob := ENNReal.ofReal_toReal (lt_of_le_of_lt hb hd').ne
  have hab : ENNReal.ofReal (a.toReal - b.toReal) = a - b := by
    rw [ENNReal.ofReal_sub a.toReal ENNReal.toReal_nonneg, hoa, hob]
  have hba : ENNReal.ofReal (b.toReal - a.toReal) = b - a := by
    rw [ENNReal.ofReal_sub b.toReal ENNReal.toReal_nonneg, hob, hoa]
  have hm : ENNReal.ofReal (max c.toReal d.toReal) = max c d := by
    rw [ENNReal.ofReal_max, ENNReal.ofReal_toReal hc, ENNReal.ofReal_toReal hd]
  have hm0 : 0 ≤ max c.toReal d.toReal := le_trans ENNReal.toReal_nonneg (le_max_left _ _)
  have H := ENNReal.ofReal_le_ofReal (h hc' hd')
  rw [ENNReal.ofReal_mul hr, ENNReal.ofReal_pow hm0, hm] at H
  refine max_le ?_ ?_
  · rw [← hab]
    exact (ENNReal.ofReal_le_ofReal (le_abs_self _)).trans H
  · rw [← hba]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) H
    rw [show b.toReal - a.toReal = -(a.toReal - b.toReal) by ring]
    exact neg_le_abs _

theorem registered_of_regular_approximation
    (approximation : ∀ {X : Type} [MetricSpace X] (f : X → ℝ),
      Continuous f → (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) →
      ∀ η : ℝ, 0 < η →
        ∃ g : X → ℝ, (∀ x, |g x - f x| ≤ η) ∧
          (∀ x, lipConst g x ≤ lipConst f x) ∧
          (∀ x y, lipConst f x < ∞ → lipConst f y < ∞ →
            |(lipConst g x).toReal - (lipConst g y).toReal| ≤
              η⁻¹ * dist x y * (max (lipConst f x).toReal (lipConst f y).toReal) ^ 2)) :
    type_of% @OMA.S_mo_361044.main := by
  intro X _ f hf hfI η hη
  obtain ⟨g, hg, hlocal, hdifference⟩ := approximation f hf hfI η hη
  let h : X → ℝ := fun x => (g x - f x) / η
  have reconstruction : (fun x => f x + η * h x) = g := by
    funext x
    dsimp [h]
    field_simp
    ring
  refine ⟨h, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨hl, hu⟩ := abs_le.mp (hg x)
    exact ⟨(le_div_iff₀ hη).2 (by linarith), (div_le_iff₀ hη).2 (by simpa using hu)⟩
  · simpa only [reconstruction] using hlocal
  · rw [reconstruction]
    intro x y _
    refine extended_bound _ _ _ _ _ (by positivity) (hlocal x) (hlocal y) ?_ (hdifference x y)
    intro hz
    have hd : dist x y = 0 := (mul_eq_zero.mp hz).resolve_left (inv_pos.mpr hη).ne'
    exact congrArg (lipConst g) (dist_eq_zero.mp hd)


end MetricSmoothing

theorem OMA.solution : type_of% @OMA.S_mo_361044.main :=
  MetricSmoothing.registered_of_regular_approximation (@Smoothing.regular_approximation)
