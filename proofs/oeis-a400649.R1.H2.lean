import OMAReductions.R_oeis_a400649_R1

namespace OMA.P_oeis_a400649_R1_H2

open Function OMA.S_oeis_a400649

private noncomputable def gain (q x : ℝ) : ℝ := x ^ 2 / (2 * (q + x))

private noncomputable def excess (q : ℕ) : ℕ → ℕ
  | 0 => q ^ 2 - q
  | t + 1 => ⌊gain q (excess q t)⌋₊

private noncomputable def E (q t : ℕ) : ℝ :=
  2 * (q : ℝ) / ((((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ (2 ^ t) - 1)

private theorem step_excess (q e : ℕ) (hq : 2 ≤ q) :
    step q (q + e) = q + ⌊gain q e⌋₊ := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hsum : (0 : ℝ) < (q : ℝ) + e := by positivity
  have hidentity : ((((q : ℝ) + e) + (q : ℝ) ^ 2 / ((q : ℝ) + e)) / 2) =
      gain q e + q := by
    unfold gain
    field_simp
    ring
  have hround :
      step q (q + e) =
        ⌊(((q : ℝ) + e) + (q : ℝ) ^ 2 / ((q : ℝ) + e)) / 2⌋₊ := by
    unfold step
    rw [Nat.floor_div_ofNat]
    rw [show (q : ℝ) + e = ((q + e : ℕ) : ℝ) by simp]
    rw [add_comm ((q + e : ℕ) : ℝ), Nat.floor_add_natCast (by positivity)]
    rw [show (q : ℝ) ^ 2 = ((q ^ 2 : ℕ) : ℝ) by simp,
      Nat.floor_div_eq_div, Nat.add_comm]
  rw [hround, hidentity, Nat.floor_add_natCast (by unfold gain; positivity), Nat.add_comm]

private theorem iterates_excess {q : ℕ} (hq : 2 ≤ q) (t : ℕ) :
    (step q)^[t] (q ^ 2) = q + excess q t := by
  induction t with
  | zero =>
      simp only [Function.iterate_zero_apply, excess]
      have hsq : q ≤ q ^ 2 := by nlinarith
      exact (Nat.add_sub_of_le hsq).symm
  | succ t ih =>
      rw [iterate_succ_apply', ih, step_excess q (excess q t) hq]
      rfl

private theorem gain_bounds {q x y : ℝ} (hq : 0 < q) (hx : 0 ≤ x) (hxy : x ≤ y) :
    0 ≤ gain q y - gain q x ∧
      gain q y - gain q x ≤ (y - x) / 2 ∧
      (y ≤ q / 8 → gain q y - gain q x ≤ (y - x) / 8) := by
  have hy : 0 ≤ y := hx.trans hxy
  have hqx : 0 < q + x := by positivity
  have hqy : 0 < q + y := by positivity
  let K := (q * (x + y) + x * y) / (2 * (q + x) * (q + y))
  have hform : gain q y - gain q x = (y - x) * K := by
    dsimp [gain, K]
    field_simp
    ring
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hKhalf : K ≤ 1 / 2 := by
    dsimp [K]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg q]
  have hKsmall (hsmall : y ≤ q / 8) : K ≤ 1 / 8 := by
    have hxs := hxy.trans hsmall
    have hxyb : x * y ≤ (q / 8) ^ 2 := by
      calc
        x * y ≤ (q / 8) * y := mul_le_mul_of_nonneg_right hxs hy
        _ ≤ (q / 8) * (q / 8) := mul_le_mul_of_nonneg_left hsmall (by positivity)
        _ = (q / 8) ^ 2 := by ring
    have hqs : q * (x + y) ≤ q * (q / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) hq.le
    dsimp [K]
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg q]
  rw [hform]
  refine ⟨mul_nonneg (sub_nonneg.mpr hxy) hK0, ?_, fun hsmall => ?_⟩
  · calc
      (y - x) * K ≤ (y - x) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hKhalf (sub_nonneg.mpr hxy)
      _ = (y - x) / 2 := by ring
  · calc
      (y - x) * K ≤ (y - x) * (1 / 8) :=
        mul_le_mul_of_nonneg_left (hKsmall hsmall) (sub_nonneg.mpr hxy)
      _ = (y - x) / 8 := by ring

private theorem ratio_gt_one {q : ℕ} (hq : 2 ≤ q) :
    1 < ((q : ℝ) + 1) / ((q : ℝ) - 1) := by
  have hqr : (2 : ℝ) ≤ q := by exact_mod_cast hq
  apply (lt_div_iff₀ (by linarith)).mpr
  linarith

private theorem E_succ {q : ℕ} (hq : 2 ≤ q) (t : ℕ) :
    E q (t + 1) = gain q (E q t) := by
  let R := (((q : ℝ) + 1) / ((q : ℝ) - 1)) ^ (2 ^ t)
  have hR : 1 < R := by
    dsimp [R]
    exact one_lt_pow₀ (ratio_gt_one hq) (by positivity)
  have hqr : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hR0 : 0 < R - 1 := by linarith
  have hR2 : 0 < R ^ 2 - 1 := by nlinarith
  have hg : 0 < (q : ℝ) + 2 * (q : ℝ) / (R - 1) := by positivity
  unfold E
  rw [Nat.pow_succ, pow_mul]
  change 2 * (q : ℝ) / (R ^ 2 - 1) = gain q (2 * (q : ℝ) / (R - 1))
  unfold gain
  field_simp
  ring

private theorem current_error {q : ℕ} (hq : 2 ≤ q) (t : ℕ) :
    (excess q t : ℝ) ≤ E q t ∧ E q t < (excess q t : ℝ) + 2 := by
  induction t with
  | zero =>
      have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
      have hden : (q : ℝ) - 1 ≠ 0 := by linarith
      have hsq : q ≤ q ^ 2 := by nlinarith
      have hE : E q 0 = (q : ℝ) ^ 2 - q := by
        unfold E
        norm_num
        field_simp
        ring
      simp only [excess, Nat.cast_sub hsq, Nat.cast_pow, hE]
      constructor <;> linarith
  | succ t ih =>
      have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
      have hg := gain_bounds hqR (show 0 ≤ (excess q t : ℝ) by positivity) ih.1
      have hgain0 : 0 ≤ gain q (excess q t) := by unfold gain; positivity
      have hfloor := Nat.floor_le hgain0
      have hfloor' := Nat.lt_floor_add_one (gain q (excess q t))
      rw [E_succ hq t]
      simp only [excess]
      constructor <;> linarith [hg.1, hg.2.1, ih.2]

private theorem crossing_excess {q t m : ℕ} (hq : 2 ≤ q)
    (hsmall : E q t ≤ (q : ℝ) / 8) (hlower : (m : ℝ) + 5 / 4 ≤ E q (t + 1))
    (hupper : E q (t + 1) < (m : ℝ) + 2) :
    excess q (t + 1) = m + 1 := by
  obtain ⟨hle, hgap⟩ := current_error hq t
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hsharper := (gain_bounds hqR (show 0 ≤ (excess q t : ℝ) by positivity) hle).2.2 hsmall
  have hfloor := Nat.lt_floor_add_one (gain q (excess q t))
  have hleft : (m : ℝ) < excess q (t + 1) := by
    rw [E_succ hq t] at hlower
    simp only [excess]
    linarith
  have hright : (excess q (t + 1) : ℝ) < (m : ℝ) + 2 :=
    (current_error hq (t + 1)).1.trans_lt hupper
  have hleftNat : m < excess q (t + 1) := by exact_mod_cast hleft
  have hrightNat : excess q (t + 1) < m + 2 := by exact_mod_cast hright
  omega

private theorem fixed_orbit {q : ℕ} (hq : 2 ≤ q) (j : ℕ) :
    (step q)^[j] q = q := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [iterate_succ_apply', ih]
      simpa [gain] using step_excess q 0 hq

private theorem first_hit_after {q t : ℕ} (hq : 2 ≤ q)
    (hprev : (step q)^[t] (q ^ 2) ≠ q)
    (hhit : (step q)^[t + 1] (q ^ 2) = q) : FirstHit q (t + 1) := by
  refine ⟨hhit, ?_⟩
  intro i hi
  change (step q)^[i] (q ^ 2) = q at hi
  by_contra! hlt
  have hsplit : t - i + i = t := Nat.sub_add_cancel (by omega)
  apply hprev
  rw [← hsplit, iterate_add_apply, hi, fixed_orbit hq]

end OMA.P_oeis_a400649_R1_H2

open OMA.S_oeis_a400649 OMA.P_oeis_a400649_R1_H2 in
theorem OMA.solution : OMA.R_oeis_a400649_R1.H2 := by
  intro q m t hq hsquare hwindow
  have hq' : 2 ≤ q + 1 := by omega
  have hqwin := hwindow q (Or.inl rfl)
  have hq'win := hwindow (q + 1) (Or.inr rfl)
  have hqcross := crossing_excess hq hqwin.1 hqwin.2.1 hqwin.2.2
  have hq'cross := crossing_excess hq' hq'win.1 hq'win.2.1 hq'win.2.2
  have hs : (m : ℝ) ^ 2 = 2 * (q : ℝ) + 1 := by exact_mod_cast hsquare
  have hqR : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hfull : gain q ((m : ℝ) + 1) = 1 := by
    unfold gain
    apply (div_eq_iff (by positivity)).mpr
    nlinarith
  have hpast : gain ((q : ℝ) + 1) ((m : ℝ) + 1) < 1 := by
    unfold gain
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  have hN1 : excess q (t + 2) = 1 := by
    change ⌊gain q (excess q (t + 1))⌋₊ = 1
    simp only [hqcross, Nat.cast_add, Nat.cast_one, hfull, Nat.floor_one]
  have hN2 : excess q (t + 3) = 0 := by
    change ⌊gain q (excess q (t + 2))⌋₊ = 0
    rw [hN1, Nat.cast_one]
    apply Nat.floor_eq_zero.mpr
    unfold gain
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  have hN1' : excess (q + 1) (t + 2) = 0 := by
    change ⌊gain (q + 1 : ℕ) (excess (q + 1) (t + 1))⌋₊ = 0
    rw [hq'cross, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    exact Nat.floor_eq_zero.mpr hpast
  constructor
  · apply first_hit_after hq
    · rw [iterates_excess hq, hN1]
      omega
    · rw [iterates_excess hq, hN2, add_zero]
  · apply first_hit_after hq'
    · rw [iterates_excess hq', hq'cross]
      omega
    · rw [iterates_excess hq', hN1', add_zero]
