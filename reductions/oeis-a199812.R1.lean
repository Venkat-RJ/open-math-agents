import OMAStatements.S_oeis_a199812

namespace OMA.R_oeis_a199812_R1

open Asymptotics Filter OMA.S_oeis_a199812
open scoped Topology

private theorem eventually_ratio_lt {a b : ℕ → ℝ} (hb : Tendsto b atTop atTop) {c r : ℝ}
    (hcr : c < r)
    (hstep : ∀ᶠ n in atTop, a (n + 1) - a n ≤ c * (b (n + 1) - b n)) :
    ∀ᶠ n in atTop, a n / b n < r := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hstep
  have hbound : ∀ n ≥ N, a n - c * b n ≤ a N - c * b N := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => linarith only [ih, hN n hn]
  filter_upwards [eventually_ge_atTop N, hb.eventually_gt_atTop 0,
    hb.eventually_gt_atTop ((a N - c * b N) / (r - c))] with n hn hbpos hr
  apply (div_lt_iff₀ hbpos).2
  have hab := (div_lt_iff₀ (sub_pos.mpr hcr)).1 hr
  linarith only [hbound n hn, hab]

/-- The Stolz–Cesàro theorem for a real denominator with eventually positive increments. -/
private theorem tendsto_ratio_of_forward_diff {a b : ℕ → ℝ} {L : ℝ}
    (hb : Tendsto b atTop atTop) (hmono : ∀ᶠ n in atTop, b n < b (n + 1))
    (h : Tendsto (fun n => (a (n + 1) - a n) / (b (n + 1) - b n)) atTop (𝓝 L)) :
    Tendsto (fun n => a n / b n) atTop (𝓝 L) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro r hr
    let c := (L + r) / 2
    have hrc : r < c := by dsimp [c]; linarith
    have hcl : c < L := by dsimp [c]; linarith
    have hstep : ∀ᶠ n in atTop, -a (n + 1) - (-a n) ≤ (-c) * (b (n + 1) - b n) := by
      filter_upwards [h.eventually_const_lt hcl, hmono] with n hdc hm
      have hs := (lt_div_iff₀ (sub_pos.mpr hm)).1 hdc
      linarith only [hs]
    have he := eventually_ratio_lt (a := fun n => -a n) hb (neg_lt_neg hrc) hstep
    filter_upwards [he] with n hn
    change -a n / b n < -r at hn
    simpa only [neg_div, neg_lt_neg_iff] using hn
  · intro r hr
    let c := (L + r) / 2
    have hlc : L < c := by dsimp [c]; linarith
    have hcr : c < r := by dsimp [c]; linarith
    apply eventually_ratio_lt hb hcr
    filter_upwards [h.eventually_lt_const hlc, hmono] with n hdc hm
    exact (div_lt_iff₀ (sub_pos.mpr hm)).1 hdc |>.le

private theorem model_pos {d p : ℝ} (hd : 0 < d) {n : ℕ} (hn : 0 < n) :
    0 < d ^ n * (n : ℝ) ^ p := by
  positivity

private theorem model_atTop {d : ℝ} (hd : 1 < d) (p : ℝ) :
    Tendsto (fun n : ℕ => d ^ n * (n : ℝ) ^ p) atTop atTop := by
  have hd0 : 0 < d := zero_lt_one.trans hd
  have he := (tendsto_exp_mul_div_rpow_atTop (-p) (Real.log d)
    (Real.log_pos hd)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  refine he.congr' ?_
  filter_upwards with n
  change Real.exp (Real.log d * (n : ℝ)) / (n : ℝ) ^ (-p) = d ^ n * (n : ℝ) ^ p
  rw [mul_comm (Real.log d), Real.exp_nat_mul, Real.exp_log hd0,
    Real.rpow_neg (by positivity), div_inv_eq_mul]

private theorem model_succ_ratio {d : ℝ} (hd : 0 < d) (p : ℝ) :
    Tendsto (fun n => (d ^ (n + 1) * ((n + 1 : ℕ) : ℝ) ^ p) / (d ^ n * (n : ℝ) ^ p)) atTop (𝓝 d) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hone : Tendsto (fun n : ℕ => 1 + (n : ℝ)⁻¹) atTop (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hcast.inv_tendsto_atTop
  have hrpow : Tendsto (fun n : ℕ => (1 + (n : ℝ)⁻¹) ^ p) atTop (𝓝 (1 : ℝ)) := by
    simpa using hone.rpow_const (p := p) (.inl one_ne_zero)
  have h := hrpow.const_mul d
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hcastpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdiv : ((n : ℝ) + 1) / n = 1 + (n : ℝ)⁻¹ := by
    rw [add_div, div_self hcastpos.ne', one_div]
  have hrpos : 0 < (n : ℝ) ^ p := Real.rpow_pos_of_pos hcastpos p
  have hpowpos : 0 < d ^ n := pow_pos hd n
  simp only [Nat.cast_add, Nat.cast_one, pow_succ]
  rw [← hdiv, Real.div_rpow (by positivity) (by positivity)]
  field_simp

/-- Subtracting a constant from each summand does not affect the leading
asymptotic of cumulative counts with exponential growth. -/
private theorem cumulative_asymptotic {a r b : ℕ → ℝ} {c d : ℝ} (hd : 1 < d)
    (hb : Tendsto b atTop atTop)
    (hpos : ∀ n : ℕ, 0 < n → 0 < b n)
    (hratio : Tendsto (fun n => b (n + 1) / b n) atTop (𝓝 d))
    (hinc : ∀ᶠ n in atTop, a (n + 1) - a n = r (n + 1) - 1)
    (hr : Tendsto (fun n => r n / b n) atTop (𝓝 c)) :
    Tendsto (fun n => a n / b n) atTop (𝓝 (c / (1 - 1 / d))) := by
  have hd0 : 0 < d := zero_lt_one.trans hd
  have hmono : ∀ᶠ n in atTop, b n < b (n + 1) := by
    filter_upwards [hratio.eventually_const_lt hd, eventually_gt_atTop (0 : ℕ)] with n hrn hn
    simpa only [one_mul] using (lt_div_iff₀ (hpos _ hn)).1 hrn
  have hr' := hr.comp (tendsto_add_atTop_nat 1)
  have hone := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hb
  have hnum := (hr'.mul hratio).sub hone
  have hden := hratio.sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hf := hnum.div hden (sub_ne_zero.mpr hd.ne')
  have hc : (c * d - 0) / (d - 1) = c / (1 - 1 / d) := by
    have hh : (1 : ℝ) - 1 / d ≠ 0 := sub_ne_zero.mpr
      ((div_lt_one hd0).2 hd).ne'
    rw [sub_zero]
    field_simp
  rw [hc] at hf
  refine tendsto_ratio_of_forward_diff hb hmono (hf.congr' ?_)
  filter_upwards [hinc, hmono, eventually_gt_atTop (0 : ℕ)] with n hstep hm hn
  have hp := (hpos _ hn).ne'
  have hs := (hpos _ (by omega : 0 < n + 1)).ne'
  have hdif := sub_ne_zero.mpr hm.ne'
  have hrn : b (n + 1) / b n - 1 ≠ 0 := by
    exact sub_ne_zero.mpr (((lt_div_iff₀ (hpos _ hn)).2 (by simpa using hm)).ne')
  change (r (n + 1) / b (n + 1) * (b (n + 1) / b n) -
    1 / b n) / (b (n + 1) / b n - 1) =
    (a (n + 1) - a n) / (b (n + 1) - b n)
  rw [hstep]
  field_simp

/-- The rooted-tree recurrence determines the increments of the tower count. -/
def H1 : Prop :=
  ∀ r : ℕ → ℕ, r 0 = 0 → r 1 = 1 →
    (∀ n : ℕ, 1 ≤ n →
      n * r (n + 1) = ∑ k ∈ Finset.Icc 1 n,
        (∑ j ∈ k.divisors, j * r j) * r (n + 1 - k)) →
    ∀ n : ℕ, 1 ≤ n → a (n + 1) + 1 = a n + r (n + 1)

/-- Otter's asymptotic and constant bounds for the rooted-tree recurrence. -/
def H2 : Prop :=
  ∃ (r : ℕ → ℕ) (β d : ℝ),
    r 0 = 0 ∧ r 1 = 1 ∧
    (∀ n : ℕ, 1 ≤ n →
      n * r (n + 1) = ∑ k ∈ Finset.Icc 1 n,
        (∑ j ∈ k.divisors, j * r j) * r (n + 1 - k)) ∧
    2.955765 ≤ d ∧ d < 2.955766 ∧
    0.664861 ≤ β / (1 - 1 / d) ∧ β / (1 - 1 / d) < 0.664862 ∧
    Tendsto (fun n : ℕ => (r n : ℝ) / (d ^ n * (n : ℝ) ^ (-(3 : ℝ) / 2))) atTop (𝓝 β)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a199812.main := by
  rintro hrec ⟨r, β, d, hzero, hone, hEuler, hdlo, hdhi, hclo, hchi, hOtter⟩
  let c := β / (1 - 1 / d)
  let p : ℝ := -(3 : ℝ) / 2
  let b (n : ℕ) : ℝ := d ^ n * (n : ℝ) ^ p
  refine ⟨c, d, hclo, hchi, hdlo, hdhi, ?_⟩
  have hd : 1 < d := by linarith
  have hd0 : 0 < d := zero_lt_one.trans hd
  have hc : c ≠ 0 := ne_of_gt ((by norm_num : (0 : ℝ) < 0.664861).trans_le hclo)
  have hstep : ∀ᶠ n in atTop, (a (n + 1) : ℝ) - a n = (r (n + 1) : ℝ) - 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
    have hnat := hrec r hzero hone hEuler n hn
    have hreal : (a (n + 1) : ℝ) + 1 = a n + (r (n + 1) : ℝ) := by
      exact_mod_cast hnat
    linarith only [hreal]
  have hbpos (n : ℕ) (hn : 0 < n) : 0 < b n := model_pos (p := p) hd0 hn
  have hsum := cumulative_asymptotic (a := fun n => (a n : ℝ))
    (b := b) (r := fun n => (r n : ℝ)) hd (model_atTop hd p) hbpos
    (model_succ_ratio hd0 p) hstep hOtter
  change Tendsto (fun n => (a n : ℝ) / b n) atTop (𝓝 c) at hsum
  have hnorm := hsum.div_const c
  rw [div_self hc] at hnorm
  apply isEquivalent_of_tendsto_one
  refine hnorm.congr' (Eventually.of_forall fun n => ?_)
  change ((a n : ℝ) / b n) / c =
    (a n : ℝ) / (c * d ^ n * (n : ℝ) ^ (-(3 : ℝ) / 2))
  rw [div_div]
  congr 1
  change (d ^ n * (n : ℝ) ^ p) * c = c * d ^ n * (n : ℝ) ^ p
  ring

end OMA.R_oeis_a199812_R1
