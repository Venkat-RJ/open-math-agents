import Mathlib

/-! The positive convolution step for the local Puiseux argument in MO 234526.
Source: https://mathoverflow.net/questions/234526 -/

namespace MO234526

open Filter Topology

/-- A submultiplicative two-sided weight equivalent to n^s as n tends to infinity. -/
noncomputable def weight (s : ℝ) (n : ℤ) : ℝ := (1+|(n:ℝ)|)^s

theorem weight_positive (s : ℝ) (n : ℤ) : 0 < weight s n := by
  apply Real.rpow_pos_of_pos
  positivity

theorem weight_shift {s : ℝ} (hs : 0 ≤ s) (n j : ℤ) :
    weight s n ≤ weight s (n-j) * weight s j := by
  have h := abs_add_le ((n:ℝ)-j) (j:ℝ)
  rw [sub_add_cancel] at h
  unfold weight
  rw [←Real.mul_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ hs
  push_cast
  nlinarith [mul_nonneg (abs_nonneg ((n:ℝ)-j)) (abs_nonneg (j:ℝ))]

theorem global_bound {u : ℤ → ℝ} {C : ℝ} (hp : ∀ n, 0 ≤ u n)
    (hz : ∀ n < 0, u n = 0) (hb : ∀ᶠ n in atTop, u n ≤ C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, u n ≤ M := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hb
  let T := ∑ j ∈ Finset.Icc 0 N, u j
  have ht : 0 ≤ T := Finset.sum_nonneg (fun j _ => hp j)
  refine ⟨max C T,ht.trans (le_max_right ..),?_⟩
  intro n
  by_cases neg : n<0
  · exact (hz n neg) ▸ ht.trans (le_max_right ..)
  by_cases large : N≤n
  · exact (hN n large).trans (le_max_left ..)
  · have hem : n ∈ Finset.Icc 0 N := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    exact (Finset.single_le_sum (fun j _ => hp j) hem).trans (le_max_right ..)

noncomputable def convolution (K a : ℤ → ℝ) (n : ℤ) : ℝ := ∑' j : ℤ, K j * a (n-j)

/-- A nonnegative, sufficiently rapidly decaying convolution kernel with K(0)>0
transfers finite nonzero smoothed asymptotics to a positive finite coefficient limsup. -/
theorem positive_limsup {s L : ℝ} (hs : 0 ≤ s) (hL : 0 < L) {K a : ℤ → ℝ}
    (hk : ∀ j, 0 ≤ K j) (hk0 : 0 < K 0) (ha : ∀ n, 0 ≤ a n)
    (hz : ∀ n < 0, a n=0)
    (hK : Summable fun j => K j * weight s j)
    (hconv : ∀ n, Summable fun j => K j*a (n-j))
    (ht : Tendsto (fun n => weight s n * convolution K a n) atTop (𝓝 L)) :
    (∃ M : ℝ, ∀ n, weight s n*a n ≤ M) ∧
    0 < limsup (fun n => weight s n*a n) atTop := by
  let u := fun n => weight s n * a n
  have hu n : 0 ≤ u n := mul_nonneg (weight_positive ..).le (ha n)
  have hterm n : K 0 * u n ≤ weight s n * convolution K a n := by
    have q := (hconv n).le_tsum 0 (fun j _ => mul_nonneg (hk j) (ha _))
    simp only [sub_zero] at q
    simpa only [u,mul_left_comm,convolution] using mul_le_mul_of_nonneg_left q (weight_positive s n).le
  have hev : ∀ᶠ n in atTop, u n ≤ (L+1)/(K 0) := by
    filter_upwards [ht.eventually_lt_const (show L<L+1 by linarith)] with n hn
    apply (le_div_iff₀ hk0).mpr
    simpa only [mul_comm] using (hterm n).trans hn.le
  obtain ⟨M,hM,hub⟩ := global_bound hu (fun n hn => by simp [u,hz n hn]) hev
  refine ⟨⟨M,hub⟩,?_⟩
  have hnz : ¬ Tendsto u atTop (𝓝 0) := by
    intro hzero
    let f := fun (n j : ℤ) => weight s n * (K j * a (n-j))
    have nonneg n j : 0 ≤ f n j := mul_nonneg (weight_positive ..).le (mul_nonneg (hk j) (ha _))
    have upper n j : f n j ≤ K j * weight s j * u (n-j) := by
      dsimp [f,u]
      calc
        _ ≤ (weight s (n-j) * weight s j) * (K j * a (n-j)) :=
          mul_le_mul_of_nonneg_right (weight_shift hs n j) (mul_nonneg (hk _) (ha _))
        _ = _ := by ring
    have bound j : 0 ≤ K j * weight s j := mul_nonneg (hk j) (weight_positive ..).le
    have hf j : Tendsto (fun n => f n j) atTop (𝓝 0) := by
      have hshift : Tendsto (fun n : ℤ => n-j) atTop atTop := by
        simpa only [sub_eq_add_neg,id_eq] using tendsto_atTop_add_const_right atTop (-j) (tendsto_id (α := ℤ))
      apply squeeze_zero (fun n => nonneg n j) (fun n => upper n j)
      simpa using (hzero.comp hshift).const_mul (K j*weight s j)
    have hdom : ∀ᶠ n in atTop, ∀ j, ‖f n j‖ ≤ (K j*weight s j)*M := by
      filter_upwards with n j
      rw [Real.norm_eq_abs,abs_of_nonneg (nonneg n j)]
      exact (upper n j).trans (mul_le_mul_of_nonneg_left (hub _) (bound j))
    have total := tendsto_tsum_of_dominated_convergence (hK.mul_right M) hf hdom
    have hout : Tendsto (fun n => weight s n * convolution K a n) atTop (𝓝 0) := by
      simpa [f,tsum_mul_left,convolution] using total
    exact hL.ne (tendsto_nhds_unique hout ht)
  have freq : ∃ ε : ℝ, 0<ε ∧ ∃ᶠ n in atTop, ε ≤ u n := by
    by_contra! h
    apply hnz
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    have hε := h ε he
    filter_upwards [hε] with n hn
    simpa [Real.dist_eq,abs_of_nonneg (hu n)] using hn
  obtain ⟨ε,he,hf⟩ := freq
  exact he.trans_le (le_limsup_of_frequently_le hf ⟨M,Filter.eventually_map.mpr (Eventually.of_forall hub)⟩)

/-- Remove the auxiliary +1 in the weight and restrict to the positive coefficient indices. -/
theorem natural_power {s : ℝ} (hs : 0 ≤ s) {a : ℤ → ℝ} (ha : ∀ n, 0 ≤ a n)
    (hub : ∃ M : ℝ, ∀ n, weight s n*a n ≤ M)
    (hl : 0 < limsup (fun n : ℤ => weight s n*a n) atTop) :
    (∃ M : ℝ, ∀ n : ℕ, (n : ℝ)^s*a n ≤ M) ∧
      0 < limsup (fun n : ℕ => (n : ℝ)^s*a n) atTop := by
  obtain ⟨M,hm⟩ := hub
  have under n : ((n:ℕ):ℝ)^s*a n ≤ M := by
    apply le_trans _ (hm (n:ℤ))
    apply mul_le_mul_of_nonneg_right _ (ha _)
    apply Real.rpow_le_rpow (by positivity) _ hs
    simp [abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  refine ⟨⟨M,under⟩,?_⟩
  let A := limsup (fun n : ℤ => weight s n*a n) atTop
  have hA : 0<A := hl
  have freq : ∃ᶠ n : ℤ in atTop, A/2 < weight s n*a n := by
    apply frequently_lt_of_lt_limsup (hu := ?_) (show A/2<A by linarith)
    refine ⟨0, fun t ht => ?_⟩
    obtain ⟨n, hn⟩ := (Filter.eventually_map.mp ht).exists
    exact (mul_nonneg (weight_positive ..).le (ha n)).trans hn
  have htwo : (0:ℝ) < 2^s := Real.rpow_pos_of_pos (by norm_num) _
  have freq' : ∃ᶠ n : ℕ in atTop, (A/2)/2^s ≤ (n:ℝ)^s*a n := by
    apply frequently_atTop.mpr
    intro N
    obtain ⟨k,hk,hu⟩ := frequently_atTop.mp freq (max 1 (N:ℤ))
    have hk1 : (1:ℤ) ≤ k := (le_max_left ..).trans hk
    have hk0 : 0≤k := by omega
    refine ⟨k.toNat,by omega,?_⟩
    rw [Int.toNat_of_nonneg hk0]
    have hkR : (1:ℝ)≤k := by exact_mod_cast hk1
    have hv : weight s k ≤ (2:ℝ)^s*(k:ℝ)^s := by
      unfold weight
      rw [abs_of_nonneg (by positivity : 0≤(k:ℝ)),←Real.mul_rpow (by norm_num) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hs
    apply (div_le_iff₀ htwo).mpr
    have hkr : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hk0
    rw [hkr]
    have he := hu.le.trans (mul_le_mul_of_nonneg_right hv (ha k))
    convert he using 1
    ring
  exact (div_pos (half_pos hA) htwo).trans_le
    (le_limsup_of_frequently_le freq' ⟨M,Filter.eventually_map.mpr (.of_forall under)⟩)

/-- The coefficient conclusion of MO234526 under the positive local smoothing estimate. -/
theorem coefficient_consequence {L : ℝ} (hL : 0 < L) {K a : ℤ → ℝ}
    (hk : ∀ j, 0 ≤ K j) (hk0 : 0 < K 0) (ha : ∀ n, 0 ≤ a n)
    (hz : ∀ n < 0, a n = 0)
    (hK : Summable fun j => K j * weight (7/2) j)
    (hconv : ∀ n, Summable fun j => K j * a (n-j))
    (ht : Tendsto (fun n => weight (7/2) n * convolution K a n) atTop (𝓝 L)) :
    (∃ M : ℝ, ∀ n : ℕ, (n : ℝ)^(7/2:ℝ) * a n ≤ M) ∧
      0 < limsup (fun n : ℕ => (n : ℝ)^(7/2:ℝ) * a n) atTop := by
  obtain ⟨hub, hlim⟩ := positive_limsup (by norm_num) hL hk hk0 ha hz hK hconv ht
  exact natural_power (by norm_num) ha hub hlim

end MO234526
