import Mathlib

/-!
# Word distance on the finite Heisenberg group

For the two standard generators and their inverses, a horizontal shortest
word can reach every central coordinate if the rectangle of horizontal side
lengths has area at least the modulus minus one. The word-rearrangement
argument appears in Diaconis and Saloff-Coste (1994), Lemma 4.1.
-/
namespace HeisenbergDistance

structure Point (n : ℕ) where
  x : ZMod n
  y : ZMod n
  z : ZMod n

inductive Letter where
  | x (positive : Bool)
  | y (positive : Bool)

def sign (u : Bool) : ZMod n := if u then 1 else -1

@[simp] theorem sign_sq (u : Bool) : sign (n := n) u * sign u = 1 := by
  cases u <;> simp [sign]

/-- Left multiplication by a standard horizontal generator or its inverse,
in coordinates (top middle, middle right, top right). -/
def step : Letter → Point n → Point n
  | .x u, p => ⟨sign u + p.x, p.y, sign u * p.y + p.z⟩
  | .y v, p => ⟨p.x, sign v + p.y, p.z⟩

def endpoint {n : ℕ} : List Letter → Point n
  | [] => ⟨0, 0, 0⟩
  | l :: w => step l (endpoint w)

private theorem shuffle (u v : Bool) (a b t : ℕ) (ht : t ≤ a*b) :
    ∃ w : List Letter, w.length = a+b ∧
      endpoint w = (⟨sign u * (a : ZMod n), sign v * (b : ZMod n), sign u * sign v * (t : ZMod n)⟩ : Point n) := by
  induction a generalizing b t with
  | zero =>
    have : t = 0 := by simpa using ht
    subst t
    induction b with
    | zero => exact ⟨[], by simp [endpoint]⟩
    | succ b ih =>
      obtain ⟨w, hw, hp⟩ := ih (by simp)
      refine ⟨.y v :: w, by simp [hw], ?_⟩
      simp [endpoint, hp, step, Nat.cast_succ]
      all_goals ring
  | succ a ia =>
    induction b generalizing t with
    | zero =>
      have : t = 0 := by simpa using ht
      subst t
      obtain ⟨w, hw, hp⟩ := ia 0 0 (by simp)
      refine ⟨.x u :: w, by simp [hw], ?_⟩
      simp [endpoint, hp, step, Nat.cast_succ]
      all_goals ring
    | succ b ib =>
      by_cases h : t ≤ (a+1)*b
      · obtain ⟨w, hw, hp⟩ := ib t h
        refine ⟨.y v :: w, by simp [hw, Nat.add_assoc], ?_⟩
        simp [endpoint, hp, step, Nat.cast_succ]
        all_goals ring
      · have hl : b + 1 ≤ t := by nlinarith [Nat.succ_mul a b]
        have hr : t - (b+1) ≤ a*(b+1) := by
          rw [Nat.succ_mul] at ht
          omega
        obtain ⟨w, hw, hp⟩ := ia (b+1) (t-(b+1)) hr
        refine ⟨.x u :: w, by simp [hw]; omega, ?_⟩
        have he : (↑(t-(b+1)) : ZMod n) + (b+1) = t := by
          simpa only [Nat.cast_add, Nat.cast_one] using congrArg (fun k : ℕ => (k : ZMod n)) (Nat.sub_add_cancel hl)
        simp only [endpoint, hp, step, Point.mk.injEq, Nat.cast_succ]
        constructor
        · ring
        constructor
        · trivial
        · linear_combination (sign (n := n) u * sign v) * he

/-- The distance represented in the cyclic horizontal quotient by one coordinate. -/
def folded (x : ZMod n) := x.valMinAbs.natAbs

private theorem sign_repr [NeZero n] (x : ZMod n) :
    ∃ u, sign u * (folded x : ZMod n) = x := by
  rw [folded, ZMod.natCast_natAbs_valMinAbs]
  split_ifs with h
  · exact ⟨true, by simp [sign]⟩
  · exact ⟨false, by simp [sign]⟩

/-- If the rectangle has area at least n-1, there is a word reaching the
specified point whose length equals the horizontal distance. -/
theorem reaches_in_horizontal_length [NeZero n] (p : Point n)
    (area : n-1 ≤ folded p.x * folded p.y) :
    ∃ w : List Letter, w.length = folded p.x + folded p.y ∧ endpoint w = p := by
  obtain ⟨u, hu⟩ := sign_repr p.x
  obtain ⟨v, hv⟩ := sign_repr p.y
  let r : ZMod n := sign u * sign v * p.z
  have hr : r.val < n := r.val_lt
  obtain ⟨w, hl, hp⟩ := shuffle (n := n) u v (folded p.x) (folded p.y) r.val (by omega)
  refine ⟨w, hl, ?_⟩
  rw [hp, hu, hv, ZMod.natCast_zmod_val]
  have hz : sign u * sign v * r = p.z := by
    dsimp [r]
    calc
      _ = (sign u * sign u) * (sign v * sign v) * p.z := by ring
      _ = _ := by simp
  rw [hz]


private theorem folded_sign [NeZero n] (u : Bool) : folded (sign (n := n) u) ≤ 1 := by
  have ho : folded (1 : ZMod n) ≤ 1 := by
    rw [folded, ZMod.valMinAbs_natAbs_eq_min]
    exact (min_le_left _ _).trans ((ZMod.val_one_eq_one_mod n) ▸ Nat.mod_le 1 n)
  cases u
  · simpa only [folded, sign, Bool.false_eq_true, if_false, ZMod.natAbs_valMinAbs_neg] using ho
  · exact ho

private theorem folded_step [NeZero n] (u : Bool) (a : ZMod n) :
    folded (sign u + a) ≤ 1 + folded a := by
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans
    ((Int.natAbs_add_le _ _).trans (Nat.add_le_add_right (folded_sign u) _))

/-- Every word is at least as long as its horizontal projection. -/
theorem horizontal_lower_bound [NeZero n] (w : List Letter) :
    folded (endpoint (n := n) w).x + folded (endpoint (n := n) w).y ≤ w.length := by
  induction w with
  | nil => simp [folded, endpoint, ZMod.valMinAbs_zero]
  | cons l w ih =>
    cases l with
    | x u =>
      have h := folded_step u (endpoint (n := n) w).x
      simp only [endpoint, step, List.length_cons]
      omega
    | y v =>
      have h := folded_step v (endpoint (n := n) w).y
      simp only [endpoint, step, List.length_cons]
      omega

/-- A sharp minimum, quantified over all words from the identity. -/
theorem exact_shortest_word [NeZero n] (p : Point n)
    (area : n-1 ≤ folded p.x * folded p.y) :
    ∃ w : List Letter, endpoint w = p ∧ w.length = folded p.x + folded p.y ∧
      ∀ v : List Letter, endpoint v = p → w.length ≤ v.length := by
  obtain ⟨w, hw, hp⟩ := reaches_in_horizontal_length p area
  refine ⟨w, hp, hw, ?_⟩
  intro v hv
  simpa only [hw, ← hv] using horizontal_lower_bound (n := n) v

/-- These four letters generate all of the group, even at the exceptional
horizontal coordinates where a shortest projected word need not lift. -/
theorem every_point_reachable_with_bound [NeZero n] (p : Point n) :
    ∃ w : List Letter, endpoint w = p ∧ w.length ≤ 4*n := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hz := p.z.val_lt
  have hb : 1 ≤ p.y.val + n := by omega
  have ha : n ≤ (p.x.val + n) * (p.y.val + n) := by
    calc
      n ≤ p.x.val + n := by omega
      _ ≤ _ := Nat.le_mul_of_pos_right _ hb
  obtain ⟨w, hl, hw⟩ := shuffle (n := n) true true (p.x.val+n) (p.y.val+n) p.z.val (by omega)
  refine ⟨w, by simpa [sign] using hw, ?_⟩
  have hx := p.x.val_lt
  have hy := p.y.val_lt
  omega

theorem every_point_reachable [NeZero n] (p : Point n) : ∃ w : List Letter, endpoint w = p := by
  obtain ⟨w, h, _⟩ := every_point_reachable_with_bound p
  exact ⟨w,h⟩

end HeisenbergDistance

namespace HeisenbergDistance

open Filter Topology

/-- Inverse-transform sampling of a uniform cyclic coordinate by a uniform real. -/
noncomputable def residue (n : ℕ) (u : ℝ) : ZMod n := (⌊(n : ℝ) * u⌋₊ : ℕ)

noncomputable def triangle (u : ℝ) : ℝ := min u (1-u)

/-- Distance is the least word length of any representation. -/
noncomputable def distance (p : Point n) : ℕ := sInf {k | ∃ w : List Letter,
  endpoint w = p ∧ w.length = k}

theorem distance_eq_horizontal [NeZero n] (p : Point n)
    (area : n-1 ≤ folded p.x * folded p.y) :
    distance p = folded p.x + folded p.y := by
  obtain ⟨w, hw, hlen, hmin⟩ := exact_shortest_word p area
  apply Nat.le_antisymm
  · exact Nat.sInf_le ⟨w, hw, hlen⟩
  · unfold distance
    apply le_csInf
    · exact ⟨w.length, w, hw, rfl⟩
    · rintro k ⟨v, hv, rfl⟩
      simpa only [hlen] using hmin v hv

theorem quantile_error {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) (n : ℕ) [NeZero n] :
    |(folded (residue n u) : ℝ) - n * triangle u| ≤ 1 := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let m := ⌊(n : ℝ) * u⌋₊
  have hpos : (0 : ℝ) ≤ n*u := mul_nonneg hn.le hu
  have hlow : (m:ℝ) ≤ n*u := Nat.floor_le hpos
  have hhi : (n:ℝ)*u < m+1 := Nat.lt_floor_add_one _
  have hmn : m < n := by exact_mod_cast (show (m:ℝ) < n by nlinarith)
  have hv : (residue n u).val = m := by
    change ((m : ZMod n)).val = m
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmn]
  rw [folded, ZMod.valMinAbs_natAbs_eq_min, hv, Nat.cast_min, Nat.cast_sub hmn.le,
    triangle, mul_min_of_nonneg _ _ hn.le, abs_le]
  by_cases h : (m:ℝ) ≤ n-m <;> by_cases g : (n:ℝ)*u ≤ n*(1-u) <;>
    simp only [min_def, h, g, if_true, if_false] <;> constructor <;> linarith

theorem quantile_tendsto {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) :
    Tendsto (fun n : ℕ => (folded (residue n u) : ℝ) / n) atTop (𝓝 (triangle u)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1/ε)
  refine ⟨N, fun n hn => ?_⟩
  have hn' : 1/ε < (n:ℝ) := hN.trans_le (by exact_mod_cast hn)
  have hp : 0 < (n:ℝ) := (by positivity : (0:ℝ) < 1/ε).trans hn'
  have : NeZero n := ⟨by exact_mod_cast hp.ne'⟩
  rw [Real.dist_eq, div_sub' hp.ne', abs_div, abs_of_pos hp, div_lt_iff₀ hp]
  have H := quantile_error hu hu' n
  exact H.trans_lt (by simpa only [mul_comm] using (div_lt_iff₀ hε).mp hn')

/-- Under a common quantile coupling, the normalized distance converges at
every interior horizontal quantile. The central coordinate can vary arbitrarily. -/
theorem distance_scaling {u v : ℝ} (hu : 0 < u) (hu' : u < 1)
    (hv : 0 < v) (hv' : v < 1) (z : (n : ℕ) → ZMod n) :
    Tendsto (fun n : ℕ => (distance (⟨residue n u, residue n v, z n⟩ : Point n) : ℝ) / n)
      atTop (𝓝 (triangle u + triangle v)) := by
  have a := quantile_tendsto hu.le hu'
  have b := quantile_tendsto hv.le hv'
  have hc : (0:ℝ) < triangle u * triangle v := by
    apply mul_pos <;> apply lt_min <;> linarith
  have hprod := a.mul b
  have hlim : Tendsto (fun n : ℕ => (1:ℝ) / n) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  have he := hlim.eventually_lt hprod hc
  apply (a.add b).congr'
  filter_upwards [he, eventually_gt_atTop 0] with n hn hnpos
  have hnR : (0:ℝ) < n := by exact_mod_cast hnpos
  have : NeZero n := ⟨hnpos.ne'⟩
  change 1 / (n:ℝ) < (folded (residue n u) : ℝ) / n * ((folded (residue n v) : ℝ) / n) at hn
  rw [div_mul_div_comm, div_lt_div_iff₀ hnR (mul_pos hnR hnR)] at hn
  have harea : n < folded (residue n u) * folded (residue n v) := by
    exact_mod_cast (lt_of_mul_lt_mul_right (show (n:ℝ) * n <
      ((folded (residue n u) : ℝ) * folded (residue n v)) * n by simpa using hn) hnR.le)
  rw [distance_eq_horizontal _ (by exact Nat.le_trans (Nat.sub_le _ _) harea.le), Nat.cast_add, add_div]

end HeisenbergDistance

namespace HeisenbergDistance

open Filter Topology MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped unitInterval NNReal

/-- Three independent uniform unit coordinates under product volume. -/
abbrev Cube := I × I × I

noncomputable def sampleDistance (n : ℕ) (s : Cube) : ℝ :=
  (distance (⟨residue n s.1, residue n s.2.1, residue n s.2.2⟩ : Point n) : ℝ) / n

noncomputable def limitDistance (s : Cube) : ℝ := triangle s.1 + triangle s.2.1

theorem measurable_sampleDistance (n : ℕ) : Measurable (sampleDistance n) := by
  let F (q : ℕ × ℕ × ℕ) : ℝ := (distance (⟨q.1, q.2.1, q.2.2⟩ : Point n) : ℝ) / n
  have hF : Measurable F := measurable_of_countable _
  let G (s : Cube) := (⌊(n:ℝ)*s.1.val⌋₊, ⌊(n:ℝ)*s.2.1.val⌋₊, ⌊(n:ℝ)*s.2.2.val⌋₊)
  have hcoord : Measurable (fun t : I => ⌊(n:ℝ)*t.val⌋₊) :=
    (measurable_const.mul measurable_subtype_coe).nat_floor
  have hG : Measurable G := (hcoord.comp measurable_fst).prodMk
    ((hcoord.comp (measurable_fst.comp measurable_snd)).prodMk
     (hcoord.comp (measurable_snd.comp measurable_snd)))
  change Measurable (F ∘ G)
  exact hF.comp hG

private theorem ae_interior : ∀ᵐ u : I ∂volume, (0:ℝ) < u ∧ (u:ℝ) < 1 := by
  filter_upwards [volume.ae_ne (0:I), volume.ae_ne (1:I)] with u hu hu'
  exact ⟨lt_of_le_of_ne u.2.1 (fun h => hu (Subtype.ext h.symm)),
    lt_of_le_of_ne u.2.2 (fun h => hu' (Subtype.ext h))⟩

/-- Weak convergence of the normalized distance, sampled with three
independent uniform quantiles, to the sum of two folded uniforms. -/
theorem distance_ae_scaling :
    ∀ᵐ s : Cube ∂volume, Tendsto (fun n => sampleDistance n s) atTop (𝓝 (limitDistance s)) := by
  have h1 : ∀ᵐ s : Cube ∂volume, (0:ℝ) < s.1 ∧ (s.1:ℝ) < 1 :=
    quasiMeasurePreserving_fst.ae ae_interior
  have h2' : ∀ᵐ s : I × I ∂volume, (0:ℝ) < s.1 ∧ (s.1:ℝ) < 1 :=
    quasiMeasurePreserving_fst.ae ae_interior
  have h2 : ∀ᵐ s : Cube ∂volume, (0:ℝ) < s.2.1 ∧ (s.2.1:ℝ) < 1 :=
    quasiMeasurePreserving_snd.ae h2'
  filter_upwards [h1, h2] with s hs ht
  exact distance_scaling hs.1 hs.2 ht.1 ht.2 (fun n => residue n s.2.2)

theorem distance_limit_law :
    TendstoInDistribution sampleDistance atTop limitDistance
      (fun _ => (volume : Measure Cube)) (volume : Measure Cube) := by
  have hlim := distance_ae_scaling
  apply (tendstoInMeasure_of_tendsto_ae (fun n => (measurable_sampleDistance n).aestronglyMeasurable)
    hlim).tendstoInDistribution_of_aemeasurable (fun n => (measurable_sampleDistance n).aemeasurable)
  unfold limitDistance triangle
  fun_prop

theorem limit_law_not_gaussian (μ : ℝ) (v : ℝ≥0) (hv : v ≠ 0) :
    volume.map limitDistance ≠ gaussianReal μ v := by
  have hcap (s : Cube) : limitDistance s ≤ 1 := by
    have h (x : ℝ) : triangle x ≤ 1/2 := by
      unfold triangle
      by_cases h : x ≤ 1/2
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans (by linarith)
    unfold limitDistance
    linarith [h s.1, h s.2.1]
  have hm : Measurable limitDistance := by unfold limitDistance triangle; fun_prop
  have hz : volume.map limitDistance (Set.Ioi 1) = 0 := by
    rw [Measure.map_apply hm measurableSet_Ioi]
    have hempty : limitDistance ⁻¹' Set.Ioi 1 = ∅ := by
      ext s
      simp [not_lt.mpr (hcap s)]
    simp [hempty]
  intro he
  rw [he] at hz
  have hn := gaussianReal_absolutelyContinuous' μ hv hz
  simp at hn

end HeisenbergDistance

namespace HeisenbergDistance

open MeasureTheory MeasureTheory.Measure Filter
open scoped NNReal ENNReal unitInterval

/-- Every residue has probability 1/n when a uniform quantile is rounded down. -/
theorem residue_probability (n : ℕ) [NeZero n] (k : ZMod n) :
    volume {u : I | residue n u = k} = ENNReal.ofReal (1 / (n:ℝ)) := by
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hk : k.val < n := k.val_lt
  let lo : I := ⟨(k.val:ℝ) / n, (by positivity), (div_le_one hn).mpr (by exact_mod_cast hk.le)⟩
  let hi : I := ⟨((k.val:ℝ)+1) / n, (by positivity),
    (div_le_one hn).mpr (by exact_mod_cast hk)⟩
  have hev : {u : I | residue n u = k} =ᵐ[volume] Set.Ico lo hi := by
    filter_upwards [volume.ae_ne (1:I)] with u hu
    have hut : (u:ℝ) < 1 := lt_of_le_of_ne u.2.2 (fun h => hu (Subtype.ext h))
    let m := ⌊(n:ℝ) * u.val⌋₊
    have hpos : 0 ≤ (n:ℝ) * u.val := mul_nonneg hn.le u.2.1
    have hm : (m : ℝ) ≤ n * u.val := Nat.floor_le hpos
    have hmn : m < n := by exact_mod_cast (show (m:ℝ) < n by nlinarith)
    change (residue n u.val = k) = (lo ≤ u ∧ u < hi)
    apply propext
    rw [← (ZMod.val_injective n).eq_iff]
    change (m : ZMod n).val = k.val ↔ (k.val:ℝ)/n ≤ u.val ∧ u.val < ((k.val:ℝ)+1)/n
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hmn, div_le_iff₀ hn, lt_div_iff₀ hn, mul_comm u.val]
    exact Nat.floor_eq_iff hpos
  rw [measure_congr hev, unitInterval.volume_Ico]
  congr 1
  change ((k.val:ℝ)+1)/n - (k.val:ℝ)/n = 1/n
  ring

/-- Three independent uniform quantiles sample each group point with probability 1/n³. -/
theorem uniform_point_probability (n : ℕ) [NeZero n] (p : Point n) :
    volume {s : Cube | residue n s.1 = p.x ∧ residue n s.2.1 = p.y ∧ residue n s.2.2 = p.z} =
      (ENNReal.ofReal (1 / (n:ℝ))) ^ 3 := by
  change volume ({u : I | residue n u = p.x} ×ˢ
    ({u : I | residue n u = p.y} ×ˢ {u : I | residue n u = p.z})) = _
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod, Measure.prod_prod]
  simp only [residue_probability]
  ring

end HeisenbergDistance

namespace HeisenbergDistance

open MeasureTheory MeasureTheory.Measure ProbabilityTheory Filter Topology
open scoped unitInterval NNReal ENNReal

private theorem bounded_sample (n : ℕ) (s : Cube) : ‖sampleDistance n s‖ ≤ 4 := by
  by_cases h : n = 0
  · simp [h, sampleDistance]
  have : NeZero n := ⟨h⟩
  let p : Point n := ⟨residue n s.1, residue n s.2.1, residue n s.2.2⟩
  obtain ⟨w, hw, hl⟩ := every_point_reachable_with_bound p
  have hd : distance p ≤ w.length := Nat.sInf_le ⟨w, hw, rfl⟩
  change ‖(distance p : ℝ) / n‖ ≤ 4
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero h)]
  exact_mod_cast hd.trans hl

private theorem continuous_limit : Continuous limitDistance := by
  unfold limitDistance triangle
  fun_prop

private theorem bounded_limit (s : Cube) : ‖limitDistance s‖ ≤ 2 := by
  have h (a : I) : 0 ≤ triangle a ∧ triangle a ≤ 1 := by
    exact ⟨le_min a.2.1 (sub_nonneg.mpr a.2.2), (min_le_left _ _).trans a.2.2⟩
  unfold limitDistance
  rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (h _).1 (h _).1)]
  linarith [(h s.1).2, (h s.2.1).2]

private theorem inLp_sample (n : ℕ) : MemLp (sampleDistance n) 2 volume :=
  MemLp.of_bound (measurable_sampleDistance n).aestronglyMeasurable 4
    (Eventually.of_forall (bounded_sample n))

private theorem inLp_limit : MemLp limitDistance 2 volume :=
  MemLp.of_bound continuous_limit.measurable.aestronglyMeasurable 2 (Eventually.of_forall bounded_limit)

theorem mean_converges : Tendsto (fun n => ∫ s, sampleDistance n s) atTop (𝓝 (∫ s, limitDistance s)) :=
  tendsto_integral_of_dominated_convergence (fun _ => 4)
    (fun n => (measurable_sampleDistance n).aestronglyMeasurable) (integrable_const 4)
    (fun n => Eventually.of_forall (bounded_sample n)) distance_ae_scaling

theorem variance_converges : Tendsto (fun n => variance (sampleDistance n) volume)
    atTop (𝓝 (variance limitDistance volume)) := by
  simp only [variance_eq_sub (inLp_sample _), variance_eq_sub inLp_limit]
  apply Tendsto.sub _ (mean_converges.pow 2)
  apply tendsto_integral_of_dominated_convergence (fun _ => 16)
  · exact fun n => ((measurable_sampleDistance n).pow_const 2).aestronglyMeasurable
  · exact integrable_const _
  · intro n
    apply Eventually.of_forall
    intro s
    simp only [Pi.pow_apply, norm_pow]
    nlinarith [bounded_sample n s, norm_nonneg (sampleDistance n s)]
  · filter_upwards [distance_ae_scaling] with s hs using hs.pow 2

private theorem closed_error (u : I) : |(folded (residue 16 u) : ℝ) - 16 * triangle u| ≤ 1 := by
  rcases u.2.2.lt_or_eq with h | h
  · simpa using quantile_error u.2.1 h 16
  · have h0 : residue 16 (1:ℝ) = 0 := by
      unfold residue
      norm_num
      rfl
    simp [h, h0, triangle, folded, ZMod.valMinAbs_zero]

private theorem nonconstant_ae (c : ℝ) : ¬limitDistance =ᵐ[volume] (fun _ => c) := by
  intro hall
  have hex (k : ZMod 16) : ∃ s : Cube, (residue 16 s.1 = k ∧ residue 16 s.2.1 = k ∧
      residue 16 s.2.2 = 0) ∧ limitDistance s = c := by
    let S := {s : Cube | residue 16 s.1 = k ∧ residue 16 s.2.1 = k ∧ residue 16 s.2.2 = 0}
    have hp : volume S ≠ 0 := by
      change volume {s : Cube | _} ≠ 0
      rw [uniform_point_probability 16 (⟨k,k,0⟩ : Point 16)]
      positivity
    by_contra! h
    apply hp
    apply measure_mono_null (t := {s | limitDistance s ≠ c})
    · intro s hs
      exact h s hs
    · simpa [Filter.EventuallyEq, ae_iff] using hall
  obtain ⟨s, ⟨hs,ht,_⟩, hlow⟩ := hex 0
  obtain ⟨r, ⟨hr,hu,_⟩, hhi⟩ := hex 8
  have H0 : folded (0 : ZMod 16) = 0 := by decide
  have H8 : folded (8 : ZMod 16) = 8 := by decide
  have a := closed_error s.1
  have b := closed_error s.2.1
  have d := closed_error r.1
  have e := closed_error r.2.1
  rw [hs, H0, abs_le] at a
  rw [ht, H0, abs_le] at b
  rw [hr, H8, abs_le] at d
  rw [hu, H8, abs_le] at e
  unfold limitDistance at hlow hhi
  norm_num at a b d e
  linarith [a.1, b.1, d.2, e.2]

private theorem variance_pos : 0 < variance limitDistance volume := by
  apply lt_of_le_of_ne (variance_nonneg _ _)
  intro he
  have h := ofReal_variance inLp_limit
  rw [← he] at h
  have h0 : evariance limitDistance volume = 0 := by simpa using h.symm
  exact nonconstant_ae _ ((evariance_eq_zero_iff continuous_limit.measurable.aemeasurable).mp h0)

noncomputable def standardized (n : ℕ) (s : Cube) : ℝ :=
  (sampleDistance n s - ∫ t, sampleDistance n t) / Real.sqrt (variance (sampleDistance n) volume)

noncomputable def standardizedLimit (s : Cube) : ℝ :=
  (limitDistance s - ∫ t, limitDistance t) / Real.sqrt (variance limitDistance volume)

private theorem continuous_stdLimit : Continuous standardizedLimit :=
  (continuous_limit.sub continuous_const).div_const _

theorem standardized_limit_law :
    TendstoInDistribution standardized atTop standardizedLimit
      (fun _ => (volume : Measure Cube)) (volume : Measure Cube) := by
  have hm (n : ℕ) : Measurable (standardized n) :=
    ((measurable_sampleDistance n).sub measurable_const).div_const _
  have hlim : ∀ᵐ s : Cube ∂volume, Tendsto (fun n => standardized n s)
      atTop (𝓝 (standardizedLimit s)) := by
    filter_upwards [distance_ae_scaling] with s hs
    exact (hs.sub mean_converges).div (Real.continuous_sqrt.continuousAt.tendsto.comp variance_converges)
      (Real.sqrt_pos.mpr variance_pos).ne'
  exact (tendstoInMeasure_of_tendsto_ae (fun n => (hm n).aestronglyMeasurable) hlim
    ).tendstoInDistribution_of_aemeasurable (fun n => (hm n).aemeasurable)
         continuous_stdLimit.measurable.aemeasurable

/-- The standardized distance does not converge in distribution to the standard normal. -/
theorem not_asymptotically_gaussian :
    ¬TendstoInDistribution standardized atTop (fun x : ℝ => x)
      (fun _ => (volume : Measure Cube)) (gaussianReal 0 1) := by
  intro hg
  have hid := tendstoInDistribution_unique standardized standardized_limit_law hg
  change volume.map standardizedLimit = (gaussianReal 0 1).map id at hid
  rw [Measure.map_id] at hid
  let M := (2 - ∫ s, limitDistance s) / Real.sqrt (variance limitDistance volume)
  have hcap (s : Cube) : standardizedLimit s ≤ M := by
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact sub_le_sub_right ((le_abs_self _).trans (bounded_limit s)) _
  have hz : volume.map standardizedLimit (Set.Ioi M) = 0 := by
    rw [Measure.map_apply continuous_stdLimit.measurable measurableSet_Ioi]
    have hempty : standardizedLimit ⁻¹' Set.Ioi M = ∅ := by
      ext s
      simp [not_lt.mpr (hcap s)]
    simp [hempty]
  rw [hid] at hz
  have hn := gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1:ℝ≥0) ≠ 0) hz
  simp at hn

end HeisenbergDistance
