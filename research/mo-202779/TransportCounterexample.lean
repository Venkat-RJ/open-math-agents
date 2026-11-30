import Mathlib

/-! MathOverflow 202779 by Tom Solberg. Full squared-cost counterexample by @Venkat-RJ (Venkateshwar Reddy Jambula, with Codex assistance).
Reference: https://mathoverflow.net/questions/202779
The partition and cost definitions follow zhoubobby’s Left to Solve statement PR #153124: https://github.com/lefttosolve2/open-math-agents/pull/153124 -/


/-!
# Dividing a convex region to minimize average distances

Source: https://mathoverflow.net/questions/202779
-/

namespace OMA.S_mo_202779

open MeasureTheory
open scoped BigOperators ENNReal

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- A Lebesgue-measurable partition of the region into indexed cells of area `1 / n`. -/
structure EqualAreaPartition (C : Set Plane) (n : ℕ) where
  cell : Fin n → Set Plane
  measurable_cell : ∀ i, NullMeasurableSet (cell i) volume
  disjoint_cells : Pairwise (fun i j => Disjoint (cell i) (cell j))
  union_cells : (⋃ i, cell i) = C
  area_cell : ∀ i, volume (cell i) = 1 / (n : ℝ≥0∞)

/-- The total cost obtained by integrating the indicated power of the Euclidean distance
to the assigned site over each cell. -/
noncomputable def cost {C : Set Plane} {n : ℕ} (power : ℕ) (p : Fin n → Plane)
    (P : EqualAreaPartition C n) : ℝ :=
  ∑ i, ∫ x in P.cell i, dist x (p i) ^ power

/-- Does each objective admit a uniform additive bound for the excess cost of using a
minimizer of the other objective? The bounds range over all site counts, regions, and site
placements, and apply to every choice of the two minimizing partitions. -/
def claim : Prop :=
    ∃ B₁ B₂ : ℝ,
      ∀ (n : ℕ), 0 < n →
      ∀ (C : Set Plane), Convex ℝ C → volume C = 1 →
      ∀ (p : Fin n → Plane), Function.Injective p → (∀ i, p i ∈ C) →
      ∀ (P₁ P₂ : EqualAreaPartition C n),
        (∀ P : EqualAreaPartition C n, cost 1 p P₁ ≤ cost 1 p P) →
        (∀ P : EqualAreaPartition C n, cost 2 p P₂ ≤ cost 2 p P) →
        cost 1 p P₂ - cost 1 p P₁ ≤ B₁ ∧ cost 2 p P₁ - cost 2 p P₂ ≤ B₂

end OMA.S_mo_202779

/-! Two-site transport on long thin rectangles, for MathOverflow question 202779.
Source: https://mathoverflow.net/questions/202779 -/

namespace MO202779

open MeasureTheory Set

/-- Distance from (x,y) to the origin. -/
noncomputable def radius (x y : ℝ) := Real.sqrt (x^2+y^2)

/-- The two-site preference is close to its maximum along the positive horizontal ray.
Both inequalities are given without divisions. -/
theorem preference_bounds {s x y : ℝ} (hs : 0 < s) (hx : s < x) :
    let a := radius x y
    let b := radius (x-s) y
    let d := s-(a-b)
    s*y^2 ≤ 2*(x^2+y^2)*d ∧ 2*(x-s)^2*d ≤ s*y^2 := by
  let a := radius x y
  let b := radius (x-s) y
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have sa : a^2 = x^2+y^2 := Real.sq_sqrt (by positivity)
  have sb : b^2 = (x-s)^2+y^2 := Real.sq_sqrt (by positivity)
  have ax : x ≤ a := by nlinarith [sq_nonneg y]
  have bx : x-s ≤ b := by nlinarith [sq_nonneg y]
  have ba : b ≤ a := by nlinarith
  have ap : 0 < a+x := by linarith
  have bp : 0 < b+(x-s) := by linarith
  have c : 0 < a+b := by linarith
  have da : (a-x)*(a+x)=y^2 := by nlinarith
  have db : (b-(x-s))*(b+(x-s))=y^2 := by nlinarith
  have id : (s-(a-b))*(a+b) = s*((a-x)+(b-(x-s))) := by nlinarith
  have dn : 0 ≤ s-(a-b) := by
    apply nonneg_of_mul_nonneg_left (b := a+b) _ c
    rw [id]
    exact mul_nonneg hs.le (by linarith)
  have suba : y^2 ≤ 2*a*(a-x) := by
    calc _ = (a+x)*(a-x) := by nlinarith
         _ ≤ (2*a)*(a-x) := by gcongr; linarith
  have subb : y^2 ≤ 2*a*(b-(x-s)) := by
    calc _ = (b+(x-s))*(b-(x-s)) := by nlinarith
         _ ≤ (2*a)*(b-(x-s)) := by gcongr; linarith
  have adda : 2*(x-s)*(a-x) ≤ y^2 := by
    calc _ ≤ (a+x)*(a-x) := by gcongr; linarith
         _ = _ := by nlinarith
  have addb : 2*(x-s)*(b-(x-s)) ≤ y^2 := by
    calc _ ≤ (b+(x-s))*(b-(x-s)) := by gcongr; linarith
         _ = _ := by nlinarith
  change s*y^2 ≤ 2*(x^2+y^2)*(s-(a-b)) ∧ 2*(x-s)^2*(s-(a-b)) ≤ s*y^2
  constructor
  · have h := mul_le_mul_of_nonneg_left (show y^2 ≤ a*((a-x)+(b-(x-s))) by nlinarith) hs.le
    have h' := mul_le_mul_of_nonneg_right (show a+b ≤ 2*a by linarith) dn
    have h'' := mul_le_mul_of_nonneg_right h' ha
    rw [←sa]
    nlinarith only [h,h'', congrArg (fun z => z*a) id]
  · have h := mul_le_mul_of_nonneg_left (show (x-s)*((a-x)+(b-(x-s))) ≤ y^2 by nlinarith) hs.le
    have h' := mul_le_mul_of_nonneg_right (show 2*(x-s) ≤ a+b by linarith) dn
    have h'' := mul_le_mul_of_nonneg_right h' (show 0 ≤ x-s by linarith)
    nlinarith only [h,h'', congrArg (fun z => z*(x-s)) id]

/-- The preference on the low near-side box is strictly above a fixed common threshold. -/
theorem near_box {x y e : ℝ} (he : 0 < e) (hx : 3/8 ≤ x)
    (hy : 0 ≤ y) (hY : y ≤ e/16) :
    (1/4 : ℝ) * (1-e^2/5) < radius x y - radius (x-1/4) y := by
  obtain ⟨_, hu⟩ := preference_bounds (s := 1/4) (x := x) (y := y) (by norm_num) (by linarith)
  let d := 1/4-(radius x y-radius (x-1/4) y)
  change 2*(x-1/4)^2*d ≤ (1/4)*y^2 at hu
  have y2 : y^2 ≤ (e/16)^2 := by nlinarith [sq_nonneg (e/16-y),mul_nonneg (by linarith : 0 ≤ e/16-y) hy]
  have u2 : (1/8:ℝ)^2 ≤ (x-1/4)^2 := by nlinarith [sq_nonneg (x-3/8)]
  by_contra! hn
  change _ ≤ _ at hn
  have dn : (1/4)*(e^2/5) ≤ d := by dsimp [d]; linarith
  have h := mul_le_mul_of_nonneg_right u2 (show 0 ≤ d by nlinarith)
  nlinarith [sq_pos_of_pos he]

/-- The preference on the high far-side box is below the same threshold. -/
theorem far_box {x y e : ℝ} (he : 0 < e) (hE : e ≤ 1) (hx : 9/16 ≤ x)
    (hX : x ≤ 5/8) (hy : 15*e/16 ≤ y) (hY : y ≤ e) :
    radius x y - radius (x-1/4) y < (1/4:ℝ)*(1-e^2/5) := by
  obtain ⟨hl,_⟩ := preference_bounds (s := 1/4) (x := x) (y := y) (by norm_num) (by linarith)
  let d := 1/4-(radius x y-radius (x-1/4) y)
  change (1/4)*y^2 ≤ 2*(x^2+y^2)*d at hl
  have y2 : (15*e/16)^2 ≤ y^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ y-15*e/16) (by linarith : 0 ≤ y+15*e/16)]
  have x2 : x^2 ≤ (5/8:ℝ)^2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 5/8-x) (by linarith : 0 ≤ 5/8+x)]
  have Y2 : y^2 ≤ 1 := by nlinarith [mul_nonneg (by linarith : 0 ≤ 1-y) (by linarith : 0 ≤ 1+y)]
  by_contra! hn
  have dn : d ≤ (1/4)*(e^2/5) := by dsimp [d]; linarith
  have hd := mul_le_mul_of_nonneg_left dn (show 0 ≤ x^2+y^2 by positivity)
  have h := mul_le_mul_of_nonneg_right (show x^2+y^2 ≤ 89/64 by linarith)
    (show 0 ≤ (1/4)*(e^2/5) by positivity)
  nlinarith [sq_pos_of_pos he]

/-- Giving the second site to an upper level set maximizes its saved cost among
all assignments of the same mass, including fractional assignments on ties. -/
theorem threshold_optimal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v f : Ω → ℝ} {m : ℝ} (hu : Integrable u μ) (hv : Integrable v μ)
    (huf : Integrable (fun x => u x * f x) μ) (hvf : Integrable (fun x => v x * f x) μ)
    (mass : ∫ x, u x ∂μ = ∫ x, v x ∂μ)
    (order : ∀ᵐ x ∂μ, 0 ≤ (v x-u x)*(f x-m)) :
    ∫ x, u x*f x ∂μ ≤ ∫ x, v x*f x ∂μ := by
  have h : 0 ≤ ∫ x, (v x-u x)*(f x-m) ∂μ := integral_nonneg_of_ae order
  have eq : (fun x => (v x-u x)*(f x-m)) =
      fun x => (v x*f x-u x*f x) - m*(v x-u x) := by funext x; ring
  erw [eq, integral_sub (hvf.sub huf) ((hv.sub hu).const_mul m), integral_sub hvf huf,
    integral_const_mul,integral_sub hv hu, ← mass] at h
  linarith

/-- Integrating the quadratic cross-loss reduces it to distance from the median cut. -/
theorem quadratic_excess {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {u v X : Ω → ℝ} {s c : ℝ} (hu : Integrable u μ) (hv : Integrable v μ)
    (hux : Integrable (fun x => u x*X x) μ) (hvx : Integrable (fun x => v x*X x) μ)
    (mass : ∫ x, u x ∂μ = ∫ x, v x ∂μ) :
    ∫ x, (v x-u x)*(2*s*X x-s^2) ∂μ =
      2*s * ∫ x, (v x-u x)*(X x-c) ∂μ := by
  have scale (a b : ℝ) : (∫ x, (v x-u x)*(a*X x-b) ∂μ) =
      a*((∫ x, v x*X x ∂μ)-(∫ x, u x*X x ∂μ)) := by
    have eq : (fun x => (v x-u x)*(a*X x-b)) =
        fun x => a*(v x*X x-u x*X x)-b*(v x-u x) := by funext x; ring
    erw [eq,integral_sub ((hvx.sub hux).const_mul a) ((hv.sub hu).const_mul b),
      integral_const_mul,integral_const_mul,integral_sub hvx hux,integral_sub hv hu,←mass]
    ring
  rw [scale]
  have one := scale 1 c
  simp only [one_mul] at one
  rw [one]

/-- A separating pair of boxes forces a wrong-side box at every preference threshold. -/
theorem wrong_side_box {Ω : Type*} {u f : Ω → ℝ} {U V : Set Ω} {a m : ℝ}
    (low : ∀ x ∈ U, a < f x) (high : ∀ x ∈ V, f x < a)
    (take : ∀ x, m < f x → u x = 1) (drop : ∀ x, f x < m → u x = 0) :
    (∀ x ∈ U, u x = 1) ∨ (∀ x ∈ V, u x = 0) := by
  rcases le_total m a with h | h
  · exact Or.inl fun x hx => take x (h.trans_lt (low x hx))
  · exact Or.inr fun x hx => drop x ((high x hx).trans_le h)

/-- A box of area at least 1/256 placed at least t/16 on the wrong side forces the
squared-cost gap t²/8192 for sites separated by t/4. -/
theorem box_penalty {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {z : Ω → ℝ} {S : Set Ω} (hS : MeasurableSet S) {t : ℝ} (ht : 0 ≤ t)
    (area : (1/256 : ℝ) ≤ μ.real S) (hz : Integrable z μ)
    (pos : ∀ᵐ x ∂μ, 0 ≤ z x) (penalty : ∀ x ∈ S, t/16 ≤ z x) :
    t^2/8192 ≤ (2*(t/4)) * ∫ x, z x ∂μ := by
  let w := S.indicator (fun _ : Ω => t/16)
  have iw : Integrable w μ := (integrable_const _).indicator hS
  have le : ∀ᵐ x ∂μ, w x ≤ z x := by
    filter_upwards [pos] with x hx
    by_cases h : x ∈ S
    · simpa [w,h] using penalty x h
    · simp [w,h,hx]
  have op := integral_mono_ae iw hz le
  have ev : ∫ x, w x ∂μ = μ.real S * (t/16) := by
    rw [show (fun x => w x) = S.indicator (fun _ : Ω => t/16) from rfl,
      integral_indicator hS,setIntegral_const,smul_eq_mul]
  rw [ev] at op
  have m := mul_le_mul_of_nonneg_right area (show 0 ≤ t/16 by positivity)
  have k := mul_le_mul_of_nonneg_left (m.trans op) (show 0 ≤ 2*(t/4) by positivity)
  nlinarith only [k]

/-- A bounded positive distance has a jointly bounded loss when switching objectives. -/
theorem joint_excess {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {D : ℝ} {f g : Ω → ℝ} (hf : Integrable f μ)
    (hg : Integrable g μ) (hf2 : Integrable (fun x => f x^2) μ)
    (hg2 : Integrable (fun x => g x^2) μ)
    (bf : ∀ᵐ x ∂μ, 0 ≤ f x ∧ f x ≤ D) :
    ((∫ x, f x^2 ∂μ) - ∫ x, g x^2 ∂μ) + D*((∫ x, g x ∂μ) - ∫ x, f x ∂μ) ≤ D^2/4 := by
  have pf : ∀ᵐ x ∂μ, f x^2-D*f x ≤ 0 := by
    filter_upwards [bf] with x hx
    nlinarith [mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  have pg : ∀ᵐ x ∂μ, -(D^2/4) ≤ g x^2-D*g x := Filter.Eventually.of_forall
    (fun x => by nlinarith [sq_nonneg (g x-D/2)])
  have a := integral_nonpos_of_ae pf
  have b := integral_mono_ae (integrable_const (-(D^2/4))) (hg2.sub (hg.const_mul D)) pg
  rw [integral_sub hf2 (hf.const_mul D), integral_const_mul] at a
  erw [integral_sub hg2 (hg.const_mul D), integral_const_mul, integral_const,
    probReal_univ, one_smul] at b
  linarith

end MO202779

namespace MO202779
open MeasureTheory Set Filter Topology

noncomputable def gate {Ω : Type*} (S : Set Ω) := S.indicator (fun _ : Ω => (1:ℝ))

open scoped Classical in
theorem gate_eq {Ω : Type*} (S : Set Ω) (x : Ω) : gate S x = if x ∈ S then 1 else 0 := by
  classical
  simp [gate,Set.indicator]

theorem gate_integral {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {S : Set Ω}
    (hS : MeasurableSet S) : ∫ x, gate S x ∂μ = μ.real S := by
  rw [gate,integral_indicator hS, setIntegral_const,smul_eq_mul,mul_one]

/-- Thresholds cut a prescribed proportion for any bounded, atomless score. -/
theorem half_threshold {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} (hf : Measurable f) (levels : ∀ m, ∀ᵐ x ∂μ, f x ≠ m)
    {b : ℝ} (bound : ∀ᵐ x ∂μ, -b < f x ∧ f x < b) :
    ∃ m : ℝ, μ.real {x | m < f x} = 1/2 := by
  classical
  let G := fun m : ℝ => ∫ x, gate {x | m < f x} x ∂μ
  have hc : Continuous G := by
    apply continuous_iff_continuousAt.mpr
    intro m
    apply continuousAt_of_dominated (bound := fun _ => 1)
    · filter_upwards with t
      exact (stronglyMeasurable_const.indicator (measurableSet_lt measurable_const hf)).aestronglyMeasurable
    · filter_upwards with t
      filter_upwards with x
      by_cases h : t < f x <;> simp [gate,h]
    · exact integrable_const _
    · filter_upwards [levels m] with x hx
      rcases lt_or_gt_of_ne hx with h | h
      · have ev : (fun t : ℝ => gate {z | t < f z} x) =ᶠ[𝓝 m] (fun _ => 0) := by
          filter_upwards [lt_mem_nhds h] with t ht
          simp [gate, not_lt_of_ge ht.le]
        exact continuousAt_const.congr_of_eventuallyEq ev
      · have ev : (fun t : ℝ => gate {z | t < f z} x) =ᶠ[𝓝 m] (fun _ => 1) := by
          filter_upwards [gt_mem_nhds h] with t ht
          simp [gate,ht]
        exact continuousAt_const.congr_of_eventuallyEq ev
  have low : G (-b) = 1 := by
    have eq : (fun x => gate {z | -b < f z} x) =ᵐ[μ] (fun _ => 1) := by
      filter_upwards [bound] with x hx
      simp [gate,hx.1]
    simp [G,integral_congr_ae eq]
  have high : G b = 0 := by
    have eq : (fun x => gate {z | b < f z} x) =ᵐ[μ] (fun _ => 0) := by
      filter_upwards [bound] with x hx
      simp [gate,not_lt_of_ge hx.2.le]
    simp [G,integral_congr_ae eq]
  obtain ⟨m,hm⟩ := intermediate_value_univ b (-b) hc
    (show (1/2:ℝ) ∈ Icc (G b) (G (-b)) by rw [high,low]; constructor <;> norm_num)
  refine ⟨m,?_⟩
  simpa [G,gate_integral _ (measurableSet_lt measurable_const hf)] using hm

noncomputable def pref (s : ℝ) (p : ℝ × ℝ) := radius p.1 p.2-radius (p.1-s) p.2

theorem pref_continuous (s : ℝ) : Continuous (pref s) := by unfold pref radius; fun_prop

/-- Apart from the perpendicular bisector, each nonnegative vertical ray meets each
two-focus level in at most one point. -/
theorem level_unique {s x y z : ℝ} (hs : 0 < s) (hx : x ≠ s/2) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : pref s (x,y) = pref s (x,z)) : y = z := by
  let a := radius x y
  let b := radius (x-s) y
  let c := radius x z
  let d := radius (x-s) z
  have pa : a^2=x^2+y^2 := Real.sq_sqrt (by positivity)
  have pb : b^2=(x-s)^2+y^2 := Real.sq_sqrt (by positivity)
  have pc : c^2=x^2+z^2 := Real.sq_sqrt (by positivity)
  have pd : d^2=(x-s)^2+z^2 := Real.sq_sqrt (by positivity)
  change a-b = c-d at h
  have ab : a-b ≠ 0 := by
    intro he
    apply hx
    have same : a=b := by linarith
    rw [same] at pa
    nlinarith [mul_eq_zero.mp (show s*(2*x-s)=0 by nlinarith) |>.resolve_left hs.ne']
  have hmul : (a-b)*(a+b)=(c-d)*(c+d) := by nlinarith
  rw [←h] at hmul
  have su := mul_left_cancel₀ ab hmul
  have ac : a=c := by linarith
  rw [ac] at pa
  nlinarith

/-- No two-site distance-preference level in the upper half-plane has positive planar area. -/
theorem null_preference_level {s : ℝ} (hs : 0 < s) (m : ℝ) :
    volume {p : ℝ×ℝ | 0 ≤ p.2 ∧ pref s p=m} = 0 := by
  rw [Measure.volume_eq_prod]
  apply Measure.measure_prod_null_of_ae_null
  · exact (measurableSet_le measurable_const measurable_snd).inter
      ((isClosed_eq (pref_continuous s) continuous_const).measurableSet)
  · filter_upwards [show ∀ᵐ x : ℝ, x ≠ s/2 by rw [ae_iff]; simp] with x hx
    have h : (Prod.mk x ⁻¹' {p : ℝ×ℝ | 0 ≤ p.2 ∧ pref s p=m}).Subsingleton := by
      intro y hy z hz
      exact level_unique hs hx hy.1 hz.1 (hy.2.trans hz.2.symm)
    exact h.countable.measure_zero _

end MO202779

namespace MO202779
open MeasureTheory Set Filter Topology

abbrev Pt := ℝ × ℝ

/-- Normalized horizontal and vertical fractions for a long thin rectangle. -/
def box (t a b c d : ℝ) : Set Pt := Icc (t*a) (t*b) ×ˢ Icc (c/t) (d/t)

theorem box_measurable (t a b c d : ℝ) : MeasurableSet (box t a b c d) :=
  measurableSet_Icc.prod measurableSet_Icc

theorem box_volume {t a b c d : ℝ} (ht : 0 < t) (hab : a ≤ b) (_hcd : c ≤ d) :
    volume (box t a b c d) = ENNReal.ofReal ((b-a)*(d-c)) := by
  rw [box,Measure.volume_eq_prod, Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
    ←ENNReal.ofReal_mul (by nlinarith)]
  congr 1
  field_simp

def whole (t : ℝ) := box t 0 1 0 1
def nearBox (t : ℝ) := box t (3/8) (7/16) 0 (1/16)
def farBox (t : ℝ) := box t (9/16) (5/8) (15/16) 1
def right (t : ℝ) := {p : Pt | t/2 ≤ p.1}
noncomputable def rectMeasure (t : ℝ) := volume.restrict (whole t)

theorem unit_area {t : ℝ} (ht : 0 < t) : volume (whole t)=1 := by
  rw [whole,box_volume ht (by norm_num) (by norm_num)]; norm_num

theorem rect_probability {t : ℝ} (ht : 0 < t) : IsProbabilityMeasure (rectMeasure t) :=
  ⟨by simp [rectMeasure,unit_area ht]⟩

theorem sub_whole {t a b c d : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hb : b ≤ 1)
    (hc : 0 ≤ c) (hd : d ≤ 1) : box t a b c d ⊆ whole t := by
  intro p hp
  exact ⟨⟨(mul_le_mul_of_nonneg_left ha ht.le).trans hp.1.1,
    hp.1.2.trans (mul_le_mul_of_nonneg_left hb ht.le)⟩,
    ⟨(div_le_div_of_nonneg_right hc ht.le).trans hp.2.1,
    hp.2.2.trans (div_le_div_of_nonneg_right hd ht.le)⟩⟩

theorem box_inside_area {t a b c d : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hc : 0 ≤ c) (hcd : c ≤ d) (hd : d ≤ 1) :
    (rectMeasure t).real (box t a b c d) = (b-a)*(d-c) := by
  rw [measureReal_def,rectMeasure,Measure.restrict_apply (box_measurable ..),
    inter_eq_left.mpr (sub_whole ht ha hb hc hd),box_volume ht hab hcd,ENNReal.toReal_ofReal]
  exact mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hcd)

theorem special_areas {t : ℝ} (ht : 0 < t) :
    (rectMeasure t).real (nearBox t)=1/256 ∧ (rectMeasure t).real (farBox t)=1/256 ∧
    (rectMeasure t).real (right t)=1/2 := by
  have cross : right t ∩ whole t = box t (1/2) 1 0 1 := by
    ext p
    simp only [right,whole,box,mem_inter_iff,mem_ofPred_eq,mem_prod,mem_Icc]
    constructor
    · rintro ⟨h,⟨_,h₂⟩,h₃⟩
      exact ⟨⟨by linarith,h₂⟩,h₃⟩
    · rintro ⟨⟨h,h₂⟩,h₃⟩
      exact ⟨by linarith,⟨by linarith,h₂⟩,h₃⟩
  constructor
  · rw [nearBox,box_inside_area ht] <;> norm_num
  constructor
  · rw [farBox,box_inside_area ht] <;> norm_num
  · rw [measureReal_def,rectMeasure,Measure.restrict_apply (show MeasurableSet (right t) from measurableSet_le measurable_const measurable_fst),
      cross,box_volume ht (by norm_num) (by norm_num)]
    norm_num

theorem radius_scale (t x y : ℝ) (ht : 0 ≤ t) :
    radius (t*x) (t*y) = t*radius x y := by
  unfold radius
  rw [show (t*x)^2+(t*y)^2 = t^2*(x^2+y^2) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq ht]

theorem pref_scale {t : ℝ} (ht : 0 < t) (p : Pt) :
    pref (t/4) p = t * pref (1/4) (p.1/t,p.2/t) := by
  unfold pref
  dsimp only
  rw [mul_sub,←radius_scale _ _ _ ht.le,←radius_scale _ _ _ ht.le]
  congr 2 <;> field_simp

noncomputable def separator (t : ℝ) : ℝ := t*((1/4)*(1-(1/t^2)^2/5))

theorem separating_boxes {t : ℝ} (ht : 1 ≤ t) :
    (∀ p ∈ nearBox t, separator t < pref (t/4) p) ∧
    (∀ p ∈ farBox t, pref (t/4) p < separator t) := by
  have pos : 0 < t := by linarith
  have epos : (0 : ℝ) < 1/t^2 := by positivity
  have ele : (1 : ℝ)/t^2 ≤ 1 := by apply (div_le_iff₀ (by positivity)).mpr; nlinarith [sq_nonneg (t-1)]
  constructor
  · intro ⟨x,y⟩ hp
    obtain ⟨⟨hx,_⟩,⟨hy,hY⟩⟩ := hp
    rw [pref_scale pos]
    apply mul_lt_mul_of_pos_left _ pos
    apply near_box (e := 1/t^2) epos
    · apply (le_div_iff₀ pos).mpr; linarith
    · exact div_nonneg (by simpa using hy) pos.le
    · apply (div_le_iff₀ pos).mpr
      convert hY using 1
      field_simp
  · intro ⟨x,y⟩ hp
    obtain ⟨⟨hx,hX⟩,⟨hy,hY⟩⟩ := hp
    rw [pref_scale pos]
    apply mul_lt_mul_of_pos_left _ pos
    apply far_box (e := 1/t^2) epos ele
    · apply (le_div_iff₀ pos).mpr; linarith
    · apply (div_le_iff₀ pos).mpr; linarith
    · apply (le_div_iff₀ pos).mpr
      convert hy using 1
      field_simp
    · apply (div_le_iff₀ pos).mpr
      convert hY using 1
      field_simp

end MO202779

namespace MO202779
open MeasureTheory Set Filter Topology

noncomputable def siteDist (s : ℝ) (p : Pt) := radius (p.1-s) p.2
noncomputable def score (k : ℕ) (s : ℝ) (p : Pt) := siteDist 0 p ^ k - siteDist s p ^ k
noncomputable def costSet (t : ℝ) (k : ℕ) (B : Set Pt) :=
  (∫ x, siteDist 0 x ^ k ∂rectMeasure t) - ∫ x, gate B x * score k (t/4) x ∂rectMeasure t

theorem one_score (s : ℝ) (p : Pt) : score 1 s p = pref s p := by simp [score,pref,siteDist]

theorem two_score (s : ℝ) (p : Pt) : score 2 s p = 2*s*p.1-s^2 := by
  unfold score siteDist radius
  rw [Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]; ring

theorem gate_mul {Ω : Type*} (B : Set Ω) (f : Ω → ℝ) :
    (fun x => gate B x * f x) = B.indicator f := by
  classical
  funext x; by_cases h : x ∈ B <;> simp [gate,h]

theorem gate_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {B : Set Ω} (h : NullMeasurableSet B μ) : Integrable (gate B) μ := (integrable_const _).indicator₀ h

theorem gate_integral₀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {B : Set Ω} (h : NullMeasurableSet B μ) : ∫ x, gate B x ∂μ = μ.real B := by
  rw [gate,integral_indicator₀ h,setIntegral_const,smul_eq_mul,mul_one]

theorem continuous_integrable {t : ℝ} {f : Pt → ℝ} (hf : Continuous f) :
    Integrable f (rectMeasure t) :=
  ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc : IsCompact (whole t)) hf.continuousOn

theorem threshold_cost {t : ℝ} (ht : 0 < t) {k : ℕ} {S : Set Pt} {m : ℝ}
    (hS : MeasurableSet S) (area : (rectMeasure t).real S = 1/2)
    (incl : ∀ p, m < score k (t/4) p → p ∈ S)
    (excl : ∀ p, score k (t/4) p < m → p ∉ S) :
    ∀ B : Set Pt, NullMeasurableSet B (rectMeasure t) → (rectMeasure t).real B=1/2 →
      costSet t k S ≤ costSet t k B := by
  classical
  let _ := rect_probability ht
  intro B hB barea
  have hi : Integrable (score k (t/4)) (rectMeasure t) :=
    continuous_integrable (by unfold score siteDist radius; fun_prop)
  apply sub_le_sub_left
  apply threshold_optimal (m := m) (gate_integrable hB) (gate_integrable hS.nullMeasurableSet)
  · rw [gate_mul]; exact hi.indicator₀ hB
  · rw [gate_mul]; exact hi.indicator hS
  · rw [gate_integral₀ hB,gate_integral _ hS,barea,area]
  · filter_upwards with p
    rcases lt_trichotomy (score k (t/4) p) m with h|h|h
    · by_cases b : p ∈ B <;> simp [gate,excl p h,b]
      linarith
    · simp [h]
    · by_cases b : p ∈ B <;> simp [gate,incl p h,b]
      linarith

theorem optimal_thresholds {t : ℝ} (ht : 0 < t) :
    ∃ m : ℝ, (rectMeasure t).real {p | m < pref (t/4) p} = 1/2 := by
  let _ := rect_probability ht
  have hC : MeasurableSet (whole t) := box_measurable ..
  have clean (m : ℝ) : ∀ᵐ p ∂rectMeasure t, pref (t/4) p ≠ m := by
    apply (ae_restrict_iff' hC).mpr
    have h := null_preference_level (show 0<t/4 by linarith) m
    have ae : ∀ᵐ p : Pt, ¬ (0 ≤ p.2 ∧ pref (t/4) p=m) := by
      rw [ae_iff]; simpa using h
    filter_upwards [ae] with p hp hC he
    apply hp
    exact ⟨by simpa using hC.2.1,he⟩
  obtain ⟨b,hb⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (whole t)).bddAbove_image
    (pref_continuous (t/4)).abs.continuousOn
  apply half_threshold (pref_continuous _).measurable clean (b := b+1)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Pt)) hC] with p hp
  have h := abs_le.mp (hb (mem_image_of_mem _ hp))
  constructor <;> linarith

/-- A linear optimal set of half area and the squared optimal right half exist
in every unit-area rectangle, with optimality against all null-measurable half sets. -/
theorem two_minimizers {t : ℝ} (ht : 0 < t) :
    ∃ m : ℝ, let S := {p | m < pref (t/4) p}
      (rectMeasure t).real S=1/2 ∧
      (∀ B, NullMeasurableSet B (rectMeasure t) → (rectMeasure t).real B=1/2 →
        costSet t 1 S ≤ costSet t 1 B) ∧
      (∀ B, NullMeasurableSet B (rectMeasure t) → (rectMeasure t).real B=1/2 →
        costSet t 2 (right t) ≤ costSet t 2 B) := by
  obtain ⟨m,hm⟩ := optimal_thresholds ht
  refine ⟨m,hm,?_,?_⟩
  · apply threshold_cost ht (m := m) (measurableSet_lt measurable_const (pref_continuous _).measurable) hm
    · intro p h; simpa [one_score] using h
    · intro p h; exact not_lt.mpr (by simpa [one_score] using h.le)
  · have hR : MeasurableSet (right t) := measurableSet_le measurable_const measurable_fst
    apply threshold_cost ht (m := (t/4)*t-(t/4)^2) hR (special_areas ht).2.2
    · intro p h
      rw [two_score] at h
      change t/2 ≤ p.1
      by_contra! hn
      nlinarith [mul_pos ht (sub_pos.mpr hn)]
    · intro p h
      rw [two_score] at h
      change ¬ t/2 ≤ p.1
      intro hh
      nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hh)]

end MO202779

namespace MO202779
open MeasureTheory Set Filter Topology

/-- On the stated long rectangle, any threshold of half area for the linear cost
incurs at least t²/8192 extra squared cost compared with the vertical cut. -/
theorem crossed_squared_gap {t : ℝ} (ht : 1 ≤ t) {m : ℝ}
    (area : (rectMeasure t).real {p | m < pref (t/4) p} =1/2) :
    t^2/8192 ≤ costSet t 2 {p | m < pref (t/4) p} - costSet t 2 (right t) := by
  classical
  have tp : 0<t := by linarith
  let _ := rect_probability tp
  let μ := rectMeasure t
  let S := {p | m < pref (t/4) p}
  let R := right t
  have hS : MeasurableSet S := measurableSet_lt measurable_const (pref_continuous _).measurable
  have hR : MeasurableSet R := measurableSet_le measurable_const measurable_fst
  let z := fun p : Pt => (gate R p - gate S p)*(p.1-t/2)
  have xi : Integrable (fun p : Pt => p.1) μ := continuous_integrable continuous_fst
  have any {g : Pt → ℝ} (hg : Integrable g μ) {B : Set Pt} (hb : MeasurableSet B) :
      Integrable (fun p => gate B p * g p) μ := by rw [gate_mul]; exact hg.indicator hb
  have expr {g : Pt → ℝ} (hg : Integrable g μ) :
      (∫ p, (gate R p-gate S p)*g p ∂μ) =
      (∫ p, gate R p*g p ∂μ) - ∫ p, gate S p*g p ∂μ := by
    rw [←integral_sub (any hg hR) (any hg hS)]; apply integral_congr_ae
    filter_upwards with x; ring
  have hi : Integrable z μ := by
    have hx := xi.sub (integrable_const (t/2))
    refine ((any hx hR).sub (any hx hS)).congr (Filter.Eventually.of_forall fun p => ?_)
    change gate R p*(p.1-t/2)-gate S p*(p.1-t/2) = _
    dsimp [z]; ring
  have zp : ∀ᵐ p ∂μ, 0 ≤ z p := by
    filter_upwards with p
    by_cases r : p ∈ R <;> by_cases s : p ∈ S <;> simp [z,gate,r,s]
    · change t/2 ≤ p.1 at r; linarith
    · change ¬t/2 ≤ p.1 at r; linarith
  have loc := separating_boxes ht
  have cases := wrong_side_box loc.1 loc.2 (m := m) (u := gate S)
    (fun p hp => by simp [gate,S,hp]) (fun p hp => by simp [gate,S,not_lt.mpr hp.le])
  have pen : t^2/8192 ≤ 2*(t/4)* ∫ p, z p ∂μ := by
    rcases cases with near | far
    · apply box_penalty (box_measurable ..) tp.le (special_areas tp).1.ge hi zp
      intro p hp
      have hx : p.1 ≤ t*(7/16) := hp.1.2
      have hr : p ∉ R := by change ¬t/2 ≤ p.1; linarith
      change t/16 ≤ (gate R p - gate S p)*(p.1-t/2)
      rw [near p hp]
      simp [gate,hr]
      linarith
    · apply box_penalty (box_measurable ..) tp.le (special_areas tp).2.1.ge hi zp
      intro p hp
      have hx : t*(9/16) ≤ p.1 := hp.1.1
      have hr : p ∈ R := by change t/2 ≤ p.1; linarith
      change t/16 ≤ (gate R p - gate S p)*(p.1-t/2)
      rw [far p hp]
      simp [gate,hr]
      linarith
  have mas : (∫ p, gate S p ∂μ) = ∫ p, gate R p ∂μ := by
    rw [gate_integral _ hS,gate_integral _ hR]
    exact area.trans (special_areas tp).2.2.symm
  have ident := quadratic_excess (s := t/4) (c := t/2) (gate_integrable hS.nullMeasurableSet)
    (gate_integrable hR.nullMeasurableSet) (any xi hS) (any xi hR) mas
  have sq : Integrable (fun p : Pt => 2*(t/4)*p.1-(t/4)^2) μ := continuous_integrable (by fun_prop)
  rw [expr sq] at ident
  change _ ≤ ((_ - ∫ p, gate S p*score 2 (t/4) p ∂μ) - (_ - ∫ p, gate R p*score 2 (t/4) p ∂μ))
  simp only [two_score]
  exact pen.trans_eq (by rw [←ident]; ring)

/-- For arbitrarily large squared-cost loss, there is an actual pair of optimal equal-area
two-site assignments on a unit-area convex rectangle with both sites inside it. -/
theorem unbounded_crossed_squared (K : ℝ) :
    ∃ t : ℝ, 1 ≤ t ∧ volume (whole t)=1 ∧ ∃ S : Set Pt,
      MeasurableSet S ∧ (rectMeasure t).real S=1/2 ∧
      (rectMeasure t).real (right t)=1/2 ∧
      (∀ B, NullMeasurableSet B (rectMeasure t) → (rectMeasure t).real B=1/2 →
        costSet t 1 S ≤ costSet t 1 B) ∧
      (∀ B, NullMeasurableSet B (rectMeasure t) → (rectMeasure t).real B=1/2 →
        costSet t 2 (right t) ≤ costSet t 2 B) ∧
      K < costSet t 2 S - costSet t 2 (right t) := by
  let t := 8192*(|K|+1)
  have ht : 1 ≤ t := by dsimp [t]; linarith [abs_nonneg K]
  have pos : 0<t := by linarith
  obtain ⟨m,hm,h1,h2⟩ := two_minimizers pos
  refine ⟨t,ht,unit_area pos,_,measurableSet_lt measurable_const (pref_continuous _).measurable,
    hm,(special_areas pos).2.2,h1,h2,?_⟩
  apply lt_of_lt_of_le _ (crossed_squared_gap ht hm)
  dsimp [t]
  nlinarith [le_abs_self K,sq_nonneg |K|,abs_nonneg K]

end MO202779

namespace MO202779
open MeasureTheory Set Filter Topology
open OMA.S_mo_202779
open scoped ENNReal

noncomputable def coords : Plane ≃ᵐ Pt :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)

theorem coords_preserving : MeasurePreserving coords :=
  (volume_preserving_finTwoArrow ℝ).comp (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp _)

theorem coords_val (p : Plane) : coords p = (p 0,p 1) := rfl

noncomputable def point (s : ℝ) : Plane := coords.symm (s,0)

theorem coordinate_distance (s : ℝ) (p : Plane) : dist p (point s) = siteDist s (coords p) := by
  have h := coords.apply_symm_apply (s,0)
  have h0 : point s 0=s := congrArg Prod.fst h
  have h1 : point s 1=0 := congrArg Prod.snd h
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  change Real.sqrt (dist (p 0) (point s 0)^2+dist (p 1) (point s 1)^2) = _
  simp [h0,h1,Real.dist_eq,sq_abs,siteDist,radius,coords_val]

def planeRegion (t : ℝ) := coords ⁻¹' whole t
noncomputable def sites (t : ℝ) : Fin 2 → Plane := ![point 0,point (t/4)]

theorem convex_region (t : ℝ) : Convex ℝ (planeRegion t) := by
  have h : Convex ℝ (whole t) := (convex_Icc _ _).prod (convex_Icc _ _)
  intro x hx y hy a b ha hb hab
  exact h hx hy ha hb hab

theorem sites_inside {t : ℝ} (ht : 0<t) : Function.Injective (sites t) ∧
    ∀ i, sites t i ∈ planeRegion t := by
  have ne : point 0 ≠ point (t/4) := by
    intro h
    have q := congrArg (fun p : Plane => (coords p).1) h
    simp [point] at q
    linarith
  constructor
  · intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [sites]
  · intro i; fin_cases i <;> simp [sites,planeRegion,point,whole,box,ht.le]
    all_goals first | positivity | constructor <;> positivity | linarith | constructor <;> linarith

theorem to_plane_mass (S : Set Pt) : volume (coords ⁻¹' S) = volume S :=
  coords_preserving.measure_preimage_emb coords.measurableEmbedding S

theorem plane_area {t : ℝ} (ht : 0<t) : volume (planeRegion t)=1 :=
  (to_plane_mass _).trans (unit_area ht)

theorem union_two {X : Type*} (C : Fin 2 → Set X) : (⋃ i, C i) = C 0 ∪ C 1 := by
  ext x; constructor
  · intro h; obtain ⟨i,hi⟩ := mem_iUnion.mp h; fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (h|h)
    · exact mem_iUnion_of_mem 0 h
    · exact mem_iUnion_of_mem 1 h

noncomputable def makePart (t : ℝ) (ht : 0<t) (B : Set Pt) (hb : MeasurableSet B)
    (harea : (rectMeasure t).real B=1/2) : EqualAreaPartition (planeRegion t) 2 := by
  classical
  let _ := rect_probability ht
  let cells : Fin 2 → Set Plane := ![coords ⁻¹' (whole t \ B),coords ⁻¹' (B ∩ whole t)]
  have wholeM : MeasurableSet (whole t) := box_measurable ..
  have total : volume (B ∩ whole t) = (1/2 : ℝ≥0∞) := by
    have h := ENNReal.ofReal_toReal (measure_ne_top (rectMeasure t) B)
    change ENNReal.ofReal ((rectMeasure t).real B) = (rectMeasure t) B at h
    rw [harea, rectMeasure,Measure.restrict_apply hb] at h
    rw [← h,ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num
  have sub : whole t \ B = whole t \ (B ∩ whole t) := by ext; simp only [Set.mem_sdiff,mem_inter_iff]; tauto
  refine ⟨cells,?_,?_,?_,?_⟩
  · intro i; fin_cases i
    · exact (coords.measurable (wholeM.diff hb)).nullMeasurableSet
    · exact (coords.measurable (hb.inter wholeM)).nullMeasurableSet
  · intro i j hn
    fin_cases i <;> fin_cases j <;> try exact (hn rfl).elim
    all_goals apply Set.disjoint_left.mpr; intro x h h'; first | exact h.2 h'.1 | exact h'.2 h.1
  · simp only [union_two]
    ext x
    change (coords x ∈ whole t ∧ coords x ∉ B) ∨ (coords x ∈ B ∧ coords x ∈ whole t) ↔ _
    change _ ↔ coords x ∈ whole t
    tauto
  · intro i; fin_cases i
    · change volume (coords ⁻¹' (whole t \ B)) = _
      rw [to_plane_mass,sub,measure_sdiff inter_subset_right (hb.inter wholeM).nullMeasurableSet (by rw [total]; norm_num),
        unit_area ht,total]
      norm_num
    · change volume (coords ⁻¹' (B ∩ whole t)) = _
      rw [to_plane_mass,total]; norm_num

theorem image_cell {t : ℝ} (P : EqualAreaPartition (planeRegion t) 2) (i : Fin 2) :
    coords.symm ⁻¹' P.cell i ⊆ whole t := by
  intro p hp
  have h : coords.symm p ∈ planeRegion t := P.union_cells ▸ mem_iUnion_of_mem i hp
  simpa [planeRegion] using h

theorem second_cell_area {t : ℝ} (P : EqualAreaPartition (planeRegion t) 2) :
    (rectMeasure t).real (coords.symm ⁻¹' P.cell 1) =1/2 := by
  have hm := (P.measurable_cell 1).preimage coords_preserving.symm.quasiMeasurePreserving
  have hm' := hm.mono_ac (Measure.absolutelyContinuous_of_le (Measure.restrict_le_self (s := whole t)))
  rw [measureReal_def,rectMeasure,Measure.restrict_apply₀ hm',inter_eq_left.mpr (image_cell P 1),
    coords_preserving.symm.measure_preimage_emb coords.symm.measurableEmbedding,P.area_cell]
  norm_num

theorem cells_complement {t : ℝ} (P : EqualAreaPartition (planeRegion t) 2) :
    coords.symm ⁻¹' P.cell 0 = whole t \ (coords.symm ⁻¹' P.cell 1) := by
  have dis := Set.disjoint_left.mp (P.disjoint_cells (show (0 : Fin 2) ≠ 1 by decide))
  have cover := P.union_cells
  rw [union_two] at cover
  ext x; constructor
  · intro hx; exact ⟨image_cell P 0 hx,dis hx⟩
  · rintro ⟨hx,hn⟩
    have hc : coords.symm x ∈ planeRegion t := by simpa [planeRegion] using hx
    rw [←cover] at hc
    exact hc.resolve_right hn

end MO202779

namespace MO202779
open MeasureTheory Set Filter Topology
open OMA.S_mo_202779

/-- The coordinate cost equals the specified sum of two actual Euclidean integrals. -/
theorem native_cost {t : ℝ} (P : EqualAreaPartition (planeRegion t) 2) (k : ℕ) :
    cost k (sites t) P = costSet t k (coords.symm ⁻¹' P.cell 1) := by
  classical
  let B := coords.symm ⁻¹' P.cell 1
  have hB : NullMeasurableSet B volume :=
    (P.measurable_cell 1).preimage coords_preserving.symm.quasiMeasurePreserving
  have hB' := hB.mono_ac (Measure.absolutelyContinuous_of_le (Measure.restrict_le_self (s := whole t)))
  have sub : B ⊆ whole t := image_cell P 1
  let f := fun p : Pt => siteDist 0 p ^ k
  let g := fun p : Pt => siteDist (t/4) p ^ k
  have fint : IntegrableOn f (whole t) := continuous_integrable (by unfold f siteDist radius; fun_prop)
  have gint : IntegrableOn g (whole t) := continuous_integrable (by unfold g siteDist radius; fun_prop)
  have cv (i : Fin 2) (s : ℝ) (same : sites t i = point s) :
      ∫ p in P.cell i, dist p (sites t i)^k = ∫ p in coords.symm ⁻¹' P.cell i, siteDist s p^k := by
    rw [← coords_preserving.symm.setIntegral_preimage_emb coords.symm.measurableEmbedding]
    apply integral_congr_ae; filter_upwards with p; simp [same,coordinate_distance]
  rw [cost,Fin.sum_univ_two,cv 0 0 rfl,cv 1 (t/4) rfl,cells_complement]
  change (∫ p in whole t \ B, f p) + (∫ p in B, g p) =
    (∫ p in whole t, f p) - (∫ p, gate B p * score k (t/4) p ∂rectMeasure t)
  rw [setIntegral_sdiff₀ hB fint sub,gate_mul]
  erw [integral_indicator₀ hB']
  change _ = _ - ∫ p, f p-g p ∂(volume.restrict (whole t)).restrict B
  rw [Measure.restrict_restrict₀ hB',inter_eq_left.mpr sub,integral_sub (fint.mono_set sub) (gint.mono_set sub)]
  ring

theorem make_cost {t : ℝ} (ht : 0<t) {B : Set Pt} (hb : MeasurableSet B)
    (ha : (rectMeasure t).real B=1/2) (k : ℕ) :
    cost k (sites t) (makePart t ht B hb ha) = costSet t k B := by
  rw [native_cost]
  apply congrArg (_ - ·)
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure Pt)) (box_measurable t 0 1 0 1)] with x hx
  have h : x ∈ coords.symm ⁻¹' (makePart t ht B hb ha).cell 1 ↔ x ∈ B := by
    change coords (coords.symm x) ∈ B ∩ whole t ↔ x ∈ B
    simp [hx]
  classical
  by_cases b : x ∈ B
  · simp [gate,b,h.mpr b]
  · simp [gate,b,mt h.mp b]

/-- Disproof of the precise pending Left to Solve registration for Tom Solberg's question. -/
theorem disproves : ¬ OMA.S_mo_202779.claim := by
  rintro ⟨B₁,B₂,h⟩
  obtain ⟨t,ht,_,S,hS,harea,rArea,h1,h2,hgap⟩ := unbounded_crossed_squared B₂
  have pos : 0 < t := by linarith
  have hR : MeasurableSet (right t) := measurableSet_le measurable_const measurable_fst
  let P₁ := makePart t pos S hS harea
  let P₂ := makePart t pos (right t) hR rArea
  have feasible (P : EqualAreaPartition (planeRegion t) 2) :
      NullMeasurableSet (coords.symm ⁻¹' P.cell 1) (rectMeasure t) :=
    ((P.measurable_cell 1).preimage coords_preserving.symm.quasiMeasurePreserving).mono_ac
      (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have opt1 (P : EqualAreaPartition (planeRegion t) 2) :
      cost 1 (sites t) P₁ ≤ cost 1 (sites t) P := by
    rw [show P₁ = _ from rfl,make_cost pos hS harea,native_cost P]
    exact h1 _ (feasible P) (second_cell_area P)
  have opt2 (P : EqualAreaPartition (planeRegion t) 2) :
      cost 2 (sites t) P₂ ≤ cost 2 (sites t) P := by
    rw [show P₂ = _ from rfl,make_cost pos hR rArea,native_cost P]
    exact h2 _ (feasible P) (second_cell_area P)
  have cont := (h 2 (by norm_num) (planeRegion t) (convex_region t) (plane_area pos)
    (sites t) (sites_inside pos).1 (sites_inside pos).2 P₁ P₂ opt1 opt2).2
  change cost 2 (sites t) (makePart t pos S hS harea) -
    cost 2 (sites t) (makePart t pos (right t) hR rArea) ≤ B₂ at cont
  rw [make_cost,make_cost] at cont
  exact hgap.not_ge cont

end MO202779
