import IntegerSpectrum

namespace DifferenceGaps
open Finset Complex

variable {M : ℕ} [NeZero M]

theorem norm_char (k : ZMod M) : ‖ZMod.stdAddChar k‖ = 1 := by
  exact Circle.norm_coe _

theorem power_le_card (A : Finset (ZMod M)) (k : ZMod M) : power A k ≤ (A.card:ℝ)^2 := by
  have h : ‖amp ((↑) : A → ZMod M) k‖ ≤ (A.card:ℝ) := by
    unfold amp
    calc
      _ ≤ ∑ i : A, ‖ZMod.stdAddChar (i.val*k)‖ := norm_sum_le _ _
      _ = _ := by simp
  rw [power,Complex.normSq_eq_norm_sq]
  gcongr

theorem interval_amp {h : ℕ} (hm : h ≤ M) (k : ZMod M) :
    amp ((↑) : residues M (Icc 0 ((h:ℤ)-1)) → ZMod M) k =
    ∑ j ∈ range h, ZMod.stdAddChar k ^ j := by
  rw [amp, sum_coe_sort _ (fun x : ZMod M => ZMod.stdAddChar (x*k))]
  symm
  apply sum_bij (fun (j : ℕ) _ => (j : ZMod M))
  · intro a ha
    refine mem_image.mpr ⟨(a:ℤ),mem_Icc.mpr ⟨by omega,?_⟩,by simp⟩
    have := mem_range.mp ha; omega
  · intro a ha b hb he
    have := (ZMod.natCast_eq_natCast_iff' a b M).mp he
    simpa [Nat.mod_eq_of_lt (lt_of_lt_of_le (mem_range.mp ha) hm),
      Nat.mod_eq_of_lt (lt_of_lt_of_le (mem_range.mp hb) hm)] using this
  · intro b hb
    obtain ⟨a,ha,rfl⟩ := (mem_image (f:=fun s : ℤ => (s : ZMod M))).mp hb
    obtain ⟨l,u⟩ := mem_Icc.mp ha
    exact ⟨a.toNat,mem_range.mpr (by omega),by rw [←Int.cast_natCast,Int.toNat_of_nonneg l]⟩
  · intro a _
    rw [←AddChar.map_nsmul_eq_pow,nsmul_eq_mul]

theorem interval_chord {h : ℕ} (hm : h ≤ M) (k : ZMod M) :
    power (residues M (Icc 0 ((h:ℤ)-1))) k * ‖ZMod.stdAddChar k-1‖^2 ≤ 4 := by
  let z := ZMod.stdAddChar k
  have hz : ‖z‖=1 := norm_char _
  have hb : ‖(∑ j ∈ range h,z^j)*(z-1)‖ ≤ 2 := by
    rw [geom_sum_mul]
    calc
      _ ≤ ‖z^h‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by simp [norm_pow,hz]; norm_num
  rw [norm_mul] at hb
  rw [power,Complex.normSq_eq_norm_sq,interval_amp hm]
  change ‖∑ j ∈ range h, z^j‖^2 * ‖z-1‖^2 ≤ 4
  nlinarith only [sq_nonneg (2 - ‖∑ j ∈ range h, z^j‖*‖z-1‖),
    mul_nonneg (show 0≤2-‖∑ j ∈ range h, z^j‖*‖z-1‖ by linarith)
      (show 0≤2+‖∑ j ∈ range h, z^j‖*‖z-1‖ by positivity)]

noncomputable def frequencyDistance (k : ZMod M) : ℝ :=
  min ((k.val:ℝ)/M) (1-(k.val:ℝ)/M)

theorem chord_distance (k : ZMod M) : 4*frequencyDistance k ≤ ‖ZMod.stdAddChar k-1‖ := by
  let u := (k.val:ℝ)/M
  have hm : (0:ℝ)<M := by exact_mod_cast NeZero.pos M
  have hu : 0≤u := by dsimp [u]; positivity
  have hu' : u≤1 := by dsimp [u]; rw [div_le_one hm]; exact_mod_cast (ZMod.val_lt k).le
  have hphase : (ZMod.stdAddChar k).re = Real.cos (2*(Real.pi*u)) := by
    rw [ZMod.stdAddChar_apply,ZMod.toCircle_eq_circleExp,Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
    simp [u,mul_assoc]
  have hs : 0≤Real.sin (Real.pi*u) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hlen : ‖ZMod.stdAddChar k-1‖=2*Real.sin (Real.pi*u) := by
    have eq := Complex.normSq_sub (ZMod.stdAddChar k) 1
    simp only [Complex.normSq_eq_norm_sq,norm_char,one_pow,map_one,mul_one,hphase,
      Real.cos_two_mul] at eq
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi*u),norm_nonneg (ZMod.stdAddChar k-1)]
  rw [hlen]
  change 4*min u (1-u) ≤ _
  have half (v : ℝ) (hv : 0≤v) (hh : v≤1/2) : 2*v ≤ Real.sin (Real.pi*v) := by
    have temp := Real.mul_le_sin (x:=Real.pi*v) (by positivity) (by nlinarith [Real.pi_pos])
    convert temp using 1
    field_simp
  by_cases small : u≤1/2
  · rw [min_eq_left (by linarith)]
    linarith [half u hu small]
  · rw [min_eq_right (by linarith)]
    have e := half (1-u) (by linarith) (by linarith)
    rw [show Real.pi*(1-u)=Real.pi-(Real.pi*u) by ring,Real.sin_pi_sub] at e
    linarith

#print axioms interval_chord
#print axioms chord_distance
end DifferenceGaps
