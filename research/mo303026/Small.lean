import Mathlib

namespace CairoColour
open Complex
def center (i j : ℤ) : ℂ := ⟨14*(i:ℝ)+7*(j:ℝ),12*(j:ℝ)⟩
def color (i j : ℤ) : Fin 7 := ⟨((i+3*j)%7).toNat,by omega⟩

theorem norm_from_coordinates (z : ℂ) (a b t : ℝ) (ha : |z.re| ≤ a) (hb : |z.im| ≤ b)
    (ht : 0 ≤ t) (hs : a^2+b^2 ≤ t^2) : ‖z‖ ≤ t := by
  have c := sq_le_sq₀ (abs_nonneg z.re) ((abs_nonneg z.re).trans ha)
  have d := sq_le_sq₀ (abs_nonneg z.im) ((abs_nonneg z.im).trans hb)
  have h₁ := c.mpr ha; have h₂ := d.mpr hb
  rw [sq_abs] at h₁ h₂
  have e := Complex.sq_norm z
  simp only [Complex.normSq_apply] at e
  nlinarith [norm_nonneg z]

theorem rounded (x : ℝ) (w : ℕ) (hw : 0 < w) :
    ∃ i : ℤ, -(w:ℝ) ≤ x-2*w*i ∧ x-2*w*i ≤ w := by
  let t := (x+w)/(2*w)
  have hn : (0:ℝ) < 2*w := by positivity
  have lo := Int.floor_le t
  have hi := Int.lt_floor_add_one t
  dsimp [t] at lo hi
  rw [le_div_iff₀ hn] at lo
  rw [div_lt_iff₀ hn] at hi
  exact ⟨⌊t⌋,by dsimp [t]; linarith,by dsimp [t]; linarith⟩

theorem cover (z : ℂ) : ∃ i j : ℤ, ‖z-center i j‖ ≤ 17/2 := by
  obtain ⟨j,lo,hi⟩ := rounded z.im 6 (by decide)
  obtain ⟨i,left,right⟩ := rounded (z.re-7*j) 7 (by decide)
  norm_num at lo hi left right
  let x := z.re-(14*i+7*j)
  let y := z.im-12*j
  have hx : -7 ≤ x ∧ x ≤ 7 := by dsimp [x]; constructor <;> linarith
  have hy : -6 ≤ y ∧ y ≤ 6 := by dsimp [y]; constructor <;> linarith
  have near (i' j' : ℤ) (a b : ℝ) (ha : |z.re-(14*i'+7*j')| ≤ a)
      (hb : |z.im-12*j'| ≤ b) (hs : a^2+b^2 ≤ (17/2:ℝ)^2) :
      ‖z-center i' j'‖ ≤ 17/2 := norm_from_coordinates _ a b _ ha hb (by norm_num) hs
  by_cases narrow : |x| ≤ 5
  · exact ⟨i,j,near i j 5 6 narrow (abs_le.mpr hy) (by norm_num)⟩
  by_cases shallow : |y| ≤ 4
  · exact ⟨i,j,near i j 7 4 (abs_le.mpr hx) shallow (by norm_num)⟩
  dsimp [x,y] at *
  rw [abs_le] at narrow shallow
  by_cases xp : 0 ≤ z.re-(14*i+7*j) <;> by_cases yp : 0 ≤ z.im-12*j
  · refine ⟨i,j+1,near _ _ 2 8 ?_ ?_ (by norm_num)⟩ <;> rw [abs_le] <;> push_cast <;> constructor <;> grind -ring
  · refine ⟨i+1,j-1,near _ _ 2 8 ?_ ?_ (by norm_num)⟩ <;> rw [abs_le] <;> push_cast <;> constructor <;> grind -ring
  · refine ⟨i-1,j+1,near _ _ 2 8 ?_ ?_ (by norm_num)⟩ <;> rw [abs_le] <;> push_cast <;> constructor <;> grind -ring
  · refine ⟨i,j-1,near _ _ 2 8 ?_ ?_ (by norm_num)⟩ <;> rw [abs_le] <;> push_cast <;> constructor <;> grind -ring

theorem grid_bound (i j : ℤ) (hne : i≠0 ∨ j≠0) (hc : (i+3*j)%7=0) :
    36^2 ≤ (14*i+7*j)^2+(12*j)^2 := by
  by_cases large : 3 ≤ |j|
  · have h := (sq_le_sq₀ (by decide : (0:ℤ) ≤ 3) (abs_nonneg j)).mpr large
    rw [sq_abs] at h
    nlinarith [sq_nonneg (14*i+7*j)]
  obtain ⟨jl,ju⟩ := abs_lt.mp (lt_of_not_ge large)
  by_cases big : 36 ≤ |14*i+7*j|
  · have h := (sq_le_sq₀ (by decide : (0:ℤ) ≤ 36) (abs_nonneg _)).mpr big
    rw [sq_abs] at h
    nlinarith [sq_nonneg (12*j)]
  obtain ⟨wl,wu⟩ := abs_lt.mp (lt_of_not_ge big)
  have il : -3 ≤ i := by omega
  have iu : i ≤ 3 := by omega
  have lb : -2 ≤ j := by omega
  have ub : j ≤ 2 := by omega
  interval_cases i <;> interval_cases j <;> norm_num at *

theorem separated {i j a b : ℤ} (hcol : color i j=color a b) (hne : (i,j)≠(a,b)) :
    36 ≤ ‖center i j-center a b‖ := by
  have hc := congrArg Fin.val hcol
  simp only [color] at hc
  have hdiff : (i-a+3*(j-b))%7=0 := by omega
  have hh := grid_bound (i-a) (j-b) (by by_contra! h; exact hne (by ext <;> omega)) hdiff
  have hreal : (36:ℝ)^2 ≤ (14*((i:ℝ)-a)+7*((j:ℝ)-b))^2+(12*((j:ℝ)-b))^2 := by exact_mod_cast hh
  have eq := Complex.sq_norm (center i j-center a b)
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,center] at eq
  dsimp [center]
  apply (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp
  nlinarith only [eq,hreal]

#print axioms cover
#print axioms separated
end CairoColour
