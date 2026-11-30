import OMAStatements.S_mo_50922
import Mathlib

/-!
# Recovering the rational points of Ramsden's surface from its conic pencil

Source: https://mathoverflow.net/questions/50922/the-surface-x2-y2-1-x2-y2-z2
Credit: @Venkat-RJ

The parameter b is the original coordinate z. For each affine point of
Ramsden's conic, compute all lifts using integer square roots on rational
numerators and denominators. The assertion includes the two exceptional
types of fibres and exhaustiveness of the rational one-parameter conic search.
-/

namespace RamsdenProof
open OMA.S_mo_50922

theorem root_spec (v x : ℚ) : x∈roots v ↔ x^2=v := by
  unfold roots
  split_ifs with h
  · simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (rfl|rfl) <;> simpa using h
    · intro H
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (H.trans h.symm) with e|e
      · exact Or.inl e
      · exact Or.inr e
  · simp only [Finset.notMem_empty,false_iff]
    rintro rfl; apply h
    simp only [pow_two,Rat.sqrt_eq,abs_mul_abs_self]

theorem lifts_spec (b C D x y : ℚ) : (x,y)∈lifts b C D ↔
    x^2=b^2+D-b^2*C ∧ y^2=b^2-D-b^2*C := by
  simp [lifts,root_spec]

theorem product_eq (b x y : ℚ) :
    onSurface b x y ↔ (x^2-b^2)*(y^2-b^2)=b^4-1 := by unfold onSurface; constructor <;> intro h <;> linarith

theorem no_zero (x y : ℚ) : ¬onSurface 0 x y := by
  unfold onSurface; norm_num; nlinarith [sq_nonneg (x*y)]

theorem at_unit (b x y : ℚ) (h : b^2=1) :
    onSurface b x y ↔ x^2=1 ∨ y^2=1 := by
  rw [product_eq]
  have hh : b^4=1 := by linear_combination (b^2+1)*h
  simp [hh,h,sub_eq_zero]

theorem projection_eq (b x y C D : ℚ) (hb : b≠0) :
    projection b x y=(C,D) ↔ x^2=b^2+D-b^2*C ∧ y^2=b^2-D-b^2*C := by
  simp only [projection,Prod.mk.injEq]
  rw [div_eq_iff (by positivity : (2:ℚ)*b^2≠0),div_eq_iff (by norm_num : (2:ℚ)≠0)]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

theorem conic_iff (b x y C D : ℚ) (hx : x^2=b^2+D-b^2*C) (hy : y^2=b^2-D-b^2*C) :
    onConic b C D ↔ onSurface b x y := by
  rw [product_eq,hx,hy]
  unfold onConic; constructor <;> intro h <;> linarith

theorem fibre (b C D : ℚ) (hb : b≠0) (h : onConic b C D) (x y : ℚ) :
    (x,y)∈lifts b C D ↔ onSurface b x y ∧ projection b x y=(C,D) := by
  rw [lifts_spec,projection_eq _ _ _ _ _ hb]
  exact ⟨fun w => ⟨(conic_iff _ _ _ _ _ w.1 w.2).mp h,w⟩,And.right⟩

theorem param_conic (b t : ℚ) (hb : b≠0) (ht : t≠0) :
    onConic b (lineParam b t).1 (lineParam b t).2 := by
  dsimp [onConic,lineParam]; field_simp; ring

theorem param_surj {b C D : ℚ} (hb : b≠0) (hn : b^4≠1) (h : onConic b C D) :
    ∃ t : ℚ, t≠0 ∧ lineParam b t=(C,D) := by
  let t := D-b^2*C
  have hp : t*(D+b^2*C)=1-b^4 := by dsimp [t]; unfold onConic at h; linarith
  have ht : t≠0 := by intro e; rw [e,zero_mul] at hp; exact hn (by linarith)
  have q : (1-b^4)/t=D+b^2*C := by rw [div_eq_iff ht]; linarith
  refine ⟨t,ht,?_⟩
  simp only [lineParam,q,Prod.mk.injEq,t]
  constructor
  · field_simp; ring
  · ring

theorem everything : classification := by
  refine ⟨no_zero,at_unit,fibre,?_⟩
  intro b x y hb hn
  constructor
  · intro h
    obtain ⟨C,D,he⟩ : ∃ C D, projection b x y=(C,D) := ⟨_,_,rfl⟩
    obtain ⟨hx,hy⟩ := (projection_eq _ _ _ _ _ hb).mp he
    have hc := (conic_iff _ _ _ _ _ hx hy).mpr h
    obtain ⟨t,ht,et⟩ := param_surj hb hn hc
    exact ⟨t,ht,by simpa [et] using (fibre _ _ _ hb hc x y).mpr ⟨h,he⟩⟩
  · rintro ⟨t,ht,mem⟩
    exact ((fibre _ _ _ hb (param_conic _ _ hb ht) x y).mp mem).1

end RamsdenProof

theorem OMA.solution : type_of% @OMA.S_mo_50922.main := RamsdenProof.everything
