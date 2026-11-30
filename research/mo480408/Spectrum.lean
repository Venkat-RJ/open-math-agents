import Mathlib

namespace DifferenceGaps
open Finset Complex
open scoped ComplexConjugate

variable {M : ℕ} [NeZero M]
variable {I J : Type*} [Fintype I] [Fintype J]

noncomputable def amp (f : I → ZMod M) (k : ZMod M) : ℂ :=
  ∑ i, ZMod.stdAddChar (f i*k)

theorem orthogonal (z : ZMod M) :
    ∑ k, ZMod.stdAddChar (z*k) = if z=0 then (M:ℂ) else 0 := by
  split_ifs with h
  · simp [h,AddChar.map_zero_eq_one,ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar M h)

theorem char_neg (z : ZMod M) : ZMod.stdAddChar (-z) = conj (ZMod.stdAddChar z) := by
  rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv,Circle.coe_inv_eq_conj]

theorem corr_at (f : I → ZMod M) (k t : ZMod M) :
    (Complex.normSq (amp f k) : ℂ)*ZMod.stdAddChar (-(t*k)) =
      ∑ i, ∑ j, ZMod.stdAddChar ((f i-f j-t)*k) := by
  rw [← Complex.mul_conj]
  simp only [amp,map_sum,sum_mul,mul_sum,sub_eq_add_neg,add_mul,neg_mul,AddChar.map_add_eq_mul,char_neg]
  rw [sum_comm]
  
theorem corr_count (f : I → ZMod M) (t : ZMod M) :
    ∑ k, (Complex.normSq (amp f k) : ℂ)*ZMod.stdAddChar (-(t*k)) =
    ∑ i, ∑ j, if f i-f j-t=0 then (M:ℂ) else 0 := by
  simp_rw [corr_at]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  simp_rw [orthogonal]

theorem parseval (f : I → ZMod M) (hi : Function.Injective f) :
    ∑ k, Complex.normSq (amp f k) = (Fintype.card I:ℝ)*M := by
  classical
  have iden (i j : I) : f i-f j-0=0 ↔ j=i := by
    rw [sub_zero,sub_eq_zero,hi.eq_iff,eq_comm]
  have h := corr_count f 0
  simp only [zero_mul,neg_zero,AddChar.map_zero_eq_one,mul_one,iden,sum_ite_eq',mem_univ,
    if_true,sum_const,card_univ,nsmul_eq_mul] at h
  have hr := congrArg Complex.re h
  simpa [Complex.re_sum] using hr

theorem empty_corr (f : I → ZMod M) (t : ZMod M) (hg : ∀ i j, f i-f j ≠ t) :
    ∑ k, Complex.normSq (amp f k) * (ZMod.stdAddChar (-(t*k))).re = 0 := by
  have hn (i j : I) : f i-f j-t ≠ 0 := sub_ne_zero.mpr (hg i j)
  have h := congrArg Complex.re (corr_count f t)
  simpa [Complex.re_sum,hn,Complex.mul_re] using h

theorem amp_prod (f : I → ZMod M) (g : J → ZMod M) (k : ZMod M) :
    amp (fun p : I×J => f p.1 + g p.2) k = amp f k * amp g k := by
  simp only [amp,Fintype.sum_prod_type,add_mul,AddChar.map_add_eq_mul,sum_mul,mul_sum]
  rw [sum_comm]

noncomputable def quad {A B : Finset (ZMod M)} (p : A × A × A × B) : ZMod M :=
  p.1.val + (p.2.1.val + (p.2.2.1.val + p.2.2.2.val))

theorem amp_quad (A B : Finset (ZMod M)) (k : ZMod M) :
    amp (quad (A:=A) (B:=B)) k = amp ((↑) : A → ZMod M) k ^ 3 * amp ((↑) : B → ZMod M) k := by
  unfold quad
  let f : A → ZMod M := Subtype.val
  let g : B → ZMod M := Subtype.val
  let v : A×B → ZMod M := fun p => f p.1+g p.2
  let u : A×A×B → ZMod M := fun p => f p.1+v p.2
  change amp (fun p : A×A×A×B => f p.1+u p.2) k = _
  rw [amp_prod f u,show amp u k = _ from amp_prod f v k,show amp v k = _ from amp_prod f g k]
  dsimp [f,g]
  ring

noncomputable def power (A : Finset (ZMod M)) (k : ZMod M) : ℝ :=
  Complex.normSq (amp ((↑) : A → ZMod M) k)

theorem spectral_zero (A B : Finset (ZMod M)) (t : ZMod M)
    (hg : ∀ i j : A×A×A×B, quad i-quad j≠t) :
    ∑ k, (power A k)^3 * power B k * (ZMod.stdAddChar (-(t*k))).re = 0 := by
  have h := empty_corr (quad (A:=A) (B:=B)) t hg
  simpa only [amp_quad,map_mul,map_pow,power] using h

theorem power_zero (A : Finset (ZMod M)) : power A 0 = (A.card:ℝ)^2 := by
  simp [power,amp,AddChar.map_zero_eq_one,Complex.normSq_apply,pow_two]


/-- A missed translate forces a single nontrivial frequency with large set
amplitude, large smoothing amplitude and negative phase simultaneously. -/
theorem spectral_witness (A B : Finset (ZMod M)) (t : ZMod M)
    (ha : 0 < A.card) (hd : A.card < M)
    (hg : ∀ i j : A×A×A×B, quad i-quad j≠t) :
    ∃ k : ZMod M, k≠0 ∧
      (A.card:ℝ)^5*(B.card:ℝ)^2 ≤ ((M:ℝ)-A.card) *
        ((power A k)^2*power B k * -(ZMod.stdAddChar (-(t*k))).re) := by
  classical
  let E := (univ : Finset (ZMod M)).erase 0
  let score (k : ZMod M) := (power A k)^2 * power B k * -(ZMod.stdAddChar (-(t*k))).re
  have hA : 0 < (A.card:ℝ) := by exact_mod_cast ha
  have hD : (A.card:ℝ) < M := by exact_mod_cast hd
  have mass : ∑ k ∈ E, power A k = (A.card:ℝ)*((M:ℝ)-A.card) := by
    have hall := parseval ((↑) : A → ZMod M) Subtype.val_injective
    change ∑ k, power A k = (Fintype.card A:ℝ)*M at hall
    rw [Fintype.card_coe] at hall
    have hs := sum_erase_add (s:=univ) (f:=power A) (mem_univ (0 : ZMod M))
    rw [power_zero] at hs
    change ∑ k ∈ E, power A k + _ = _ at hs
    nlinarith
  have hE : E.Nonempty := by
    by_contra! h
    rw [h,sum_empty] at mass
    nlinarith [mul_pos hA (sub_pos.mpr hD)]
  obtain ⟨k,hk,hm⟩ := E.exists_max_image score hE
  refine ⟨k,(mem_erase.mp hk).1,?_⟩
  have cz := spectral_zero A B t hg
  have split := sum_erase_add (s:=univ)
    (f:=fun j => (power A j)^3*power B j*(ZMod.stdAddChar (-(t*j))).re) (mem_univ (0:ZMod M))
  rw [cz] at split
  simp only [power_zero,mul_zero,neg_zero,AddChar.map_zero_eq_one,Complex.one_re,mul_one] at split
  have eqn : ∑ j ∈ E, power A j * score j = (A.card:ℝ)^6*(B.card:ℝ)^2 := by
    calc
      _ = -(∑ j ∈ E,(power A j)^3*power B j*(ZMod.stdAddChar (-(t*j))).re) := by
        rw [←sum_neg_distrib]; apply sum_congr rfl; intro j _; dsimp [score]; ring
      _ = _ := by dsimp [E]; linarith
  have hle : ∑ j ∈ E, power A j * score j ≤ (∑ j ∈ E, power A j) * score k := by
    rw [sum_mul]; apply sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (hm j hj) (Complex.normSq_nonneg _)
  rw [eqn,mass] at hle
  apply (le_of_mul_le_mul_left (a:= (A.card:ℝ)) _ hA)
  nlinarith only [hle]

#print axioms spectral_witness

#print axioms parseval
#print axioms spectral_zero
end DifferenceGaps
