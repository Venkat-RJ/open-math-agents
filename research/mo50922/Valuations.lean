import Mathlib
namespace RamsdenSieve

/-- A negative valuation for a rational square minus an integer is even. -/
theorem neg_difference (p : ℕ) [Fact p.Prime] (A : ℤ) (x t : ℚ)
    (eq : x^2=(A:ℚ)+t) (neg : padicValRat p t<0) : Even (padicValRat p t) := by
  have ht : t≠0 := by intro he; simp [he] at neg
  have hn : 0 ≤ padicValRat p (A:ℚ) := by simp
  by_cases ha : A=0
  · have he : t=x^2 := by simpa [ha] using eq.symm
    rw [he,padicValRat.pow]; exact ⟨padicValRat p x,by ring⟩
  have hx : t+(A:ℚ)≠0 := by
    intro e; have e' : t= -(A:ℚ) := by linarith
    rw [e',padicValRat.neg] at neg; omega
  have w := padicValRat.add_eq_of_lt (p:=p) hx ht (by exact_mod_cast ha) (lt_of_lt_of_le neg hn)
  rw [←w,add_comm,←eq,padicValRat.pow]; exact ⟨padicValRat p x,by ring⟩

theorem supported (p : ℕ) [hp : Fact p.Prime] (A N : ℤ) (x y t : ℚ)
    (hn : N≠0) (ht : t≠0) (good : ¬(p:ℤ)∣N) (hx : x^2=A+t) (hy : y^2=A+N/t) :
    Even (padicValRat p t) := by
  have hv : padicValRat p (N:ℚ)=0 := by
    rw [padicValRat.of_int_multiplicity hp.1.ne_one hn,multiplicity_eq_zero.mpr good]; simp
  rcases lt_trichotomy (padicValRat p t) 0 with h|h|h
  · exact neg_difference p A x t hx h
  · simp [h]
  · have w : padicValRat p ((N:ℚ)/t)= -padicValRat p t := by rw [padicValRat.div (by exact_mod_cast hn) ht,hv,zero_sub]
    have he := neg_difference p A y (N/t) hy (by rw [w]; omega)
    simpa [w] using he

/-- Writing b=m/n removes every denominator from the exceptional integer m^4-n^4. -/
theorem from_surface (m n : ℤ) (hn : n≠0) (x y : ℚ)
    (h : x^2*y^2+1=(x^2+y^2)*((m:ℚ)/n)^2) :
    ((n*x)^2-m^2)*((n*y)^2-m^2)=(m:ℚ)^4-n^4 := by
  have h' : (x^2*y^2+1)*(n:ℚ)^2=(x^2+y^2)*m^2 := by
    field_simp at h; linarith
  linear_combination (n:ℚ)^2*h'

#print axioms supported
#print axioms from_surface
end RamsdenSieve
