import Density
namespace RamsdenClosure
open Polynomial Ramsden RamsdenDensity
noncomputable section

abbrev R := Polynomial (Polynomial ℚ)
abbrev T := Polynomial R
def den : R := (C X)^2+X^2
def num : R := (C X)^2*X^2+1
def equation : T := C den*X^2-C num

def point (x y : ℚ) : R →+* ℚ := (evalRingHom y).comp (mapRingHom (evalRingHom x))
def value (x y z : ℚ) : T →+* ℚ := (evalRingHom z).comp (mapRingHom (point x y))

theorem point_apply (x y : ℚ) (p : R) : point x y p=atPoint p x y := rfl
theorem eq_at (x y z : ℚ) (h : onSurface z x y) : value x y z equation=0 := by
  simp [value,point,equation,den,num,eval_add,eval_sub,eval_mul,eval_pow]
  unfold onSurface at h; linarith

/-- A quadratic in z is enough to reduce the z-degree to at most one after clearing factors of its leading coefficient. -/
theorem remainder (P : T) : ∃ n : ℕ, ∃ A B : R, ∃ K : T,
    (C den)^n*P=C A+C B*X+equation*K := by
  induction P using Polynomial.induction_on with
  | C a => exact ⟨0,a,0,0,by simp⟩
  | add p q ih jh =>
    obtain ⟨n,A,B,K,h⟩ := ih
    obtain ⟨m,A',B',K',h'⟩ := jh
    refine ⟨n+m,den^m*A+den^n*A',den^m*B+den^n*B',(C den)^m*K+(C den)^n*K',?_⟩
    calc
      _ = (C den)^m*((C den)^n*p)+(C den)^n*((C den)^m*q) := by rw [pow_add]; ring
      _ = _ := by rw [h,h']; simp only [map_mul,map_add,map_pow]; ring
  | monomial j a ih =>
    obtain ⟨n,A,B,K,h⟩ := ih
    refine ⟨n+1,B*num,den*A,C B+C den*K*X,?_⟩
    unfold equation at h ⊢
    calc
      _ = C den*X*((C den)^n*(C a*X^j)) := by simp only [pow_succ]; ring
      _ = _ := by rw [h]; simp only [map_mul]; ring

theorem signs (A B : R) (x y z : ℚ) (hs : onSurface z x y)
    (h : point x y A + point x y B*z=0) (h' : point x y A + point x y B*(-z)=0) :
    point x y A=0 ∧ point x y B=0 := by
  have hz : z≠0 := by rintro rfl; unfold onSurface at hs; norm_num at hs; nlinarith [sq_nonneg (x*y)]
  have prod : point x y B*z=0 := by linarith only [h,h']
  exact ⟨by linarith only [prod,h],(mul_eq_zero.mp prod).resolve_right hz⟩

/-- The rational points impose only the defining equation on the open chart where x²+y² is invertible. -/
theorem closure_certificate (P : T) (vanish : ∀ x y z : ℚ, onSurface z x y → value x y z P=0) :
    ∃ n : ℕ, ∃ K : T, (C den)^n*P=equation*K := by
  obtain ⟨n,A,B,K,h⟩ := remainder P
  have spec (x y z : ℚ) (hs : onSurface z x y) : point x y A+point x y B*z=0 := by
    have eq := congrArg (value x y z) h
    simp only [map_mul,map_pow,map_add,vanish x y z hs,eq_at x y z hs,mul_zero,zero_mul,add_zero] at eq
    simpa [value] using eq.symm
  have vanishAB (x y z : ℚ) (hs : onSurface z x y) := signs A B x y z hs (spec x y z hs)
    (spec x y (-z) (by simpa [onSurface] using hs))
  have hA := projection_dense A (fun x y z hs => (vanishAB x y z hs).1)
  have hB := projection_dense B (fun x y z hs => (vanishAB x y z hs).2)
  exact ⟨n,K,by simpa [hA,hB] using h⟩

#print axioms closure_certificate
end
end RamsdenClosure
