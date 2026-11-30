import Surface
namespace RamsdenFamily
open Ramsden

def P (k : ℚ) := 3+6*k^2-k^4
def Q (k : ℚ) := 3*k^4+6*k^2-1
def W (k : ℚ) := k^8+28*k^6+6*k^4+28*k^2+1
def X (k : ℚ) := P k / Q k
def Y (k : ℚ) := k*X k
def Z (k : ℚ) := W k / (P k * Q k)

theorem family (k : ℚ) (hp : P k≠0) (hq : Q k≠0) : onSurface (Z k) (X k) (Y k) := by
  dsimp [onSurface,Z,X,Y]
  field_simp [hp,hq]; dsimp [P,Q,W]; ring

theorem nondegenerate {k : ℚ} (hk : 3≤k) : P k<0 ∧ 0<Q k ∧ 0<W k := by
  have kk : 9≤k^2 := (by nlinarith [sq_nonneg (k-3)] : 9≤k^2)
  have k4 : 9*k^2≤k^4 := by nlinarith only [mul_nonneg (sub_nonneg.mpr kk) (sq_nonneg k)]
  refine ⟨?_,?_,?_⟩
  · dsimp [P]; nlinarith
  · dsimp [Q]; nlinarith [sq_nonneg (k^2)]
  · dsimp [W]; positivity

theorem slope_recovers {k : ℚ} (hk : 3≤k) : Y k / X k = k := by
  obtain ⟨hp,hq,_⟩ := nondegenerate hk
  have hn : X k≠0 := div_ne_zero hp.ne hq.ne'
  exact mul_div_cancel_right₀ k hn

theorem infinitely_many : Set.Infinite {p : ℚ × ℚ × ℚ |
    onSurface p.2.2 p.1 p.2.1 ∧ p.1≠0 ∧ p.2.1≠0 ∧ p.2.2≠0} := by
  let f (n : ℕ) : ℚ×ℚ×ℚ := (X (n+3),Y (n+3),Z (n+3))
  have hI : Function.Injective f := by
    intro n m h
    have hq := congrArg (fun p : ℚ×ℚ×ℚ => p.2.1 / p.1) h
    change Y (n+3)/X (n+3)=Y (m+3)/X (m+3) at hq
    rw [slope_recovers (by linarith [Nat.cast_nonneg (α:=ℚ) n] : (3:ℚ) ≤ (n:ℚ)+3),slope_recovers (by linarith [Nat.cast_nonneg (α:=ℚ) m] : (3:ℚ) ≤ (m:ℚ)+3)] at hq
    exact_mod_cast (add_right_cancel hq)
  apply (Set.infinite_range_of_injective hI).mono
  rintro _ ⟨n,rfl⟩
  have kn : 3≤(n:ℚ)+3 := by linarith [Nat.cast_nonneg (α:=ℚ) n]
  obtain ⟨hp,hq,hw⟩ := nondegenerate kn
  have xx : X (n+3)≠0 := div_ne_zero hp.ne hq.ne'
  refine ⟨family _ hp.ne hq.ne',xx,mul_ne_zero (by positivity) xx,div_ne_zero hw.ne' (mul_ne_zero hp.ne hq.ne')⟩

theorem sample : (X 2,Y 2,Z 2)=((11/71:ℚ),(22/71:ℚ),(2257/781:ℚ)) := by norm_num [X,Y,Z,P,Q,W]

#print axioms family
#print axioms infinitely_many
end RamsdenFamily
