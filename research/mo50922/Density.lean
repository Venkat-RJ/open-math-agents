import FixedSlope
namespace RamsdenDensity
open Polynomial Ramsden RamsdenSlope

def slope (n : ℕ) : ℚ := ((3:ℚ)^(n+1))⁻¹

theorem slope_val (n : ℕ) : v (slope n)= -((n:ℤ)+1) := by
  have h : padicValRat 3 3=1 := padicValRat.self (by decide : 1<3)
  simp [slope,v,padicValRat.inv,padicValRat.pow,h]

theorem slope_injective : Function.Injective slope := by
  intro a b h; have he := congrArg v h; rw [slope_val,slope_val] at he; omega

noncomputable def atPoint (p : Polynomial (Polynomial ℚ)) (x y : ℚ) := (p.map (evalRingHom x)).eval y

theorem restrict_line (p : Polynomial (Polynomial ℚ)) (x k : ℚ) :
    (p.eval (C k*X)).eval x=atPoint p x (k*x) := by
  have e := (eval_map_apply (p:=p) (evalRingHom x) (C k*X)).symm
  change (p.eval (C k*X)).eval x=(p.map (evalRingHom x)).eval ((C k*X).eval x) at e
  rw [eval_mul,eval_C,eval_X] at e
  exact e

/-- The plane projection of the rational points is Zariski dense. -/
theorem projection_dense (p : Polynomial (Polynomial ℚ))
    (zero : ∀ x y z : ℚ, onSurface z x y → atPoint p x y=0) : p=0 := by
  have onLine (k : ℚ) (hk : v k<0) : p.eval (C k*X)=0 := by
    apply eq_zero_of_infinite_isRoot
    apply (infinitely_many_on_slope hk).mono
    rintro x ⟨z,hz⟩
    exact (restrict_line p x k).trans (zero x _ z hz)
  have vertical (x : ℚ) (hx : x≠0) : p.map (evalRingHom x)=0 := by
    let f (n : ℕ) := slope n*x
    have inj : Function.Injective f := fun i j eq => slope_injective (mul_right_cancel₀ hx eq)
    apply eq_zero_of_infinite_isRoot
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨n,rfl⟩
    change atPoint p x (slope n*x)=0
    rw [←restrict_line,onLine (slope n) (by rw [slope_val]; omega),eval_zero]
  ext i
  have hcoef : p.coeff i=0 := by
    apply eq_zero_of_infinite_isRoot
    let f (n : ℕ) : ℚ := n+1
    have inj : Function.Injective f := by intro a b eq; dsimp [f] at eq; exact_mod_cast (add_right_cancel eq)
    apply (Set.infinite_range_of_injective inj).mono
    rintro _ ⟨n,rfl⟩
    have h := congrArg (fun q : Polynomial ℚ => q.coeff i) (vertical (f n) (by dsimp [f]; positivity))
    simpa [IsRoot] using h
  simp [hcoef]

#print axioms projection_dense
end RamsdenDensity
