import Section
namespace RamsdenSlope
open Ramsden RamsdenFamily

abbrev v (t : ℚ) := padicValRat 3 t
local instance three_prime : Fact (Nat.Prime 3) := ⟨by decide⟩

theorem vmul {a b : ℚ} (ha : a≠0) (hb : b≠0) : v (a*b)=v a+v b := padicValRat.mul ha hb
theorem vpow (a : ℚ) (n : ℕ) : v (a^n)=n*v a := padicValRat.pow a
theorem vdiv {a b : ℚ} (ha : a≠0) (hb : b≠0) : v (a/b)=v a-v b := padicValRat.div ha hb

theorem leading {a b : ℚ} (ha : a≠0) (hb : b≠0) (h : v a < v b) :
    a+b≠0 ∧ v (a+b)=v a := by
  have hne : a+b≠0 := by
    intro e; have ea : a= -b := by linarith
    have ee : v a=v b := by rw [ea]; exact padicValRat.neg _
    omega
  exact ⟨hne,padicValRat.add_eq_of_lt hne ha hb h⟩

theorem val_ratio {u : ℚ} (hu : v u<0) : P u≠0 ∧ Q u≠0 ∧ v (X u)= -1 := by
  have hn : u≠0 := by intro e; simp [e,v] at hu
  have n3 : v 3=1 := padicValRat.self (by decide : 1<3)
  have n2 : v 2=0 := by
    change padicValRat 3 ((2:ℕ):ℚ)=0
    rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd (by decide : ¬3∣2)]; rfl
  have n6 : v 6=1 := by rw [show (6:ℚ)=3*2 by norm_num,vmul (by norm_num) (by norm_num),n3,n2]; norm_num
  have n1 : v (-1)=0 := by simp [v]
  have a : v (6*u^2)=1+2*v u := by rw [vmul (by norm_num : (6:ℚ)≠0) (pow_ne_zero _ hn),n6,vpow]; norm_num
  have b : v (-u^4)=4*v u := by simp [v]
  have c : v (3*u^4)=1+4*v u := by rw [vmul (by norm_num : (3:ℚ)≠0) (pow_ne_zero _ hn),n3,vpow]; norm_num
  have na : 6*u^2≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hn)
  have nc : 3*u^4≠0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hn)
  obtain ⟨s,es⟩ := leading na (by norm_num : (3:ℚ)≠0) (by rw [a,n3]; omega)
  obtain ⟨q,eq⟩ := leading (neg_ne_zero.mpr (pow_ne_zero 4 hn)) s (by rw [b,es,a]; omega)
  obtain ⟨s',es'⟩ := leading na (by norm_num : (-1:ℚ)≠0) (by rw [a,n1]; omega)
  obtain ⟨r,er⟩ := leading nc s' (by rw [c,es',a]; omega)
  have ep : P u= -u^4+(6*u^2+3) := by dsimp [P]; ring
  have er' : Q u=3*u^4+(6*u^2+ -1) := by dsimp [Q]; ring
  rw [←ep] at q eq; rw [←er'] at r er
  refine ⟨q,r,?_⟩
  rw [X,vdiv q r,eq,er,b,c]; ring

def quartic (k x w : ℚ) : Prop := (1+k^2)*w^2=1+k^2*x^4
def multiplier (u : ℚ) := W u / (Q u)^2
def step (k : ℚ) (p : ℚ×ℚ) : ℚ×ℚ :=
  (p.1*X (k*p.1^2),p.2*multiplier (k*p.1^2))

theorem interpolation (u : ℚ) (h : Q u≠0) : quartic u (X u) (multiplier u) := by
  unfold quartic X multiplier; field_simp [h]; dsimp [P,Q,W]; ring

theorem step_valid {k x w : ℚ} (h : quartic k x w) (hq : Q (k*x^2)≠0) :
    quartic k (step k (x,w)).1 (step k (x,w)).2 := by
  have g := interpolation _ hq
  unfold quartic at h g ⊢; dsimp only [step,Prod.fst,Prod.snd]
  calc
    _ = (1+(k*x^2)^2)*(multiplier (k*x^2))^2 := by
      linear_combination (multiplier (k*x^2))^2*h
    _ = _ := by rw [g]; ring

def orbit (k : ℚ) : ℕ → ℚ×ℚ
  | 0 => (1,1)
  | n+1 => step k (orbit k n)

theorem orbit_valid {k : ℚ} (h : v k<0) (n : ℕ) :
    (orbit k n).1≠0 ∧ v (orbit k n).1= -(n:ℤ) ∧ quartic k (orbit k n).1 (orbit k n).2 := by
  have hk : k≠0 := by intro e; simp [e,v] at h
  induction n with
  | zero => simp [orbit,v,quartic]
  | succ n ih =>
    obtain ⟨hx,he,hcurve⟩ := ih
    have hm : v (k*(orbit k n).1^2)<0 := by
      rw [vmul hk (pow_ne_zero _ hx),vpow]; change v k+2*v (orbit k n).1<0
      rw [he]; omega
    obtain ⟨hp,hq,hr⟩ := val_ratio hm
    have hX : X (k*(orbit k n).1^2)≠0 := div_ne_zero hp hq
    refine ⟨mul_ne_zero hx hX,?_,step_valid hcurve hq⟩
    dsimp only [orbit,step]
    rw [vmul hx hX,he,hr]; push_cast; ring

theorem infinitely_many_on_slope {k : ℚ} (h : padicValRat 3 k<0) :
    Set.Infinite {x : ℚ | ∃ z : ℚ, onSurface z x (k*x)} := by
  let f (n : ℕ) := (orbit k n).1
  have inj : Function.Injective f := by
    intro n m eq
    have e := congrArg v eq
    change v (orbit k n).1=v (orbit k m).1 at e
    rw [(orbit_valid h n).2.1,(orbit_valid h m).2.1] at e
    omega
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨n,rfl⟩
  obtain ⟨hx,_,hcurve⟩ := orbit_valid h n
  refine ⟨(orbit k n).2/(orbit k n).1,?_⟩
  unfold quartic at hcurve; unfold onSurface; dsimp only [f]
  field_simp [hx]
  linear_combination -hcurve

#print axioms val_ratio
#print axioms orbit_valid
#print axioms infinitely_many_on_slope
end RamsdenSlope
