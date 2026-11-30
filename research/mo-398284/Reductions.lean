import Mathlib

namespace QuaternionReduction

abbrev M (K : Type*) := Matrix (Fin 2) (Fin 2) K

/-- The quaternion generator i in a split basis where its eigenvalues are ±r. -/
def first {K : Type*} [Ring K] (r : K) : M K := Matrix.diagonal ![r,-r]

/-- The generator j of the same quaternion algebra, with j² = -11. -/
def ramified {K : Type*} [Field K] : M K := !![0,-11;1,0]

/-- Voight's generator (2-i-ij)/4 of the other unit group, in the same basis. -/
def second {K : Type*} [Ring K] [Div K] (r : K) : M K :=
  !![(2-r)/4,11*r/4;r/4,(2+r)/4]

theorem offDiagonal {K : Type*} [Field K] (r : K) (m : ℕ) :
    ∀ i j : Fin 2, i ≠ j → (first r ^ m) i j = 0 := by
  intro i j h
  rw [first,Matrix.diagonal_pow]
  exact Matrix.diagonal_apply_ne _ h

private theorem quartic {K : Type*} [Field K] {r : K} (hr : r^2 = -1) :
    first r ^ 2 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [first,Matrix.diagonal_pow,hr]

theorem quaternion_relations {K : Type*} [Field K] {r : K} (hr : r^2=-1) :
    first r ^ 2 = -1 ∧ (ramified : M K)^2 = -11 ∧
    first r * ramified = -(ramified * first r) := by
  refine ⟨quartic hr,?_,?_⟩
  all_goals ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [first,ramified,Matrix.mul_apply,Fin.sum_univ_two,pow_two,Matrix.of_apply,
      Matrix.ofNat_apply,Matrix.one_apply,Matrix.vecMul,dotProduct] <;> ring

theorem second_formula {K : Type*} [Field K] {r : K} (h₂ : (2:K)≠0) :
    (4 : K) • second r = (2 : M K) - first r - first r * ramified := by
  have hfour : (4 : K) ≠ 0 := by simpa [show (4:K)=2*2 by ring] using mul_ne_zero h₂ h₂
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [first,second,ramified,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.ofNat_apply,Matrix.smul_apply,smul_eq_mul] <;> field_simp [hfour]

private theorem sextic {K : Type*} [Field K] {r : K} (hr : r^2=-1) (h₂ : (2:K)≠0) :
    second r ^ 2 = second r - 1 := by
  have hfour : (4 : K) ≠ 0 := by simpa [show (4:K)=2*2 by ring] using mul_ne_zero h₂ h₂
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [second,pow_two,Matrix.mul_apply,Fin.sum_univ_two] <;>
    field_simp [hfour] <;> ring_nf <;> simp [hr] <;> ring

theorem image_sizes {p : ℕ} [Fact p.Prime] (hp : 11 < p) {r : ZMod p} (hr : r^2=-1) :
    orderOf (first r) = 4 ∧ orderOf (second r) = 6 := by
  have nonzero (m : ℕ) (hm : 0 < m) (hlt : m < p) : (m : ZMod p) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hm hlt
  have h₂ : (2 : ZMod p) ≠ 0 := nonzero 2 (by decide) (by omega)
  have h₃ : (3 : ZMod p) ≠ 0 := nonzero 3 (by decide) (by omega)
  have hneg : (-1 : M (ZMod p)) ≠ 1 := by
    intro h
    have h' := congrArg (fun X : M (ZMod p) => X 0 0) h
    simp at h'
    apply h₂
    linear_combination -h'
  have hA := quartic hr
  have hB := sextic hr h₂
  have hB3 : second r ^ 3 = -1 := by
    calc
      second r^3 = (second r-1)*second r := by rw [←hB]; noncomm_ring
      _ = -1 := by rw [sub_mul,one_mul,←sq,hB]; abel
  constructor
  · apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
    · rw [show 4=2*2 by rfl,pow_mul,hA]; norm_num
    · intro q hq hd
      have : q=2 := by
        have := Nat.le_of_dvd (by decide : 0<4) hd
        interval_cases q <;> norm_num at *
      subst q
      exact hA ▸ hneg
  · apply orderOf_eq_of_pow_and_pow_div_prime (by decide)
    · rw [show 6=3*2 by rfl,pow_mul,hB3]; norm_num
    · intro q hq hd
      have : q=2 ∨ q=3 := by
        have := Nat.le_of_dvd (by decide : 0<6) hd
        interval_cases q <;> norm_num at *
      rcases this with rfl | rfl
      · exact hB3 ▸ hneg
      · change second r ^ 2 ≠ 1
        intro heq
        have hsum : second r = 1+1 := sub_eq_iff_eq_add.mp (hB.symm.trans heq)
        have bad := congrArg (fun X : M (ZMod p) => X 0 0) (hsum ▸ heq : ((1+1 : M (ZMod p)))^2=1)
        norm_num [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,Matrix.ofNat_apply,pow_two] at bad
        exact h₃ (by linear_combination bad)

/-- At arbitrarily large primes both reductions have different sizes, and
every matrix in the first reduction is diagonal in the displayed basis. -/
theorem arbitrarily_large (N : ℕ) : ∃ (p : ℕ) (hp : p.Prime), letI : Fact p.Prime := ⟨hp⟩
    N<p ∧ 11<p ∧ ∃ r : ZMod p, r^2=-1 ∧ orderOf (first r)=4 ∧ orderOf (second r)=6 ∧
    (∀ m : ℕ, ∀ i j : Fin 2, i≠j → (first r ^ m) i j=0) := by
  obtain ⟨p,hp,hlt,hmod⟩ := Nat.exists_prime_gt_modEq_one (k:=4) (max N 11) (by decide)
  have : Fact p.Prime := ⟨hp⟩
  have hrem : p%4=1 := hmod
  obtain ⟨r,hr⟩ := (ZMod.exists_sq_eq_neg_one_iff (p:=p)).mpr (by omega)
  have sqr : r^2 = -1 := (pow_two r).trans hr.symm
  obtain ⟨a,b⟩ := image_sizes (by omega : 11<p) sqr
  exact ⟨p,hp,by omega,by omega,r,sqr,a,b,offDiagonal r⟩


abbrev B (K : Type*) [Ring K] := QuaternionAlgebra K (-1) 0 (-11)

/-- The full split-algebra isomorphism at a prime admitting a square root of -1. -/
def coordinates {K : Type*} [Field K] (r : K) (x : B K) : M K :=
  !![x.re + r*x.imI, -11*(x.imJ+r*x.imK);x.imJ-r*x.imK,x.re-r*x.imI]

def splitEquiv {K : Type*} [Field K] (r : K) (hr : r^2=-1)
    (h₂ : (2:K)≠0) (h₁₁ : (11:K)≠0) : B K ≃ₐ[K] M K where
  toFun := coordinates r
  invFun T := ⟨(T 0 0+T 1 1)/2,(T 0 0-T 1 1)/(2*r),
    (T 1 0-T 0 1/11)/2,-(T 0 1/11+T 1 0)/(2*r)⟩
  left_inv x := by
    have hn : r ≠ 0 := fun h => by simp [h] at hr
    ext <;> simp [coordinates] <;> field_simp [h₂,h₁₁,hn] <;> ring
  right_inv T := by
    have hn : r ≠ 0 := fun h => by simp [h] at hr
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coordinates] <;> field_simp [h₂,h₁₁,hn] <;> ring
  map_add' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coordinates] <;> ring
  map_mul' x y := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [coordinates,Matrix.mul_apply,Fin.sum_univ_two,
        QuaternionAlgebra.re_mul,QuaternionAlgebra.imI_mul,QuaternionAlgebra.imJ_mul,
        QuaternionAlgebra.imK_mul] <;> ring_nf <;> simp [hr] <;> ring
  commutes' k := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coordinates,Algebra.algebraMap_eq_smul_one]

theorem basis_images {K : Type*} [Field K] (r : K) (hr : r^2=-1) (h₂ : (2:K)≠0)
    (h₁₁ : (11:K)≠0) :
    splitEquiv r hr h₂ h₁₁ (⟨0,1,0,0⟩ : B K) = first r ∧
    splitEquiv r hr h₂ h₁₁ (⟨1/2,-1/4,0,-1/4⟩ : B K) = second r := by
  have h₄ : (4 : K) ≠ 0 := by simpa [show (4:K)=2*2 by ring] using mul_ne_zero h₂ h₂
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [splitEquiv,coordinates,first,second] <;> field_simp [h₂,h₄] <;> ring

end QuaternionReduction

#print axioms QuaternionReduction.quaternion_relations
#print axioms QuaternionReduction.second_formula
#print axioms QuaternionReduction.arbitrarily_large

#print axioms QuaternionReduction.splitEquiv
#print axioms QuaternionReduction.basis_images
