import OMAStatements.S_mo_132400
import Mathlib

/-!
# Lifting a split simple residual spectrum

Source: https://mathoverflow.net/questions/132400
Credit: @Venkat-RJ

Hensel's lemma lifts the distinct roots of the characteristic polynomial. At a lifted
root, an adjugate column yields an eigenvector whose reduction can be read explicitly.
The resulting eigenbasis has unit determinant. The final theorem applies this construction
to the triangular residual matrix proposed in the original question.

The positive theorem was proved by Mathematics Stack Exchange user18119, January 4, 2013:
https://math.stackexchange.com/a/270572. The additional two-adic family shows that
triangularizability cannot be detected by a fixed finite precision even at the identity.

Background on simple-root lifting: https://stacks.math.columbia.edu/tag/04GE
-/

namespace HenselMatrices

open Polynomial Matrix IsLocalRing
open scoped BigOperators

variable {R : Type*} [CommRing R] [HenselianLocalRing R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem lift_roots (M : Matrix ι ι R) (d : ι → ResidueField R) (hd : Function.Injective d)
    (hM : (M.map (residue R)).charpoly = ∏ i, (X - C (d i))) :
    ∃ t : ι → R, ∀ i, M.charpoly.IsRoot (t i) ∧ residue R (t i) = d i := by
  classical
  let f := M.charpoly
  have split : f.map (residue R) = ∏ i, (X - C (d i)) := by
    simpa only [Matrix.charpoly_map] using hM
  have hroot (i : ι) : (f.map (residue R)).eval (d i) = 0 := by
    rw [split, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp
  have hder (i : ι) : (f.map (residue R)).derivative.eval (d i) ≠ 0 := by
    rw [split, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [derivative_mul,derivative_sub,derivative_X,derivative_C,sub_zero,one_mul,
      eval_add,eval_mul,eval_sub,eval_X,eval_C,sub_self,zero_mul,add_zero,eval_prod]
    exact Finset.prod_ne_zero_iff.mpr (fun j hj => sub_ne_zero.mpr (fun eq => (Finset.mem_erase.mp hj).1 (hd eq).symm))
  have hensel := ((HenselianLocalRing.TFAE R).out 0 2).mp (inferInstance : HenselianLocalRing R)
  choose t ht using fun i => hensel (residue R) Ideal.Quotient.mk_surjective f M.charpoly_monic (d i)
    ((eval_map _ _).symm.trans (hroot i)) (by simpa only [derivative_map,eval_map] using hder i)
  exact ⟨t,ht⟩

theorem diagonal_reduction (M : Matrix ι ι R) (d : ι → ResidueField R) (hd : Function.Injective d)
    (hM : M.map (residue R) = diagonal d) :
    ∃ (P : Matrix ι ι R) (t : ι → R), IsUnit P ∧ M * P = P * diagonal t := by
  classical
  obtain ⟨t,ht⟩ := lift_roots M d hd (by rw [hM,charpoly_diagonal])
  let A (i : ι) := scalar ι (t i) - M
  let P : Matrix ι ι R := fun i j => (A j).adjugate i j
  let D (i : ι) := ∏ j ∈ Finset.univ.erase i, (d i - d j)
  have hA (i : ι) : (residue R).mapMatrix (A i) = diagonal (fun j => d i - d j) := by
    change (residue R).mapMatrix (scalar ι (t i) - M) = _
    rw [map_sub]
    change (scalar ι (t i)).map (residue R) - M.map (residue R) = _
    rw [hM]
    ext j k
    by_cases e : j=k <;> simp [scalar_apply,e,(ht i).2]
  have hP : P.map (residue R) = diagonal D := by
    ext i j
    change (residue R).mapMatrix (A j).adjugate i j = _
    rw [RingHom.map_adjugate,hA,adjugate_diagonal]
    by_cases e : i=j
    · subst j; simp [D]
    · simp [e]
  have unit : IsUnit P := by
    apply (isUnit_iff_isUnit_det P).mpr
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [RingHom.map_det]
    change (P.map (residue R)).det ≠ 0
    rw [hP,det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact Finset.prod_ne_zero_iff.mpr (fun j hj => sub_ne_zero.mpr (fun eq => (Finset.mem_erase.mp hj).1 (hd eq).symm))
  refine ⟨P,t,unit,?_⟩
  ext i j
  have hz : (A j).det = 0 := (M.eval_charpoly (t j)).symm.trans (ht j).1
  have ha := (A j).mul_adjugate
  rw [hz,zero_smul] at ha
  change (scalar ι (t j) - M) * (A j).adjugate = 0 at ha
  rw [sub_mul,sub_eq_zero] at ha
  have entry := congrArg (fun B : Matrix ι ι R => B i j) ha
  rw [Matrix.mul_diagonal]
  change (M * (A j).adjugate) i j = (A j).adjugate i j * t j
  rw [← entry]
  simp [scalar_apply,diagonal_mul,mul_comm]

end HenselMatrices

namespace HenselMatrices

open Polynomial Matrix IsLocalRing
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem field_diagonalization {K : Type*} [Field K] (A : Matrix ι ι K)
    (d : ι → K) (hd : Function.Injective d)
    (hsplit : A.charpoly = ∏ i, (X - C (d i))) :
    ∃ U : Matrix ι ι K, IsUnit U ∧ A * U = U * diagonal d := by
  classical
  have eigen (i : ι) : Module.End.HasEigenvalue A.toLin' (d i) := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin',hsplit,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp [IsRoot]
  choose v hv using fun i => (eigen i).exists_hasEigenvector
  let U : Matrix ι ι K := fun i j => v j i
  have hu : IsUnit U := linearIndependent_cols_iff_isUnit.mp
    (Module.End.eigenvectors_linearIndependent' A.toLin' d hd v hv)
  refine ⟨U,hu,?_⟩
  ext i j
  rw [mul_diagonal]
  have eq := congrFun (hv j).apply_eq_smul i
  change (A *ᵥ v j) i = d j * v j i at eq
  exact eq.trans (mul_comm _ _)

theorem split_reduction {R : Type*} [CommRing R] [HenselianLocalRing R] (M : Matrix ι ι R)
    (d : ι → ResidueField R) (hd : Function.Injective d)
    (hsplit : (M.map (residue R)).charpoly = ∏ i, (X - C (d i))) :
    ∃ (P : Matrix ι ι R) (t : ι → R), IsUnit P ∧ M * P = P * diagonal t := by
  classical
  obtain ⟨U,hU,e⟩ := field_diagonalization _ _ hd hsplit
  choose lifts hp using fun i j => (Ideal.Quotient.mk_surjective (I := maximalIdeal R) (U i j))
  let p : Matrix ι ι R := of lifts
  let Φ : Matrix ι ι R →+* Matrix ι ι (ResidueField R) := (residue R).mapMatrix
  have hmap : Φ p = U := by ext i j; exact hp i j
  have hpunit : IsUnit p := by
    apply (isUnit_iff_isUnit_det p).mpr
    apply (residue_ne_zero_iff_isUnit _).mp
    rw [RingHom.map_det]
    change (Φ p).det ≠ 0
    rw [hmap]
    exact (isUnit_iff_isUnit_det U).mp hU |>.ne_zero
  obtain ⟨u,ru⟩ := hpunit
  let N : Matrix ι ι R := (↑(u⁻¹) : Matrix ι ι R) * M * (↑u : Matrix ι ι R)
  have hN : N.map (residue R) = diagonal d := by
    change Φ ((↑(u⁻¹) : Matrix ι ι R) * M * (↑u : Matrix ι ι R)) = _
    have hUmap : Φ (↑u : Matrix ι ι R) = U := ru ▸ hmap
    have hcancel : Φ (↑(u⁻¹) : Matrix ι ι R) * U = 1 := by rw [← hUmap,← map_mul]; simp
    rw [map_mul,map_mul,Matrix.mul_assoc,hUmap]
    change Φ (↑(u⁻¹) : Matrix ι ι R) * (M.map (residue R) * U) = _
    rw [e,← Matrix.mul_assoc,hcancel,one_mul]
  obtain ⟨Q,t,hQ,hQt⟩ := diagonal_reduction N d hd hN
  refine ⟨(↑u : Matrix ι ι R) * Q,t,u.isUnit.mul hQ,?_⟩
  have recov : (↑u : Matrix ι ι R) * N = M * (↑u : Matrix ι ι R) := by simp [N,← Matrix.mul_assoc]
  rw [← Matrix.mul_assoc,← recov,Matrix.mul_assoc,hQt,← Matrix.mul_assoc]

theorem complete_split_reduction {R : Type*} [CommRing R] [IsLocalRing R]
    [IsAdicComplete (maximalIdeal R) R] (M : Matrix ι ι R) (d : ι → ResidueField R)
    (hd : Function.Injective d)
    (hsplit : (M.map (residue R)).charpoly = ∏ i, (X - C (d i))) :
    ∃ (P : Matrix ι ι R) (t : ι → R), IsUnit P ∧ M * P = P * diagonal t := by
  let : HenselianLocalRing R := {
    is_henselian := fun f hf a ha hu => HenselianRing.is_henselian (I := maximalIdeal R)
      f hf a ha (hu.map (residue R))
  }
  exact split_reduction M d hd hsplit

end HenselMatrices

namespace HenselMatrices

open Matrix Polynomial
open scoped BigOperators

private instance : Fact (Nat.Prime 2) := ⟨by decide⟩

noncomputable def bad : Matrix (Fin 2) (Fin 2) ℤ_[2] := !![1,2;4,1]

theorem eight_not_square (x : ℤ_[2]) : x^2 ≠ 8 := by
  intro h
  have no : ∀ y : ZMod 16, y^2 ≠ 8 := by decide
  have e := congrArg (PadicInt.toZModPow (p:=2) 4) h
  rw [map_pow,show (8 : ℤ_[2]) = ((8 : ℕ) : ℤ_[2]) from rfl,map_natCast] at e
  exact no _ e

theorem bad_eval (x : ℤ_[2]) : bad.charpoly.eval x = (x - 1)^2 - 8 := by
  rw [charpoly_fin_two]
  simp [bad, Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]
  ring

theorem bad_no_root (x : ℤ_[2]) : ¬bad.charpoly.IsRoot x := by
  change bad.charpoly.eval x ≠ 0
  rw [bad_eval]
  exact sub_ne_zero.mpr (eight_not_square _)

theorem bad_no_upper (P : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ) :
    ¬((P.val⁻¹ : Matrix (Fin 2) (Fin 2) ℤ_[2]) * bad * P.val).IsUpperTriangular := by
  let T : Matrix (Fin 2) (Fin 2) ℤ_[2] := (P.val⁻¹ : Matrix (Fin 2) (Fin 2) ℤ_[2]) * bad * P.val
  intro h
  have eq : T.charpoly = bad.charpoly := Matrix.charpoly_units_conj' P bad
  apply bad_no_root (T 0 0)
  change T.IsUpperTriangular at h
  rw [← eq, T.charpoly_of_isUpperTriangular h, Fin.prod_univ_two]
  simp [IsRoot]

theorem bad_reduces_to_identity : bad.map (PadicInt.toZMod (p:=2)) = 1 := by
  ext i j
  have h2 : PadicInt.toZMod (2 : ℤ_[2]) = 0 := by
    change PadicInt.toZMod (2 : ℕ) = 0
    rw [map_natCast]
    decide
  have h4 : PadicInt.toZMod (4 : ℤ_[2]) = 0 := by
    change PadicInt.toZMod (4 : ℕ) = 0
    rw [map_natCast]
    decide
  fin_cases i <;> fin_cases j <;> simp [bad,h2,h4]

theorem bad_height_one (I : Ideal ℤ_[2]) [I.IsPrime] (hI : I.height = 1) :
    bad.map (Ideal.Quotient.mk I) = 1 := by
  have hmax : I = IsLocalRing.maximalIdeal ℤ_[2] :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_of_isPrime_of_ne_bot I (Ideal.ne_bot_of_height_eq_one hI))
  subst I
  have h2 : (2 : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span (by simp)
  have h4 : (4 : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := by
    convert (IsLocalRing.maximalIdeal ℤ_[2]).mul_mem_left 2 h2 using 1; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bad,Ideal.Quotient.eq_zero_iff_mem.mpr h2,
    Ideal.Quotient.eq_zero_iff_mem.mpr h4]

theorem bad_isUnit : IsUnit bad := by
  apply (isUnit_iff_isUnit_det bad).mpr
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  have det : bad.det = (-7 : ℤ_[2]) := by norm_num [bad,Matrix.det_fin_two]
  rw [det]
  intro e
  have inker : (-7 : ℤ_[2]) ∈ IsLocalRing.maximalIdeal ℤ_[2] := Ideal.Quotient.eq_zero_iff_mem.mp e
  rw [← PadicInt.ker_toZMod, RingHom.mem_ker,map_neg] at inker
  change -PadicInt.toZMod ((7 : ℕ) : ℤ_[2]) = 0 at inker
  rw [map_natCast] at inker
  exact (by decide : -(7 : ZMod 2) ≠ 0) inker

end HenselMatrices

namespace HenselMatrices

open Matrix IsLocalRing



noncomputable def perturbed (k : ℕ) : Matrix (Fin 2) (Fin 2) ℤ_[2] :=
  1 + (2 : ℤ_[2])^(k+1) • bad

theorem perturbed_no_upper (k : ℕ) (P : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ) :
    ¬(P.val⁻¹ * perturbed k * P.val).IsUpperTriangular := by
  intro ht
  have hcon : P.val⁻¹ * perturbed k * P.val =
      1 + (2 : ℤ_[2])^(k+1) • (P.val⁻¹ * bad * P.val) := by
    simp [perturbed,mul_add,add_mul]
  rw [hcon] at ht
  apply bad_no_upper P
  intro i j h
  have eq := ht h
  have ne : i ≠ j := ne_of_gt h
  simpa [Matrix.one_apply,ne,pow_ne_zero _ (by norm_num : (2 : ℤ_[2]) ≠ 0)] using eq

theorem perturbed_reduces (k : ℕ) :
    (perturbed k).map (PadicInt.toZModPow (p:=2) (k+1)) = 1 := by
  let φ := PadicInt.toZModPow (p:=2) (k+1)
  have hzero : φ ((2 : ℤ_[2]) ^ (k+1)) = 0 := by
    apply RingHom.mem_ker.mp
    rw [PadicInt.ker_toZModPow]
    exact Ideal.subset_span (by simp)
  change φ.mapMatrix (1 + (2 : ℤ_[2])^(k+1) • bad) = 1
  rw [map_add,map_one]
  ext i j
  simp [map_mul,hzero]

theorem perturbed_residue (k : ℕ) :
    (perturbed k).map (residue ℤ_[2]) = 1 := by
  have hz : residue ℤ_[2] (2 : ℤ_[2]) = 0 := by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [PadicInt.maximalIdeal_eq_span_p]
    exact Ideal.subset_span (by simp)
  change (residue ℤ_[2]).mapMatrix (1 + (2 : ℤ_[2])^(k+1) • bad) = 1
  rw [map_add,map_one]
  ext i j
  simp [map_mul,hz]

theorem perturbed_unit (k : ℕ) : IsUnit (perturbed k) := by
  apply (isUnit_iff_isUnit_det _).mpr
  apply (residue_ne_zero_iff_isUnit _).mp
  rw [RingHom.map_det]
  change ((perturbed k).map (residue ℤ_[2])).det ≠ 0
  rw [perturbed_residue,det_one]
  exact one_ne_zero

theorem arbitrary_precision (k : ℕ) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℤ_[2], IsUnit M ∧
      M.map (PadicInt.toZModPow (p:=2) (k+1)) = 1 ∧
      (∀ (I : Ideal ℤ_[2]) [I.IsPrime], I.height = 1 → M.map (Ideal.Quotient.mk I) = 1) ∧
      ∀ P : (Matrix (Fin 2) (Fin 2) ℤ_[2])ˣ, ¬(P.val⁻¹ * M * P.val).IsUpperTriangular := by
  refine ⟨perturbed k,perturbed_unit k,perturbed_reduces k,?_,perturbed_no_upper k⟩
  intro I _ hi
  have hI := IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_of_isPrime_of_ne_bot I (Ideal.ne_bot_of_height_eq_one hi))
  subst I
  exact perturbed_residue k

end HenselMatrices

theorem OMA.solution : type_of% @OMA.S_mo_132400.main := by
  intro R _ _ _ n M h
  obtain ⟨S,hT,hd⟩ := h
  let T := S.val⁻¹ * M.map (IsLocalRing.residue R) * S.val
  apply HenselMatrices.complete_split_reduction M (fun i => T i i) hd
  rw [← Matrix.charpoly_units_conj' S (M.map (IsLocalRing.residue R))]
  exact T.charpoly_of_isUpperTriangular hT
