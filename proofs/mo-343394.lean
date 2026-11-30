import OMAStatements.S_mo_343394
import Mathlib

/-!
# Failure of a nearest nonsemisimple perturbation

In the original basis, I and diag(0,1) generate the diagonal algebra of real
two-by-two matrices. Replace I by I+t·E₀₁. For every nonzero real t the
generated algebra is exactly the upper triangular algebra. Its nonzero
strictly upper triangular element lies in its Jacobson radical.
The trace Gram determinant of the two displayed generators remains one.

Every norm on the tuple space admits arbitrarily small such perturbations.
The unperturbed tuple is semisimple, so no admissible perturbation attains
the infimum. This answers the minimization question under the source's
explicit allowance for noncommuting perturbed matrices.

Original question by Eric, https://mathoverflow.net/questions/343394.
Counterexample and Lean formalization by Venkat-RJ using Codex.
-/

namespace MatrixInstability

open OMA.S_mo_343394
open scoped Matrix

def D : Mat 2 := !![0, 0; 0, 1]
def N : Mat 2 := !![0, 1; 0, 0]
def A : Tuple 2 := ![1,D]
def direction : Tuple 2 := ![N,0]

private theorem gen_mem {n} (B : Tuple n) (i : Fin n) : B i ∈ generated B :=
  Algebra.subset_adjoin (Set.mem_range_self i)

theorem base_commutes (i j : Fin 2) : Commute (A i) (A j) := by
  fin_cases i <;> fin_cases j <;> simp [A,Commute.refl]

private abbrev diagHom := Matrix.diagonalAlgHom (n:=Fin 2) (α:=ℝ) ℝ

theorem base_is_diagonal : generated A = diagHom.range := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact diagHom.range.one_mem
    · exact ⟨![0,1],by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A,D,Matrix.diagonal]⟩
  · rintro _ ⟨a,rfl⟩
    have hD : D ∈ generated A := gen_mem A 1
    have hs := (generated A).add_mem ((generated A).smul_mem (generated A).one_mem (a 0))
      ((generated A).smul_mem hD (a 1-a 0))
    convert hs using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal,D]

theorem base_semisimple : IsSemisimpleRing (generated A) := by
  rw [base_is_diagonal]
  let e := AlgEquiv.ofInjective diagHom Matrix.diagonal_injective
  exact e.toRingEquiv.isSemisimpleRing_iff.mp inferInstance

private theorem upper (t : ℝ) (Y : generated (A + t • direction)) :
    (Y.val : Mat 2) 1 0 = 0 := by
  let T := Matrix.blockTriangularSubalgebra ℝ ℝ (id : Fin 2 → Fin 2)
  have hle : generated (A + t • direction) ≤ T := by
    apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    intro j l h
    fin_cases i <;> fin_cases j <;> fin_cases l <;>
      norm_num [id,A,direction,D,N,Matrix.one_apply] at *
  exact (hle Y.property) (show (0:Fin 2) < 1 by decide)

/-- The original generators are independent even as real matrices. -/
theorem independent_generators : LinearIndependent ℝ A := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_two] at hc
  have h₀ := congrArg (fun M : Mat 2 => M 0 0) hc
  have h₁ := congrArg (fun M : Mat 2 => M 1 1) hc
  simp [A,D] at h₀ h₁
  fin_cases i
  · exact h₀
  · change c 1 = 0
    linarith

/-- The linear span already contains the full unperturbed algebra. -/
theorem basis_spans_algebra : (generated A).toSubmodule = Submodule.span ℝ (Set.range A) := by
  apply le_antisymm
  · intro Y hY
    change Y ∈ generated A at hY
    rw [base_is_diagonal] at hY
    obtain ⟨a,rfl⟩ := hY
    let S := Submodule.span ℝ (Set.range A)
    have h₀ : (1 : Mat 2) ∈ S := Submodule.subset_span (Set.mem_range_self (f:=A) 0)
    have h₁ : D ∈ S := Submodule.subset_span (Set.mem_range_self (f:=A) 1)
    have hs := S.add_mem (S.smul_mem (a 0) h₀) (S.smul_mem (a 1-a 0) h₁)
    convert hs using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal,D]
  · exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact gen_mem A i)

/-- The trace Gram determinant stays equal to one, including after perturbation. -/
theorem trace_determinant (t : ℝ) :
    Matrix.det (Matrix.of fun i j : Fin 2 =>
      Matrix.trace ((A+t • direction) i * (A+t • direction) j)) = 1 := by
  norm_num [Matrix.det_fin_two,Matrix.trace_fin_two,A,D,direction,N,
    Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,Matrix.one_apply]

/-- Each nonzero perturbation generates exactly the upper triangular matrices. -/
theorem perturbed_is_upper (t : ℝ) (ht : t ≠ 0) :
    generated (A+t • direction) = Matrix.blockTriangularSubalgebra ℝ ℝ (id : Fin 2 → Fin 2) := by
  let S := generated (A+t • direction)
  apply le_antisymm
  · intro Y hY i j hij
    have hy := upper t ⟨Y,hY⟩
    fin_cases i <;> fin_cases j <;> norm_num [id] at *
    exact hy
  · intro Y hY
    have hy := hY (show (0:Fin 2) < 1 by decide)
    have hD : D ∈ S := by simpa [S,A,direction] using (gen_mem (A+t • direction) 1)
    have htN : t • N ∈ S := by
      simpa [A,direction] using S.sub_mem (gen_mem (A+t • direction) 0) S.one_mem
    have hN : N ∈ S := by simpa [smul_smul,ht] using S.smul_mem htN t⁻¹
    have hs := S.add_mem (S.add_mem (S.smul_mem S.one_mem (Y 0 0))
      (S.smul_mem hD (Y 1 1-Y 0 0))) (S.smul_mem hN (Y 0 1))
    convert hs using 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D,N,hy]

theorem perturbed_not_semisimple (t : ℝ) (ht : t≠0) :
    admissible A (t • direction) := by
  let S := generated (A+t • direction)
  have hm : t • N ∈ S := by
    have hz := S.sub_mem (gen_mem (A+t • direction) 0) S.one_mem
    simpa [A,direction] using hz
  let x : S := ⟨t • N,hm⟩
  have annihilates (y : S) : x*y*x = 0 := by
    have hy := upper t y
    apply Subtype.ext
    change (t • N) * (y.val : Mat 2) * (t • N) = 0
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N,Matrix.mul_apply,Matrix.vecMul,dotProduct,Fin.sum_univ_two,hy]
  have radical : x ∈ Ring.jacobson S := by
    rw [← Ideal.jacobson_bot,Ideal.mem_jacobson_iff]
    intro y
    refine ⟨1-y*x,?_⟩
    change (1-y*x)*y*x + (1-y*x) - 1 = 0
    have hnil : y*x*y*x = 0 := by
      calc y*x*y*x = y*(x*y*x) := by simp only [mul_assoc]
           _ = 0 := by rw [annihilates,mul_zero]
    rw [sub_mul,sub_mul,one_mul,hnil]
    abel
  intro semisimple
  let : IsSemisimpleRing S := semisimple
  rw [IsSemisimpleRing.jacobson_eq_bot] at radical
  have hx : x = 0 := radical
  have he := congrArg (fun a : S => (a.val : Mat 2) 0 1) hx
  exact ht (by simpa [x,N] using he)

theorem no_minimum (p : Seminorm ℝ (Tuple 2)) (sep : ∀ v, p v = 0 → v = 0) :
    ¬ ∃ E, admissible A E ∧ ∀ F, admissible A F → p E ≤ p F := by
  rintro ⟨E,hE,least⟩
  have hpos : 0 < p E := by
    apply lt_of_le_of_ne (apply_nonneg p E)
    rintro hz
    have hzero := sep E hz.symm
    subst E
    apply hE
    rw [add_zero]
    exact base_semisimple
  let t := p E / (2*(p direction+1))
  have hp := apply_nonneg p direction
  have ht : 0 < t := by dsimp [t]; positivity
  have hleast := least (t • direction) (perturbed_not_semisimple t ht.ne')
  rw [map_smul_eq_mul,Real.norm_eq_abs,abs_of_pos ht] at hleast
  have hid : t * (2*(p direction+1)) = p E := by
    dsimp [t]
    apply div_mul_cancel₀
    positivity
  nlinarith

end MatrixInstability

open scoped Matrix.Norms.Elementwise

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_343394.main) := by
  intro claim
  let p := normSeminorm ℝ (OMA.S_mo_343394.Tuple 2)
  have sep : ∀ E, p E = 0 → E = 0 := fun _ h => norm_eq_zero.mp h
  apply MatrixInstability.no_minimum p sep
  exact claim 2 MatrixInstability.A MatrixInstability.base_commutes MatrixInstability.base_semisimple
    p sep ⟨_,MatrixInstability.perturbed_not_semisimple 1 one_ne_zero⟩
