import Mathlib

/-! # Conjugate-gradient and GMRES residual histories
Source: https://mathoverflow.net/questions/129277
Credit: @Venkat-RJ (Venkateshwar Reddy Jambula, with Codex assistance).

The source asks about Euclidean residual comparisons for CG and GMRES with the
same number of matrix-vector products on a symmetric positive-definite system.
Use exact arithmetic, a common starting residual and unrestarted GMRES. CG has
Galerkin orthogonality and GMRES minimizes the residual norm on each Krylov
space. The second clause uses A = diag(1,t²) and r = (t,1). It verifies both
one-step choices and attains the sharp condition bound, with a strict reversal
for the energy error. The classical methods are due to Hestenes and Stiefel
(1952) and Saad and Schultz (1986).
-/

namespace OMA.S_mo_129277
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Corrections are measured relative to the common starting iterate. -/
def krylov (A : E →ₗ[ℝ] E) (r : E) (k : ℕ) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range (fun j : Fin k => (A^j.val) r))

def CG (A : E →ₗ[ℝ] E) (r : E) (K : Submodule ℝ E) (x : E) : Prop :=
  x ∈ K ∧ ∀ y ∈ K, ⟪r-A x,y⟫ = 0

def GMRES (A : E →ₗ[ℝ] E) (r : E) (K : Submodule ℝ E) (x : E) : Prop :=
  x ∈ K ∧ ∀ y ∈ K, ‖r-A x‖ ≤ ‖r-A y‖


/-- For A = diag(1,t²), r = (t,1), this is the squared residual norm at the
one-step correction αr. -/
def residualSq (t α : ℝ) := (t-α*t)^2 + (1-α*t^2)^2

noncomputable def cgStep (t : ℝ) := (t^2+1)/(2*t^2)
noncomputable def gmStep (t : ℝ) := 2/(t^2+1)


noncomputable def energySq (t a : ℝ) := (t-a*t)^2 + (1-a*t^2)^2/t^2

/-- Compare actual equal-step iterates, and exhibit a two-eigenvalue system
which attains the condition-number bound at the first step. -/
theorem main :
    (∀ n (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) (hs : A.IsSymmetric)
      (m M : ℝ), 0 < m → m ≤ M → (∀ i, m ≤ hs.eigenvalues rfl i ∧ hs.eigenvalues rfl i ≤ M) →
      ∀ (r : EuclideanSpace ℝ (Fin n)) k,
        (∃ x, CG A r (krylov A r k) x) ∧ (∃ y, GMRES A r (krylov A r k) y) ∧
        (∀ xc xg, CG A r (krylov A r k) xc → GMRES A r (krylov A r k) xg →
          ‖r-A xg‖ ≤ ‖r-A xc‖ ∧ 2*Real.sqrt (m*M)*‖r-A xc‖ ≤ (m+M)*‖r-A xg‖ ∧
          ∀ sol, A sol = r → ⟪sol-xc,A (sol-xc)⟫ ≤ ⟪sol-xg,A (sol-xg)⟫)) ∧
    (∀ t : ℝ, 1 < t →
      ((t-cgStep t*t)*t + (1-cgStep t*t^2) = 0) ∧
      (∀ a, residualSq t (gmStep t) ≤ residualSq t a) ∧
      0 < residualSq t (gmStep t) ∧
      4*t^2*residualSq t (cgStep t) = (t^2+1)^2*residualSq t (gmStep t) ∧
      energySq t (cgStep t) < energySq t (gmStep t)) := by
  sorry

end OMA.S_mo_129277
