import Mathlib

/-! # CG and unrestarted GMRES residuals at the same Krylov step
Source: https://mathoverflow.net/questions/129277
Venkateshwar Reddy Jambula (@Venkat-RJ), with Codex assistance.
-/
namespace KrylovComparison
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Corrections are measured relative to the common starting iterate. -/
def krylov (A : E →ₗ[ℝ] E) (r : E) (k : ℕ) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range (fun j : Fin k => (A^j.val) r))

def CG (A : E →ₗ[ℝ] E) (r : E) (K : Submodule ℝ E) (x : E) : Prop :=
  x ∈ K ∧ ∀ y ∈ K, ⟪r-A x,y⟫ = 0

def GMRES (A : E →ₗ[ℝ] E) (r : E) (K : Submodule ℝ E) (x : E) : Prop :=
  x ∈ K ∧ ∀ y ∈ K, ‖r-A x‖ ≤ ‖r-A y‖

omit [FiniteDimensional ℝ E] in
private theorem coordinate_inner {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) (x y : E) :
    ⟪x,y⟫ = ∑ i, b.repr y i * b.repr x i := by
  rw [← b.repr.inner_map_map x y, PiLp.inner_apply]
  rfl

/-- This is the spectral form of the Kantorovich angle inequality. -/
theorem spectral_secant (A : E →ₗ[ℝ] E) (hs : A.IsSymmetric) (m M : ℝ)
    (bounds : ∀ i, m ≤ hs.eigenvalues rfl i ∧ hs.eigenvalues rfl i ≤ M) (z : E) :
    ‖A z‖^2 + m*M*‖z‖^2 ≤ (m+M)*⟪z,A z⟫ := by
  let b := hs.eigenvectorBasis rfl
  have diag (i) : b.repr (A z) i = hs.eigenvalues rfl i * b.repr z i :=
    hs.eigenvectorBasis_apply_self_apply _ _ _
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,coordinate_inner b (A z) (A z),
    coordinate_inner b z z,coordinate_inner b z (A z),Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [diag]
  obtain ⟨lo,hi⟩ := bounds i
  nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr hi)) (sq_nonneg (b.repr z i))]

theorem surjective (A : E →ₗ[ℝ] E) (hs : A.IsSymmetric) (m M : ℝ) (hm : 0 < m)
    (bounds : ∀ i, m ≤ hs.eigenvalues rfl i ∧ hs.eigenvalues rfl i ≤ M) : Function.Surjective A := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp
  intro x y eq
  let b := hs.eigenvectorBasis rfl
  apply b.repr.injective
  ext i
  have h := congrArg (fun t => b.repr t i) eq
  rw [hs.eigenvectorBasis_apply_self_apply,hs.eigenvectorBasis_apply_self_apply] at h
  exact mul_left_cancel₀ (ne_of_gt (lt_of_lt_of_le hm (bounds i).1)) h

/-- The condition estimate applies to any common trial space, hence at each Krylov step. -/
theorem compare (A : E →ₗ[ℝ] E) (hs : A.IsSymmetric) (m M : ℝ) (hm : 0 < m) (hM : m ≤ M)
    (bounds : ∀ i, m ≤ hs.eigenvalues rfl i ∧ hs.eigenvalues rfl i ≤ M)
    (r : E) (K : Submodule ℝ E) (xc xg : E) (hc : CG A r K xc) (hg : GMRES A r K xg) :
    ‖r-A xg‖ ≤ ‖r-A xc‖ ∧ 2 * Real.sqrt (m*M) * ‖r-A xc‖ ≤ (m+M) * ‖r-A xg‖ := by
  refine ⟨hg.2 _ hc.1,?_⟩
  obtain ⟨z,hz⟩ := surjective A hs m M hm bounds (r-A xc)
  have he : ⟪z,A z⟫ = ⟪z,r-A xg⟫ := by
    have orth := hc.2 (xg-xc) (K.sub_mem hg.1 hc.1)
    rw [← hz,hs z (xg-xc),map_sub,inner_sub_right] at orth
    rw [hz,inner_sub_right,inner_sub_right]
    linarith
  have sec := spectral_secant A hs m M bounds z
  have cs := real_inner_le_norm z (r-A xg)
  have hpos := le_trans hm.le hM
  have rts := Real.sq_sqrt (mul_nonneg hm.le hpos)
  have angle : 2*Real.sqrt (m*M)*‖z‖*‖A z‖ ≤ ‖A z‖^2 + m*M*‖z‖^2 := by
    nlinarith only [sq_nonneg (‖A z‖-Real.sqrt (m*M)*‖z‖),congrArg (fun x : ℝ => x*‖z‖^2) rts]
  rw [he] at sec
  by_cases zero : z = 0
  · have hr : r-A xc = 0 := hz.symm.trans (by simp [zero])
    rw [hr,norm_zero,mul_zero]
    exact mul_nonneg (by linarith) (norm_nonneg _)
  have hzpos := norm_pos_iff.mpr zero
  rw [← hz]
  apply (mul_le_mul_iff_right₀ hzpos).mp
  calc
    _ = 2*Real.sqrt (m*M)*‖z‖*‖A z‖ := by ring
    _ ≤ _ := angle.trans sec
    _ ≤ (m+M)*(‖z‖*‖r-A xg‖) := mul_le_mul_of_nonneg_left cs (by linarith)
    _ = _ := by ring


private theorem positive_form (A : E →ₗ[ℝ] E) (hs : A.IsSymmetric) (m M : ℝ)
    (hm : 0 < m) (hM : m ≤ M) (bounds : ∀ i, m ≤ hs.eigenvalues rfl i ∧ hs.eigenvalues rfl i ≤ M)
    {v : E} (hv : v ≠ 0) : 0 < ⟪v,A v⟫ := by
  have h := spectral_secant A hs m M bounds v
  have hpos : 0 < m*M*‖v‖^2 := mul_pos (mul_pos hm (hm.trans_le hM)) (sq_pos_of_pos (norm_pos_iff.mpr hv))
  have hprod : 0 < (m+M)*⟪v,A v⟫ := by linarith [sq_nonneg ‖A v‖]
  exact pos_of_mul_pos_right hprod (by linarith)

/-- The Galerkin and residual-minimizing corrections both exist. -/
theorem iterates_exist (A : E →ₗ[ℝ] E) (hs : A.IsSymmetric) (m M : ℝ)
    (hm : 0 < m) (hM : m ≤ M) (bounds : ∀ i, m ≤ hs.eigenvalues rfl i ∧ hs.eigenvalues rfl i ≤ M)
    (r : E) (K : Submodule ℝ E) : (∃ x, CG A r K x) ∧ (∃ y, GMRES A r K y) := by
  classical
  constructor
  · let H : K →ₗ[ℝ] K := K.orthogonalProjectionOnto.toLinearMap.comp (A.comp K.subtype)
    have ker (a : K) (h : H a = 0) : a = 0 := by
      change K.orthogonalProjectionOnto (A (a:E)) = 0 at h
      have o := (K.orthogonalProjectionOnto_eq_zero_iff).mp h
      by_contra ha
      have n : (a:E) ≠ 0 := fun h => ha (Subtype.ext h)
      have pi := positive_form A hs m M hm hM bounds n
      exact (ne_of_gt pi) (o a a.property)
    have inj : Function.Injective H := by
      intro x y eq
      apply sub_eq_zero.mp
      exact ker _ (by rw [map_sub,eq,sub_self])
    obtain ⟨u,hu⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp inj (K.orthogonalProjectionOnto r)
    have ho : r - A (u:E) ∈ Kᗮ := K.orthogonalProjectionOnto_eq_zero_iff.mp (by
      rw [map_sub]; exact sub_eq_zero.mpr hu.symm)
    exact ⟨u,u.property,fun y hy => (real_inner_comm _ _).trans (ho y hy)⟩
  · let U := K.map A
    obtain ⟨y,hy,heq⟩ := U.starProjection_apply_mem r
    refine ⟨y,hy,?_⟩
    intro z hz
    rw [heq,Submodule.starProjection_minimal]
    exact ciInf_le ⟨0,by rintro _ ⟨_,rfl⟩; positivity⟩ (⟨A z,⟨z,hz,rfl⟩⟩ : U)

/-- CG minimizes the energy of the solution error, expressed without an inverse matrix. -/
theorem energy (A : E →ₗ[ℝ] E) (hs : A.IsSymmetric) (m M : ℝ)
    (hm : 0 < m) (hM : m ≤ M) (bounds : ∀ i, m ≤ hs.eigenvalues rfl i ∧ hs.eigenvalues rfl i ≤ M)
    (r sol : E) (hsol : A sol = r) (K : Submodule ℝ E) (xc xg : E)
    (hc : CG A r K xc) (hg : xg ∈ K) :
    ⟪sol-xc,A (sol-xc)⟫ ≤ ⟪sol-xg,A (sol-xg)⟫ := by
  let u := sol-xc
  let d := xc-xg
  have hsum : sol-xg = u+d := by dsimp [u,d]; abel
  have hz : ⟪A u,d⟫ = 0 := by simpa [u,d,map_sub,hsol] using hc.2 (xc-xg) (K.sub_mem hc.1 hg)
  have hcross : ⟪u,A d⟫ = 0 := (hs u d).symm.trans hz
  have hd : 0 ≤ ⟪d,A d⟫ := by
    by_cases eq : d = 0
    · simp [eq]
    · exact (positive_form A hs m M hm hM bounds eq).le
  have hrev : ⟪d,A u⟫ = 0 := (real_inner_comm _ _).trans hz
  rw [hsum,map_add,inner_add_left,inner_add_right,inner_add_right,hcross,hrev]
  change ⟪u,A u⟫ ≤ _
  linarith

/-- For A = diag(1,t²), r = (t,1), this is the squared residual norm at the
one-step correction αr. -/
def residualSq (t α : ℝ) := (t-α*t)^2 + (1-α*t^2)^2

noncomputable def cgStep (t : ℝ) := (t^2+1)/(2*t^2)
noncomputable def gmStep (t : ℝ) := 2/(t^2+1)

theorem sharp (t : ℝ) (ht : 1 < t) :
    ((t-cgStep t*t)*t + (1-cgStep t*t^2) = 0) ∧
    (∀ a, residualSq t (gmStep t) ≤ residualSq t a) ∧
    (0 < residualSq t (gmStep t)) ∧
    (4*t^2*residualSq t (cgStep t) = (t^2+1)^2*residualSq t (gmStep t)) := by
  have tpos : 0 < t := by linarith
  have den : t^2+1 ≠ 0 := by positivity
  have tne : t ≠ 0 := ne_of_gt tpos
  have eG : residualSq t (gmStep t) = (t^2-1)^2/(t^2+1) := by
    unfold residualSq gmStep
    field_simp
    ring
  have eC : residualSq t (cgStep t) = (t^2-1)^2*(t^2+1)/(4*t^2) := by
    unfold residualSq cgStep
    field_simp
    ring
  refine ⟨?_,?_,?_,?_⟩
  · unfold cgStep
    field_simp
    ring
  · intro a
    have h : residualSq t a - residualSq t (gmStep t) = (t^2+t^4)*(a-gmStep t)^2 := by
      unfold residualSq gmStep
      field_simp
      ring
    nlinarith only [h,mul_nonneg (by positivity : 0 ≤ t^2+t^4) (sq_nonneg (a-gmStep t))]
  · rw [eG]
    have : 0 < t^2-1 := by nlinarith
    positivity
  · rw [eC,eG]
    field_simp


noncomputable def energySq (t a : ℝ) := (t-a*t)^2 + (1-a*t^2)^2/t^2

/-- On the same instance, CG has strictly smaller energy error at step one. -/
theorem energy_strict (t : ℝ) (ht : 1 < t) : energySq t (cgStep t) < energySq t (gmStep t) := by
  have tpos : 0 < t := by linarith
  have tne := ne_of_gt tpos
  have den : t^2+1 ≠ 0 := by positivity
  have pos : 0 < t^2 - 1 := by nlinarith
  have e : energySq t (gmStep t) - energySq t (cgStep t) = (t^2-1)^4/(2*t^2*(t^2+1)^2) := by
    unfold energySq gmStep cgStep
    field_simp
    ring
  have : 0 < (t^2-1)^4/(2*t^2*(t^2+1)^2) := by positivity
  linarith

/-- Compare actual equal-step iterates, and exhibit a two-eigenvalue system
which attains the condition-number bound at the first step. -/
theorem answer :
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
  constructor
  · intro n A hs m M hm hM bounds r k
    obtain ⟨ce,ge⟩ := iterates_exist A hs m M hm hM bounds r (krylov A r k)
    refine ⟨ce,ge,?_⟩
    intro xc xg hc hg
    obtain ⟨lo,hi⟩ := compare A hs m M hm hM bounds r _ xc xg hc hg
    exact ⟨lo,hi,fun sol h => energy A hs m M hm hM bounds r sol h _ xc xg hc hg.1⟩
  · intro t ht
    obtain ⟨h,g,p,ratio⟩ := sharp t ht
    exact ⟨h,g,p,ratio,energy_strict t ht⟩

end KrylovComparison
