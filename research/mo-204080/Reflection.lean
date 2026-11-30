import Mathlib

/-!
# A smooth counterexample to the tensor pullback equation
Source: https://mathoverflow.net/questions/204080
For bidegree (1,0), the contraction of a vector field S with a vector-valued bilinear
tensor T is the vector-valued linear form T(S,·).
-/

namespace MO204080

open scoped ContDiff

abbrev E := ℝ × ℝ
abbrev VectorField := E → E
abbrev OneField := E → (E →L[ℝ] E)
abbrev TwoField := E → (E →L[ℝ] E →L[ℝ] E)

/-- A linear involution is its own inverse and derivative, so these are tensor pullbacks. -/
noncomputable def pullVector (f : E →L[ℝ] E) (S : VectorField) (x : E) := f (S (f x))
noncomputable def pullOne (f : E →L[ℝ] E) (R : OneField) (x a : E) := f (R (f x) (f a))
noncomputable def pullTwo (f : E →L[ℝ] E) (Q : TwoField) (x a b : E) := f (Q (f x) (f a) (f b))

noncomputable def dx : E →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
noncomputable def dy : E →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
noncomputable def reflect : E →L[ℝ] E := dx.prod (-dy)
def e₁ : E := (1,0)
def e₂ : E := (0,1)
noncomputable def xForm : E →L[ℝ] E := dx.smulRight e₁
noncomputable def yForm : E →L[ℝ] E := dy.smulRight e₁
noncomputable def rForm : E →L[ℝ] E := (-(1/2) : ℝ) • yForm
noncomputable def tForm : E →L[ℝ] (E →L[ℝ] E) :=
  dx.smulRight yForm + dy.smulRight xForm + dy.smulRight yForm

@[simp] theorem reflect_apply (x : E) : reflect x = (x.1,-x.2) := rfl
@[simp] theorem r_apply (a : E) : rForm a = (-a.2/2,0) := by
  ext <;> simp [rForm,yForm,dy,e₁]; ring
@[simp] theorem t_apply (a b : E) : tForm a b = (a.1*b.2+a.2*b.1+a.2*b.2,0) := by
  ext <;> simp [tForm,xForm,yForm,dx,dy,e₁]

theorem reflection_involutive : Function.Involutive reflect := by
  rintro ⟨a,b⟩
  simp

theorem impossible : ¬ ∃ Q : TwoField, ∀ x a b,
    pullTwo reflect Q x a b - Q x a b = tForm a b := by
  rintro ⟨Q,hQ⟩
  have hzero : reflect 0 = 0 := by simp
  have hneg : reflect e₂ = -e₂ := by ext <;> simp [e₂]
  have h := congrArg Prod.fst (hQ 0 e₂ e₂)
  unfold pullTwo at h
  have bil : (Q 0 (-e₂)) (-e₂) = (Q 0 e₂) e₂ := by simp
  rw [hzero,hneg,bil] at h
  simp [e₂] at h

/-- All the hypotheses hold for smooth fields on the plane; no tensor field Q solves the equation. -/
theorem counterexample : ∃ (f : E →L[ℝ] E) (S : VectorField) (R : OneField) (T : TwoField),
    Function.Involutive f ∧ f 0 = 0 ∧ ContDiff ℝ ∞ f ∧
    ContDiff ℝ ∞ S ∧ ContDiff ℝ ∞ R ∧ ContDiff ℝ ∞ T ∧
    (∀ x, pullVector f S x = S x) ∧ (∀ x a b, T x a b = T x b a) ∧
    (∀ x a, pullOne f R x a - R x a = T x (S x) a) ∧
    (∀ x, ∃ a, pullOne f R x a - R x a ≠ 0) ∧
    ¬ ∃ Q : TwoField, ∀ x a b, pullTwo f Q x a b - Q x a b = T x a b := by
  refine ⟨reflect, fun _ => e₁, fun _ => rForm, fun _ => tForm,
    reflection_involutive, map_zero _, reflect.contDiff, contDiff_const, contDiff_const,
    contDiff_const, ?_, ?_, ?_, ?_, impossible⟩
  · intro x; simp [pullVector,e₁]
  · intro x a b; rw [t_apply,t_apply]; congr 1; ring
  · intro x a; ext <;> simp [pullOne,e₁]; ring
  · intro x; refine ⟨e₂, ?_⟩; norm_num [pullOne,e₂]

/-- The exact obstruction to a coboundary of any involutive pullback over the real numbers. -/
theorem involution_criterion {A : Type*} [AddCommGroup A] [Module ℝ A]
    (P : A →ₗ[ℝ] A) (hP : Function.Involutive P) (T : A) :
    (∃ Q, P Q - Q = T) ↔ P T = -T := by
  constructor
  · rintro ⟨Q,rfl⟩
    simp [hP Q]
  · intro h
    refine ⟨(-(1/2) : ℝ) • T, ?_⟩
    rw [map_smul, h]
    module

/-- An equivariant left inverse for the contraction suffices for a general pullback. -/
theorem equivariant_retraction {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module ℝ A] [Module ℝ B] (P : A →ₗ[ℝ] A) (U : B →ₗ[ℝ] B)
    (C : A →ₗ[ℝ] B) (L : B →ₗ[ℝ] A)
    (hleft : Function.LeftInverse L C) (hcomm : ∀ r, L (U r) = P (L r))
    {R : B} {T : A} (h : U R - R = C T) : ∃ Q, P Q - Q = T := by
  exact ⟨L R, by rw [← hcomm, ← map_sub, h, hleft]⟩

/-- Under an involution, injectivity of the contraction is already sufficient. -/
theorem involution_injective_contraction {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Module ℝ A] [Module ℝ B] (P : A →ₗ[ℝ] A) (U : B →ₗ[ℝ] B)
    (hP : Function.Involutive P) (hU : Function.Involutive U)
    (C : A →ₗ[ℝ] B) (hinj : Function.Injective C) (hcomm : ∀ a, C (P a) = U (C a))
    {R : B} {T : A} (h : U R - R = C T) : ∃ Q, P Q - Q = T := by
  apply (involution_criterion P hP T).2
  apply hinj
  rw [hcomm, map_neg]
  exact (involution_criterion U hU (C T)).1 ⟨R,h⟩

theorem derivative_at (x : E) : fderiv ℝ reflect x = reflect := reflect.fderiv

end MO204080
