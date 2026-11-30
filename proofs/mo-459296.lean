import OMAStatements.S_mo_459296
import Mathlib

/-!
# The optimal commutator-only lower bound in Golden–Thompson

Source: https://mathoverflow.net/questions/459296
Credit: @Venkat-RJ

The commutator of tA and B/t stays fixed. In an eigenbasis for A, the diagonal
of exp(B/t) tends to one as t tends to infinity. Scalar Jensen applied to the
spectral resolution of tA+B/t controls its exponential from below in the same
basis. On each fixed commutator the trace ratio can therefore be arbitrarily
close to one from above.
-/

namespace GoldenGap

open Matrix Complex NormedSpace
open scoped BigOperators ComplexConjugate

variable {n : Type*} [Fintype n] [DecidableEq n]
abbrev Mat (n : Type*) := Matrix n n ℂ

noncomputable def conjU (u : unitary (Mat n)) (A : Mat n) : Mat n :=
  Unitary.conjStarAlgAut ℂ (Mat n) u A

theorem exp_conjU (u : unitary (Mat n)) (A : Mat n) :
    exp (conjU u A) = conjU u (exp A) :=
  Matrix.exp_units_conj (Unitary.toUnits u) A

theorem trace_conjU (u : unitary (Mat n)) (A : Mat n) : (conjU u A).trace = A.trace := by
  simp [conjU,Unitary.conjStarAlgAut_apply,Matrix.trace_mul_cycle]

def weight (u : unitary (Mat n)) (i j : n) := Complex.normSq (u.val i j)

theorem diag_expect (u : unitary (Mat n)) (w : n → ℝ) (i : n) :
    (conjU u (diagonal fun j => (w j : ℂ)) i i).re = ∑ j, weight u i j * w j := by
  rw [conjU,Unitary.conjStarAlgAut_apply,mul_apply]
  simp only [mul_diagonal,Matrix.star_apply,
    Complex.star_def,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro j _
  change ((u.val i j * (w j : ℂ)) * conj (u.val i j)).re = _
  rw [mul_right_comm, mul_comm (u.val i j), ← Complex.normSq_eq_conj_mul_self]
  simp [weight]

theorem weight_sum (u : unitary (Mat n)) (i : n) : ∑ j, weight u i j = 1 := by
  have eq := diag_expect u (fun _ => 1) i
  simpa [conjU] using eq.symm

theorem exp_real_diagonal (w : n → ℝ) :
    exp (diagonal fun j => (w j : ℂ)) = diagonal fun j => (Real.exp (w j) : ℂ) := by
  rw [Matrix.exp_diagonal]
  congr 1
  funext i
  simp [Complex.ofReal_exp,Complex.exp_eq_exp_ℂ]

theorem diagonal_jensen (A : Mat n) (hA : A.IsHermitian) (i : n) :
    Real.exp (A i i).re ≤ (exp A i i).re := by
  let u := hA.eigenvectorUnitary
  let w := hA.eigenvalues
  have decomp : A = conjU u (diagonal fun j => (w j : ℂ)) := hA.spectral_theorem
  rw [decomp,exp_conjU,exp_real_diagonal,diag_expect,diag_expect]
  exact convexOn_exp.map_sum_le (fun j _ => Complex.normSq_nonneg _) (weight_sum u i)
    (fun j _ => Set.mem_univ (w j))

end GoldenGap

namespace GoldenGap

open Matrix Complex NormedSpace Filter Topology
open scoped BigOperators Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem small_scale (B : Mat n) (ε : ℝ) (hε : 0 < ε) :
    ∃ s : ℝ, 0 < s ∧ ∀ i, (exp (s • B) i i).re < Real.exp ε ∧ -ε < ((s • B) i i).re := by
  have he (i : n) : Continuous (fun s : ℝ => (exp (s • B) i i).re) := by
    fun_prop
  have ha (i : n) : Continuous (fun s : ℝ => ((s • B) i i).re) := by fun_prop
  have e (i : n) : Tendsto (fun s : ℝ => (exp (s • B) i i).re) (𝓝 0) (𝓝 1) := by
    simpa using (he i).tendsto 0
  have a (i : n) : Tendsto (fun s : ℝ => ((s • B) i i).re) (𝓝 0) (𝓝 0) := by
    simpa using (ha i).tendsto 0
  have all : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, (exp (s • B) i i).re < Real.exp ε ∧ -ε < ((s • B) i i).re :=
    eventually_all.mpr fun i => ((e i).eventually_lt_const (Real.one_lt_exp_iff.mpr hε)).and
      ((a i).eventually_const_lt (by linarith))
  have hs : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  exact (Filter.Eventually.and hs (all.filter_mono nhdsWithin_le_nhds)).exists

theorem diagonal_gap [Nonempty n] (v : n → ℝ) (H : Mat n) (hH : H.IsHermitian)
    (ε : ℝ) (hu : ∀ i, (exp H i i).re < Real.exp ε) (hl : ∀ i, -ε < (H i i).re) :
    let D := diagonal (fun i => (v i : ℂ))
    ((exp D * exp H).trace).re < Real.exp (2*ε) * (exp (D+H)).trace.re := by
  let D := diagonal (fun i => (v i : ℂ))
  change ((exp D * exp H).trace).re < Real.exp (2*ε) * (exp (D+H)).trace.re
  have hd : D.IsHermitian := by
    apply Matrix.isHermitian_diagonal_iff.mpr
    intro i
    change star ((v i : ℝ) : ℂ) = _
    simp
  have jp := diagonal_jensen (D+H) (hd.add hH)
  have each (i : n) : ((exp D * exp H) i i).re < Real.exp (2*ε) * (exp (D+H) i i).re := by
    have hi : Real.exp (v i) * (exp H i i).re < Real.exp ε * Real.exp (v i) :=
      (mul_lt_mul_of_pos_left (hu i) (Real.exp_pos _)).trans_eq (mul_comm _ _)
    have hj : Real.exp (-ε) * Real.exp (v i) ≤ (exp (D+H) i i).re := by
      apply le_trans _ (jp i)
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      simpa [D,add_comm] using (add_le_add_right (hl i).le (v i))
    have factor : Real.exp ε * Real.exp (v i) = Real.exp (2*ε) * (Real.exp (-ε) * Real.exp (v i)) := by
      rw [← mul_assoc,← Real.exp_add (2*ε) (-ε),show 2*ε + -ε = ε by ring]
    rw [show exp D = _ from exp_real_diagonal v,diagonal_mul,Complex.re_ofReal_mul]
    exact hi.trans_le (factor.le.trans (mul_le_mul_of_nonneg_left hj (Real.exp_pos _).le))
  simp only [Matrix.trace,diag_apply,Complex.re_sum,Finset.mul_sum]
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => each i)

end GoldenGap

namespace GoldenGap

open Matrix Complex NormedSpace Filter Topology
open scoped BigOperators Matrix.Norms.Operator

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

theorem scaling (A B : Mat n) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (η : ℝ) (hη : 0 < η) :
    ∃ s : ℝ, 0 < s ∧
      (exp (s⁻¹ • A) * exp (s • B)).trace.re <
      Real.exp η * (exp (s⁻¹ • A + s • B)).trace.re := by
  let u := hA.eigenvectorUnitary
  let Φ := Unitary.conjStarAlgAut ℝ (Mat n) (star u)
  let w := hA.eigenvalues
  have hΦ : Φ A = diagonal (fun i => (w i : ℂ)) := hA.conjStarAlgAut_star_eigenvectorUnitary
  have tr (X : Mat n) : (Φ X).trace = X.trace := trace_conjU (star u) X
  have ex (X : Mat n) : Φ (exp X) = exp (Φ X) := (exp_conjU (star u) X).symm
  obtain ⟨s,hs,hsmall⟩ := small_scale (Φ B) (η/2) (by linarith)
  refine ⟨s,hs,?_⟩
  rw [← tr (exp (s⁻¹ • A) * exp (s • B)), ← tr (exp (s⁻¹ • A + s • B)),
    map_mul,ex,ex,ex,map_add,map_smul,map_smul,hΦ]
  let v (i : n) := s⁻¹ * w i
  have eq : s⁻¹ • diagonal (fun i => (w i : ℂ)) = diagonal (fun i => (v i : ℂ)) := by
    rw [← Matrix.diagonal_smul]
    congr 1
    funext i
    simp [v,Complex.real_smul]
  rw [eq]
  have bh : (Φ B).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSelfAdjoint]
    change star (Φ B) = Φ B
    rw [← map_star,hB.star_eq]
  have es := diagonal_gap v (s • Φ B) (bh.smul (IsSelfAdjoint.all s)) (η/2)
    (fun i => (hsmall i).1) (fun i => (hsmall i).2)
  simpa only [show 2*(η/2) = η by ring] using es

theorem fixed_commutator (A B : Mat n) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (η : ℝ) (hη : 0 < η) :
    ∃ X Y : Mat n, X.IsHermitian ∧ Y.IsHermitian ∧ X*Y-Y*X=A*B-B*A ∧
      (exp X * exp Y).trace.re < Real.exp η * (exp (X+Y)).trace.re := by
  obtain ⟨s,hs,h⟩ := scaling A B hA hB η hη
  refine ⟨s⁻¹ • A,s • B,hA.smul (IsSelfAdjoint.all _),hB.smul (IsSelfAdjoint.all _),?_,h⟩
  simp [smul_smul,hs.ne']

end GoldenGap

namespace GoldenGap

open Matrix
open scoped BigOperators

/-- Trace identity for the half-step in the dyadic Golden–Thompson proof. -/
theorem half_step_identity {n : Type*} [Fintype n] [DecidableEq n]
    (X Y : Matrix n n ℂ) (hx : X.IsHermitian) (hy : Y.IsHermitian) :
    let K := X*Y-Y*X
    (Kᴴ*K).trace = 2 * ((X^2*Y^2).trace - ((X*Y)^2).trace) := by
  dsimp only
  simp only [conjTranspose_sub,conjTranspose_mul,hx.eq,hy.eq,sub_mul,mul_sub,trace_sub,
    pow_two]
  have h1 : (Y*X*(X*Y)).trace = (X*X*(Y*Y)).trace := by
    rw [show Y*X*(X*Y) = Y*(X*X*Y) by noncomm_ring,trace_mul_comm]
    congr 1
    noncomm_ring
  have h2 : (X*Y*(Y*X)).trace = (X*X*(Y*Y)).trace := by
    rw [show X*Y*(Y*X) = (X*Y*Y)*X by noncomm_ring,trace_mul_comm]
    congr 1
    noncomm_ring
  have h3 : (Y*X*(Y*X)).trace = (X*Y*(X*Y)).trace := by
    rw [show Y*X*(Y*X) = Y*(X*Y*X) by noncomm_ring,trace_mul_comm]
    congr 1
    noncomm_ring
  rw [h1,h2,h3]
  ring

end GoldenGap

theorem OMA.solution : type_of% @OMA.S_mo_459296.main := by
  intro n hn F hb A B hA hB
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  by_contra! positive
  obtain ⟨X,Y,hX,hY,hc,h⟩ := GoldenGap.fixed_commutator A B hA hB _ positive
  have same : OMA.S_mo_459296.hermitianCommutator X Y = OMA.S_mo_459296.hermitianCommutator A B :=
    congrArg (fun K : OMA.S_mo_459296.Mat n => Complex.I • K) hc
  have lower := hb X Y hX hY
  rw [same] at lower
  exact (not_lt_of_ge lower) h
