import Mathlib

/-!
# Matrix-module closure and polynomial feasibility

Source: https://mathoverflow.net/questions/86537 (Xandi Tuni, 2012)
Formalization: Venkateshwar Reddy Jambula (@Venkat-RJ), with Codex assistance.
-/

namespace MO86537

open Matrix
open scoped Matrix

variable {K ι κ σ : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- The source closure for a one-column target, expressed with right multiplication. -/
def InColumnClosure (W : Submodule K (Matrix ι κ K)) (P : Matrix ι κ K) : Prop :=
  ∀ y : κ → K, ∃ B ∈ W, B *ᵥ y = P *ᵥ y

/-- A homomorphism into the natural column module over the full matrix ring is
right multiplication by a column. Equivariance expresses the scalar action of
the matrix ring directly, so the map need only be assumed additive. -/
theorem moduleHom_is_column (o : ι) (f : Matrix ι κ K →+ (ι → K))
    (hf : ∀ (A : Matrix ι ι K) (M : Matrix ι κ K), f (A * M) = A *ᵥ f M) :
    ∃ y : κ → K, ∀ M, f M = M *ᵥ y := by
  classical
  let y : κ → K := fun j => f (Matrix.single o j 1) o
  refine ⟨y, fun M => ?_⟩
  induction M using Matrix.induction_on' with
  | h_zero => simp
  | h_add A B hA hB => simp [hA, hB, Matrix.add_mulVec]
  | h_std_basis i j c =>
    have h := hf (Matrix.single i o c) (Matrix.single o j 1)
    simpa [y, Matrix.single_mulVec] using h

/-- The image tests by all homomorphisms in the original definition are exactly
the column tests, for a one-column target. -/
theorem moduleClosure_iff (o : ι) (W : Submodule K (Matrix ι κ K)) (P : Matrix ι κ K) :
    (∀ f : Matrix ι κ K →+ (ι → K),
      (∀ (A : Matrix ι ι K) (M : Matrix ι κ K), f (A * M) = A *ᵥ f M) →
      ∃ B ∈ W, f B = f P) ↔ InColumnClosure W P := by
  constructor
  · intro h y
    let e : Matrix ι κ K →ₗ[K] (ι → K) := (Matrix.mulVecBilin K K).flip y
    exact h e.toAddMonoidHom (fun A M => (Matrix.mulVec_mulVec y A M).symm)
  · intro h f hf
    obtain ⟨y, hy⟩ := moduleHom_is_column o f hf
    obtain ⟨B, hB, hEq⟩ := h y
    exact ⟨B, hB, by simpa only [hy] using hEq⟩

/-- A failed image-containment test is witnessed by one column and one separating row. -/
theorem not_inColumnClosure_iff (W : Submodule K (Matrix ι κ K)) (P : Matrix ι κ K) :
    ¬ InColumnClosure W P ↔ ∃ x : ι → K, ∃ y : κ → K,
      (∀ B ∈ W, x ⬝ᵥ (B *ᵥ y) = 0) ∧ x ⬝ᵥ (P *ᵥ y) ≠ 0 := by
  classical
  constructor
  · intro h
    unfold InColumnClosure at h
    push Not at h
    obtain ⟨y, hy⟩ := h
    let e : Matrix ι κ K →ₗ[K] (ι → K) := (Matrix.mulVecBilin K K).flip y
    have hv : P *ᵥ y ∉ W.map e := by
      rintro ⟨B, hB, hEq⟩
      exact hy B hB hEq
    obtain ⟨f, hf, hW⟩ := Submodule.exists_le_ker_of_notMem hv
    obtain ⟨x, rfl⟩ := (dotProductEquiv K ι).surjective f
    exact ⟨x, y, fun B hB => hW ⟨B, hB, rfl⟩, hf⟩
  · rintro ⟨x, y, hW, hP⟩ h
    obtain ⟨B, hB, hEq⟩ := h y
    exact hP (hEq ▸ hW B hB)

/-- The row and column in a separating functional are forced to be proportional. -/
def constraintSpace (o : ι) (Q : σ → Matrix ι ι K) : Submodule K (Matrix ι ι K) :=
  Submodule.span K (Set.range Q ∪ Set.range (fun i : ι =>
    Matrix.single i o (1 : K) - Matrix.single o i 1))

private theorem single_pair (x y : ι → K) (i j : ι) :
    x ⬝ᵥ ((Matrix.single i j (1 : K)) *ᵥ y) = y j * x i := by
  simp [Matrix.single_mulVec_eq, dotProduct_smul, smul_eq_mul]

/-- An affine system of quadrics has a solution exactly when the pivot fails the
one-column closure test for the given linear subspace. This holds over any field. -/
theorem quadrics_iff_not_inColumnClosure (o : ι) (Q : σ → Matrix ι ι K) :
    (∃ z : ι → K, z o = 1 ∧ ∀ r, z ⬝ᵥ (Q r *ᵥ z) = 0) ↔
    ¬ InColumnClosure (constraintSpace o Q) (Matrix.single o o 1) := by
  rw [not_inColumnClosure_iff]
  constructor
  · rintro ⟨z, ho, hz⟩
    let e : Matrix ι ι K →ₗ[K] (ι → K) := (Matrix.mulVecBilin K K).flip z
    let f : Matrix ι ι K →ₗ[K] K := (dotProductEquiv K ι z).comp e
    have hspan : constraintSpace o Q ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro B (⟨r, rfl⟩ | ⟨i, rfl⟩)
      · exact hz r
      · change z ⬝ᵥ ((Matrix.single i o 1 - Matrix.single o i 1) *ᵥ z) = 0
        rw [Matrix.sub_mulVec, dotProduct_sub, single_pair, single_pair, mul_comm, sub_self]
    exact ⟨z, z, fun B hB => hspan hB, by simp [single_pair, ho]⟩
  · rintro ⟨x, y, hW, hP⟩
    rw [single_pair] at hP
    obtain ⟨hyo, hxo⟩ := mul_ne_zero_iff.mp hP
    have hprop (i : ι) : y o * x i = y i * x o := by
      have h := hW _ (Submodule.subset_span (Set.mem_union_right _ ⟨i, rfl⟩))
      simpa [Matrix.sub_mulVec, dotProduct_sub, single_pair, sub_eq_zero] using h
    have hrel : x = (x o / y o) • y := by
      ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp
      linear_combination hprop i
    have hy (r : σ) : y ⬝ᵥ (Q r *ᵥ y) = 0 := by
      have h := hW (Q r) (Submodule.subset_span (Set.mem_union_left _ ⟨r, rfl⟩))
      rw [hrel, smul_dotProduct, smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_left (div_ne_zero hxo hyo)
    refine ⟨(y o)⁻¹ • y, by simp [hyo], fun r => ?_⟩
    simp [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, hy]

end MO86537

namespace MO86537

open Matrix
open scoped Matrix

variable {K ι κ τ : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- All homomorphisms of the source matrix modules are right matrix products. -/
theorem moduleHom_is_rightProduct (o : ι) (f : Matrix ι κ K →+ Matrix ι τ K)
    (hf : ∀ (A : Matrix ι ι K) (M : Matrix ι κ K), f (A * M) = A * f M) :
    ∃ Y : Matrix κ τ K, ∀ M, f M = M * Y := by
  classical
  let col (j : τ) : Matrix ι κ K →+ (ι → K) :=
    { toFun := fun M i => f M i j
      map_zero' := by ext; simp
      map_add' := by intros; simp; rfl }
  have hc (j : τ) (A : Matrix ι ι K) (M : Matrix ι κ K) :
      col j (A * M) = A *ᵥ col j M := by
    funext i
    change f (A * M) i j = _
    rw [hf]
    rfl
  choose y hy using fun j => moduleHom_is_column o (col j) (hc j)
  refine ⟨fun i j => y j i, fun M => ?_⟩
  ext i j
  exact congrFun (hy j M) i

/-- The source definition for arbitrary numbers of columns, using equivariant additive maps. -/
def InModuleClosure (τ : Type*) (W : Submodule K (Matrix ι κ K)) (P : Matrix ι κ K) : Prop :=
  ∀ f : Matrix ι κ K →+ Matrix ι τ K,
    (∀ (A : Matrix ι ι K) (M : Matrix ι κ K), f (A * M) = A * f M) →
    ∃ B ∈ W, f B = f P

theorem moduleClosure_iff_rightProduct (o : ι) (W : Submodule K (Matrix ι κ K)) (P : Matrix ι κ K) :
    InModuleClosure τ W P ↔ ∀ Y : Matrix κ τ K, ∃ B ∈ W, B * Y = P * Y := by
  constructor
  · intro h Y
    exact h (mulRightLinearMap ι K Y).toAddMonoidHom (fun A M => Matrix.mul_assoc A M Y)
  · intro h f hf
    obtain ⟨Y, hy⟩ := moduleHom_is_rightProduct o f hf
    obtain ⟨B, hB, hEq⟩ := h Y
    exact ⟨B, hB, by simpa only [hy] using hEq⟩

/-- A finite list of linear functionals spans all the tests in finite dimension.
Each test in the eligible set below has explicit existential parameters Y and l. -/
def probes (τ : Type*) (W : Submodule K (Matrix ι κ K)) :
    Set (Module.Dual K (Matrix ι κ K)) :=
  {d | ∃ Y : Matrix κ τ K, ∃ l : Module.Dual K (Matrix ι τ K),
    d = l.comp (mulRightLinearMap ι K Y) ∧ W ≤ LinearMap.ker d}

theorem mem_iff_probes (o : ι) (W : Submodule K (Matrix ι κ K)) (P : Matrix ι κ K) :
    InModuleClosure τ W P ↔ ∀ d ∈ probes τ W, d P = 0 := by
  rw [moduleClosure_iff_rightProduct o]
  constructor
  · rintro h _ ⟨Y, l, rfl, hl⟩
    obtain ⟨B, hB, hEq⟩ := h Y
    change l (P * Y) = 0
    rw [← hEq]
    exact hl hB
  · intro h Y
    let e := mulRightLinearMap ι K Y
    by_contra! hmiss
    have hn : P * Y ∉ W.map e := by
      rintro ⟨B, hB, hEq⟩
      exact hmiss B hB hEq
    obtain ⟨l,hl,hk⟩ := Submodule.exists_le_ker_of_notMem hn
    exact hl (h (l.comp e) ⟨Y,l,rfl,fun _ hB => hk ⟨_,hB,rfl⟩⟩)

theorem finite_tests (o : ι) (W : Submodule K (Matrix ι κ K)) :
    ∃ S : Finset (Module.Dual K (Matrix ι κ K)), ↑S ⊆ probes τ W ∧
      ∀ P : Matrix ι κ K, InModuleClosure τ W P ↔ ∀ d ∈ S, d P = 0 := by
  classical
  obtain ⟨S,hS,_,hs,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn K (probes τ W)
  refine ⟨S, hS, fun P => ?_⟩
  rw [mem_iff_probes o]
  constructor
  · exact fun h d hd => h d (hS hd)
  · intro h d hd
    let atP : Module.Dual K (Matrix ι κ K) →ₗ[K] K := LinearMap.applyₗ (R := K) P
    have hz : Submodule.span K (↑S : Set _) ≤ LinearMap.ker atP :=
      Submodule.span_le.mpr (fun e he => h e he)
    rw [hs] at hz
    exact hz (Submodule.subset_span hd)

end MO86537

namespace MO86537

open Matrix
open scoped Matrix

/-- Arithmetic expressions give finite input syntax, including coefficients in the field. -/
inductive Expr (K α : Type*) where
  | coeff : K → Expr K α
  | var : α → Expr K α
  | add : Expr K α → Expr K α → Expr K α
  | mul : Expr K α → Expr K α → Expr K α
  deriving DecidableEq

namespace Expr

variable {K α : Type*} [Field K] [DecidableEq K] [DecidableEq α]

def evaluate (v : α → K) : Expr K α → K
  | .coeff a => a
  | .var i => v i
  | .add p q => evaluate v p + evaluate v q
  | .mul p q => evaluate v p * evaluate v q

def nodes : Expr K α → Finset (Expr K α)
  | .coeff a => {.coeff a}
  | .var i => {.var i}
  | .add p q => insert (.add p q) (nodes p ∪ nodes q)
  | .mul p q => insert (.mul p q) (nodes p ∪ nodes q)

omit [Field K] in
private theorem self_mem (p : Expr K α) : p ∈ p.nodes := by cases p <;> simp [nodes]

abbrev Index (p : Expr K α) := Option (↥p.nodes)

def coord (p t : Expr K α) : Index p := if h : t ∈ p.nodes then some ⟨t,h⟩ else none

/-- Each equation enforces the value at one arithmetic gate on the chart z_none = 1. -/
def gate (p t : Expr K α) : Matrix p.Index p.Index K :=
  let v := coord p
  let output := Matrix.single none (v t) (1 : K)
  match t with
  | .coeff a => output - a • Matrix.single none none 1
  | .var _ => 0
  | .add a b => output - Matrix.single none (v a) 1 - Matrix.single none (v b) 1
  | .mul a b => output - Matrix.single (v a) (v b) 1

def equations (p : Expr K α) : p.Index → Matrix p.Index p.Index K
  | none => Matrix.single none (coord p p) 1
  | some t => gate p t.1

omit [DecidableEq K] in
private theorem eval_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (z : ι → K) (i j : ι) : z ⬝ᵥ ((Matrix.single i j (1 : K)) *ᵥ z) = z j * z i := by
  simp [Matrix.single_mulVec_eq, dotProduct_smul, smul_eq_mul]

private theorem gate_value (p t : Expr K α) (z : p.Index → K) (ho : z none = 1) :
    z ⬝ᵥ (gate p t *ᵥ z) = match t with
      | .coeff a => z (coord p t) - a
      | .var _ => 0
      | .add a b => z (coord p t) - z (coord p a) - z (coord p b)
      | .mul a b => z (coord p t) - z (coord p a) * z (coord p b) := by
  cases t <;> simp [gate, Matrix.sub_mulVec, dotProduct_sub, Matrix.single_mulVec_eq,
    dotProduct_smul, ho, smul_eq_mul, mul_comm]

private def assign (p : Expr K α) (v : α → K) : p.Index → K
  | none => 1
  | some t => t.1.evaluate v

private theorem assign_coord (p t : Expr K α) (v : α → K) (ht : t ∈ p.nodes) :
    assign p v (coord p t) = t.evaluate v := by simp [coord, ht, assign]

omit [Field K] in
private theorem subnodes (p t : Expr K α) (ht : t ∈ p.nodes) : t.nodes ⊆ p.nodes := by
  induction p with
  | coeff a => simp only [nodes, Finset.mem_singleton] at ht; subst t; exact Finset.Subset.rfl
  | var i => simp only [nodes, Finset.mem_singleton] at ht; subst t; exact Finset.Subset.rfl
  | add a b ha hb =>
    simp only [nodes, Finset.mem_insert, Finset.mem_union] at ht
    rcases ht with rfl | h | h
    · exact Finset.Subset.rfl
    · exact (ha h).trans fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
    · exact (hb h).trans fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)
  | mul a b ha hb =>
    simp only [nodes, Finset.mem_insert, Finset.mem_union] at ht
    rcases ht with rfl | h | h
    · exact Finset.Subset.rfl
    · exact (ha h).trans fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_left _ hx)
    · exact (hb h).trans fun _ hx => Finset.mem_insert_of_mem (Finset.mem_union_right _ hx)

omit [Field K] in
private theorem child_mem (p a b t : Expr K α)
    (ht : t ∈ p.nodes) (hab : t = .add a b ∨ t = .mul a b) :
    a ∈ p.nodes ∧ b ∈ p.nodes := by
  have hs := subnodes p t ht
  rcases hab with rfl | rfl <;>
    exact ⟨hs (by simp [nodes, self_mem]), hs (by simp [nodes, self_mem])⟩

theorem solution_iff_quadrics (p : Expr K α) :
    (∃ v : α → K, p.evaluate v = 0) ↔
    ∃ z : p.Index → K, z none = 1 ∧ ∀ r, z ⬝ᵥ (p.equations r *ᵥ z) = 0 := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨assign p v, rfl, ?_⟩
    rintro (_ | ⟨t, ht⟩)
    · simp [equations, eval_single, assign_coord p p v (self_mem p), hv]
    · rw [equations, gate_value _ _ _ rfl]
      cases t with
      | coeff a => simp [assign_coord _ _ _ ht, evaluate]
      | var i => rfl
      | add a b =>
        obtain ⟨ha,hb⟩ := child_mem p a b _ ht (Or.inl rfl)
        simp [assign_coord _ _ _ ht, assign_coord _ _ _ ha, assign_coord _ _ _ hb, evaluate]
      | mul a b =>
        obtain ⟨ha,hb⟩ := child_mem p a b _ ht (Or.inr rfl)
        simp [assign_coord _ _ _ ht, assign_coord _ _ _ ha, assign_coord _ _ _ hb, evaluate]
  · rintro ⟨z, ho, hz⟩
    let v : α → K := fun i => z (coord p (.var i))
    have gateZero (t : Expr K α) (ht : t ∈ p.nodes) := hz (some ⟨t, ht⟩)
    simp only [equations, gate_value _ _ _ ho] at gateZero
    have hval (t : Expr K α) (ht : t ∈ p.nodes) : t.evaluate v = z (coord p t) := by
      induction t with
      | coeff a => exact (sub_eq_zero.mp (gateZero _ ht)).symm
      | var i => rfl
      | add a b ha hb =>
        obtain ⟨ha',hb'⟩ := child_mem p a b _ ht (Or.inl rfl)
        simp only [evaluate, ha ha', hb hb']
        have h : z (coord p (.add a b)) - z (coord p a) - z (coord p b) = 0 := gateZero _ ht
        linear_combination -h
      | mul a b ha hb =>
        obtain ⟨ha',hb'⟩ := child_mem p a b _ ht (Or.inr rfl)
        simp only [evaluate, ha ha', hb hb']
        exact (sub_eq_zero.mp (gateZero _ ht)).symm
    refine ⟨v, ?_⟩
    simpa [equations, eval_single, ho, ← hval p (self_mem p)] using hz none

/-- The reduction constructs a finite matrix space from the input arithmetic expression. -/
theorem solution_iff_not_columnClosure (p : Expr K α) :
    (∃ v : α → K, p.evaluate v = 0) ↔
    ¬ InColumnClosure (constraintSpace none p.equations) (Matrix.single none none 1) :=
  p.solution_iff_quadrics.trans (quadrics_iff_not_inColumnClosure none p.equations)

omit [DecidableEq K] [DecidableEq α] in
/-- Every multivariate polynomial is covered by the finite arithmetic syntax. -/
theorem represents_polynomial (f : MvPolynomial α K) :
    ∃ p : Expr K α, ∀ v : α → K, p.evaluate v = MvPolynomial.eval v f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨.coeff a, by simp [evaluate]⟩
  | add p q hp hq =>
    obtain ⟨s, hs⟩ := hp
    obtain ⟨t, ht⟩ := hq
    exact ⟨.add s t, by simp [evaluate, hs, ht]⟩
  | mul_X p i hp =>
    obtain ⟨s, hs⟩ := hp
    exact ⟨.mul s (.var i), by simp [evaluate, hs]⟩

end Expr
end MO86537

namespace MO86537

open Matrix
open scoped Matrix

variable {K ι κ τ α : Type*} [Field K] [Fintype ι] [DecidableEq ι] [Fintype κ]

/-- Any maximal independent set of admissible tests determines the closure. In the
algorithm, maximality is exactly the absence of an admissible test outside the span. -/
theorem spanning_tests (o : ι) (W : Submodule K (Matrix ι κ K))
    (S : Finset (Module.Dual K (Matrix ι κ K))) (hS : ↑S ⊆ probes τ W)
    (hmax : ∀ d ∈ probes τ W, d ∈ Submodule.span K (↑S : Set _)) (P : Matrix ι κ K) :
    InModuleClosure τ W P ↔ ∀ d ∈ S, d P = 0 := by
  rw [mem_iff_probes o]
  constructor
  · exact fun h d hd => h d (hS hd)
  · intro h d hd
    let atP : Module.Dual K (Matrix ι κ K) →ₗ[K] K := LinearMap.applyₗ (R := K) P
    have hz : Submodule.span K (↑S : Set _) ≤ LinearMap.ker atP :=
      Submodule.span_le.mpr (fun e he => h e he)
    exact hz (hmax d hd)

/-- Includes the case of matrices with zero rows. -/
theorem finite_tests_all (W : Submodule K (Matrix ι κ K)) :
    ∃ S : Finset (Module.Dual K (Matrix ι κ K)), ↑S ⊆ probes τ W ∧
      ∀ P : Matrix ι κ K, InModuleClosure τ W P ↔ ∀ d ∈ S, d P = 0 := by
  cases isEmpty_or_nonempty ι with
  | inr h => exact finite_tests (Classical.choice h) W
  | inl h =>
    refine ⟨∅, by simp, fun P => ?_⟩
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, iff_true]
    exact fun f _ => ⟨0, W.zero_mem, congrArg f (Subsingleton.elim _ _)⟩

theorem one_column (o : ι) (W : Submodule K (Matrix ι κ K)) (P : Matrix ι κ K) :
    InModuleClosure Unit W P ↔ InColumnClosure W P := by
  rw [moduleClosure_iff_rightProduct o]
  constructor
  · intro h y
    obtain ⟨B,hB,hEq⟩ := h (fun i _ => y i)
    exact ⟨B,hB,funext fun i => congrArg (fun M : Matrix ι Unit K => M i ()) hEq⟩
  · intro h Y
    obtain ⟨B,hB,hEq⟩ := h (fun i => Y i ())
    exact ⟨B,hB,Matrix.ext fun i j => by cases j; exact congrFun hEq i⟩

/-- A computable arithmetic-expression construction for the original closure of matrix modules. -/
theorem polynomial_root_iff_not_mem [DecidableEq K] [DecidableEq α] (p : Expr K α) :
    (∃ v : α → K, p.evaluate v = 0) ↔
    ¬ InModuleClosure Unit (constraintSpace none p.equations) (Matrix.single none none 1) := by
  rw [one_column (none : p.Index)]
  exact p.solution_iff_not_columnClosure

end MO86537

