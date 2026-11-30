import Solver

open Finset

namespace PolyLattice.BooleanCube

structure Lit (n : ℕ) where
  variableIndex : Fin n
  positive : Bool
  deriving DecidableEq

abbrev Clause (n : ℕ) := Lit n × Lit n × Lit n
abbrev CNF (n : ℕ) := Finset (Clause n)

def literal {n} (l : Lit n) (v : Fin n → Bool) : Bool :=
  if l.positive then v l.variableIndex else !(v l.variableIndex)

def satisfied {n} (F : CNF n) (v : Fin n → Bool) : Prop :=
  ∀ c ∈ F, literal c.1 v = true ∨ literal c.2.1 v = true ∨ literal c.2.2 v = true

def coeff {n} (l : Lit n) : Fin n → ℚ := Pi.single l.variableIndex (if l.positive then -1 else 1)

def allowance {n} (l : Lit n) : ℚ := if l.positive then 0 else 1

def clauseRow {n} (c : Clause n) : Row n :=
  ⟨fun i => coeff c.1 i + coeff c.2.1 i + coeff c.2.2 i,
    allowance c.1 + allowance c.2.1 + allowance c.2.2 - 1⟩

def bitQ (b : Bool) : ℚ := if b then 1 else 0
def bitZ (b : Bool) : ℤ := if b then 1 else 0

def restrictRow {n} (i : Fin n) (top : Bool) : Row n :=
  if top then ⟨Pi.single i 1,1⟩ else ⟨Pi.single i (-1),0⟩

def encode {n} (F : CNF n) : Finset (Row n) :=
  univ.image (fun i => restrictRow i true) ∪ univ.image (fun i => restrictRow i false) ∪ F.image clauseRow

theorem literal_sum {n} (l : Lit n) (v : Fin n → Bool) :
    (∑ i, coeff l i * bitQ (v i)) = allowance l - bitQ (literal l v) := by
  classical
  rw [Finset.sum_eq_single l.variableIndex]
  · cases h : l.positive <;> cases hv : v l.variableIndex <;> simp [coeff,allowance,literal,bitQ,h,hv]
  · intro j _ hj
    simp [coeff,hj]
  · simp

theorem clause_iff {n} (c : Clause n) (v : Fin n → Bool) :
    accepts (clauseRow c) (fun i => bitQ (v i)) ↔
      literal c.1 v = true ∨ literal c.2.1 v = true ∨ literal c.2.2 v = true := by
  simp only [accepts, clauseRow, add_mul, Finset.sum_add_distrib, literal_sum]
  cases literal c.1 v <;> cases literal c.2.1 v <;> cases literal c.2.2 v <;> simp [bitQ] <;> linarith

theorem cube_iff {n} (F : CNF n) (p : Fin n → ℚ) :
    feasible (encode F) p ↔ (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧ ∀ c ∈ F, accepts (clauseRow c) p := by
  unfold feasible encode
  rw [Finset.forall_mem_union,Finset.forall_mem_union]
  simp only [Finset.forall_mem_image]
  have ht (i : Fin n) : accepts (restrictRow i true) p ↔ p i ≤ 1 := by
    simp [accepts,restrictRow,Pi.single_apply,ite_mul]
  have hb (i : Fin n) : accepts (restrictRow i false) p ↔ 0 ≤ p i := by
    simp [accepts,restrictRow,Pi.single_apply,ite_mul]
  simp only [ht,hb,Finset.mem_univ,forall_true_left]
  constructor
  · rintro ⟨⟨hi,lo⟩,hc⟩
    exact ⟨fun i => ⟨@lo i,@hi i⟩,fun i h => @hc i h⟩
  · rintro ⟨h,hc⟩
    exact ⟨⟨fun {i} => (h i).2,fun {i} => (h i).1⟩,fun {i} hi => hc i hi⟩

theorem member_iff {n} (F : CNF n) (v : Fin n → Bool) :
    isSite (encode F) (fun i => bitZ (v i)) ↔ satisfied F v := by
  have cv (b : Bool) : (bitZ b : ℚ) = bitQ b := by cases b <;> rfl
  simp only [isSite, cv, cube_iff, clause_iff]
  have hb (i : Fin n) : 0 ≤ bitQ (v i) ∧ bitQ (v i) ≤ 1 := by cases v i <;> norm_num [bitQ]
  exact and_iff_right hb

theorem boolean_recover {n} (F : CNF n) {p : Fin n → ℤ} (hp : isSite (encode F) p) (i : Fin n) :
    bitZ (decide (p i = 1)) = p i := by
  have h := (cube_iff F _).mp hp
  have hl : 0 ≤ p i := by exact_mod_cast (h.1 i).1
  have hu : p i ≤ 1 := by exact_mod_cast (h.1 i).2
  by_cases he : p i = 1
  · simp [bitZ,he]
  · have hz : p i = 0 := by omega
    simp [bitZ,hz]

def siteEquiv {n} (F : CNF n) : {v // satisfied F v} ≃ {p // isSite (encode F) p} where
  toFun v := ⟨fun i => bitZ (v.val i),(member_iff F _).mpr v.property⟩
  invFun p := ⟨fun i => decide (p.val i = 1), (member_iff F _).mp (by
    convert p.property using 1
    exact funext (boolean_recover F p.property))⟩
  left_inv v := by apply Subtype.ext; funext i; cases h : v.val i <;> simp [bitZ,h]
  right_inv p := by apply Subtype.ext; exact funext (boolean_recover F p.property)

def flip {n} (v w : Fin n → Bool) : Prop := ∃ i, v i ≠ w i ∧ ∀ j, j ≠ i → v j = w j

def solutionGraph {n} (F : CNF n) : SimpleGraph {v // satisfied F v} where
  Adj v w := flip v.val w.val
  symm := by constructor; rintro a b ⟨i,hi,h⟩; exact ⟨i,hi.symm,fun j hj => (h j hj).symm⟩
  loopless := by constructor; intro a; rintro ⟨i,hi,_⟩; exact hi rfl

theorem different_bits (a b : Bool) :
    (bitZ a+1 = bitZ b ∨ bitZ b+1 = bitZ a) ↔ a ≠ b := by cases a <;> cases b <;> decide

theorem equal_bits (a b : Bool) : bitZ a = bitZ b ↔ a = b := by cases a <;> cases b <;> decide

def graphIso {n} (F : CNF n) : solutionGraph F ≃g graph (encode F) where
  toEquiv := siteEquiv F
  map_rel_iff' := by
    intro v w
    change (∃ i, (bitZ (v.val i)+1 = bitZ (w.val i) ∨ bitZ (w.val i)+1 = bitZ (v.val i)) ∧ ∀ j, j ≠ i → bitZ (v.val j) = bitZ (w.val j)) ↔ flip v.val w.val
    simp only [different_bits, equal_bits, flip]

theorem bounded_cube {n} (F : CNF n) : rationallyBounded (encode F) := by
  refine ⟨1,?_⟩
  intro p hp i
  have h := ((cube_iff F p).mp hp).1 i
  norm_num
  exact ⟨by linarith [h.1],h.2⟩

#print axioms graphIso
#print axioms bounded_cube

end PolyLattice.BooleanCube
