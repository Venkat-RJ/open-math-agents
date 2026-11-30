import Mathlib

/-!
# Homology of an intersection complex

Source: https://mathoverflow.net/questions/425205/homology-groups-of-a-certain-simplicial-complex
Credit: @Venkat-RJ

This is the binomial rank prediction under the two numbered set-family
conditions in the question. Each row is a vertex and a family of rows forms
a face when they share a point. The row labels are distinct. The conditions
say that each of the chosen first rows meets one common second row, pairwise.
The motivating arithmetic family has a separate published positive answer:
M. K. Goh and J. Saks, Theorem 5.1, https://arxiv.org/abs/2206.12535.
-/

namespace OMA.S_mo_425205
open Finset

abbrev Family (n m : ℕ) := Fin m → Finset (Fin n)

def valid {n m : ℕ} (s : ℕ) (row : Family n m) (one p : Fin n) : Prop :=
  2 ≤ s ∧ s < n ∧ one.val=0 ∧ Nat.Prime (p.val+1) ∧
  (∀ q : Fin n, Nat.Prime (q.val+1) → q.val ≤ p.val) ∧
  Function.Injective row ∧
  (∀ T : Finset (Fin n), T.card=s → one∈T → ∃ v, row v=T) ∧
  (∀ v, one∈row v → (row v).card=s) ∧
  (∀ v, one∉row v → p∈row v) ∧
  (∀ F : Finset (Fin m), (∀ v∈F, one∈row v) → F.card=s-1 →
    ∃ w, one∉row w ∧ ∀ v∈F, (row v ∩ row w).Nonempty)

def face {n m} (row : Family n m) (σ : Finset (Fin m)) : Prop :=
  ∃ x : Fin n, ∀ v∈σ, x∈row v

instance {n m} (row : Family n m) (σ : Finset (Fin m)) : Decidable (face row σ) :=
  inferInstanceAs (Decidable (∃ x : Fin n, ∀ v∈σ, x∈row v))

/-- Cardinal grading includes the empty face in grade zero, giving reduced chains. -/
def cells {n m} (row : Family n m) (q : ℕ) : Finset (Finset (Fin m)) :=
  (univ.powersetCard q).filter (face row)

abbrev Chains {n m} (row : Family n m) (q : ℕ) := ↥(cells row q) → ℤ

def incidence {m : ℕ} (τ σ : Finset (Fin m)) : ℤ :=
  ∑ v ∈ τ, if τ.erase v=σ then (-1:ℤ)^((τ.filter (· < v)).card) else 0

def boundary {n m} (row : Family n m) (q : ℕ) : Chains row (q+1) →+ Chains row q where
  toFun c e := ∑ t : ↥(cells row (q+1)), incidence t.val e.val*c t
  map_zero' := by ext; simp
  map_add' c b := by ext; simp [mul_add,Finset.sum_add_distrib]

/-- Two cycles represent the same class when their difference is a boundary. -/
abbrev Homology {n m} (row : Family n m) (d : ℕ) :=
  (boundary row d).ker ⧸ (boundary row (d+1)).range.comap (boundary row d).ker.subtype

def predictedRank (n s d : ℕ) := if d=s-1 then (n-2).choose (s-1) else 0

/-- The reduced integral homology asserted in the two-condition formulation. -/
def asserted : Prop := ∀ (n m s : ℕ) (row : Family n m) (one p : Fin n),
  valid s row one p → ∀ d, Nonempty (Homology row d ≃+ (Fin (predictedRank n s d) → ℤ))

theorem main : asserted := by
  sorry

end OMA.S_mo_425205
