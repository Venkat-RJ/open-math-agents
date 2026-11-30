import Mathlib

namespace IntersectionCounter
open Finset
abbrev Vertex := Fin 4
abbrev Point := Fin 4

/-- Indices 0,1,2,3 represent the source points 1,2,3,4. -/
def row : Vertex → Finset Point
  | 0 => {0,1,2}
  | 1 => {0,1,3}
  | 2 => {0,2,3}
  | _ => {1,2}

def first : Finset Vertex := {0,1,2}

def isFace (σ : Finset Vertex) : Prop := ∃ j : Point, ∀ v ∈ σ, j ∈ row v
instance (σ : Finset Vertex) : Decidable (isFace σ) := inferInstanceAs (Decidable (∃ j : Point, ∀ v ∈ σ, j ∈ row v))

def simplices (degree : ℕ) : Finset (Finset Vertex) :=
  (univ.powersetCard (degree+1)).filter isFace

/-- The three rows through 1 are precisely the triples through 1. The fourth
contains the largest prime 3 and meets each of those triples. -/
theorem conditions :
    (∀ T : Finset Point, T.card=3 → 0∈T → ∃ v∈first, row v=T) ∧
    (∀ v∈first, (row v).card=3 ∧ 0∈row v) ∧
    (∀ v∉first, 2∈row v ∧ 0∉row v) ∧
    (∀ F : Finset Vertex, F⊆first → F.card=2 → ∃ w∉first, ∀ v∈F, (row v ∩ row w).Nonempty) := by
  decide

theorem cone : ∀ σ : Finset Vertex, isFace σ → isFace (insert 0 σ) := by decide

def incidence (τ σ : Finset Vertex) : ℤ :=
  ∑ v ∈ τ, if τ.erase v=σ then (-1:ℤ)^((τ.filter (· < v)).card) else 0

def boundary₂ (c : ↥(simplices 2) → ℤ) (e : Finset Vertex) : ℤ :=
  ∑ t : ↥(simplices 2), incidence t.val e*c t

theorem private_edge : ∀ t u : ↥(simplices 2),
    incidence u.val (t.val.erase 0) = if u=t then 1 else 0 := by decide

theorem edge_valid : ∀ t : ↥(simplices 2), t.val.erase 0 ∈ simplices 1 := by decide

theorem no_two_cycles (c : ↥(simplices 2) → ℤ) :
    (∀ e ∈ simplices 1, boundary₂ c e=0) → c=0 := by
  intro h
  funext t
  have ht := h _ (edge_valid t)
  simpa [boundary₂,private_edge,ite_mul] using ht

theorem predicted_nonzero : Nat.choose (4-2) (3-1)=1 := by decide

#print axioms conditions
#print axioms cone
#print axioms no_two_cycles
end IntersectionCounter
