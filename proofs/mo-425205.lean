import OMAStatements.S_mo_425205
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

end IntersectionCounter

namespace IntersectionDisproof
open OMA.S_mo_425205

theorem witness_valid : valid 3 IntersectionCounter.row 0 2 := by
  unfold valid Function.Injective
  decide

theorem no_cycles (x : (boundary IntersectionCounter.row 2).ker) : x=0 := by
  apply Subtype.ext
  apply IntersectionCounter.no_two_cycles
  intro e he
  exact congrFun (AddMonoidHom.mem_ker.mp x.property) (⟨e,he⟩ : ↥(cells IntersectionCounter.row 2))

theorem zero_homology : Subsingleton (Homology IntersectionCounter.row 2) := by
  constructor
  intro a b
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  obtain ⟨v,rfl⟩ := QuotientAddGroup.mk'_surjective _ b
  rw [no_cycles u,no_cycles v]

theorem refutation : ¬ asserted := by
  intro h
  obtain ⟨e⟩ := h 4 4 3 IntersectionCounter.row 0 2 witness_valid 2
  let _ := zero_homology
  have he := e.symm.injective (Subsingleton.elim (e.symm 0) (e.symm (fun _ => 1)))
  have hn := congrFun he (⟨0,by decide⟩ : Fin (predictedRank 4 3 2))
  exact zero_ne_one (α:=ℤ) hn

end IntersectionDisproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_425205.main) := IntersectionDisproof.refutation
