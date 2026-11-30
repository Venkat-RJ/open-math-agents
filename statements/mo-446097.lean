import Mathlib

/-!
# How many representable matroids are transversal?

Source: https://mathoverflow.net/questions/446097
Credit: @Venkat-RJ (Venkateshwar Reddy Jambula, with Codex assistance).
Original question: John Machacek.

Count labelled matroids on the full ground set Fin n. A real representation
assigns a vector in a finite real coordinate space to every ground element.
A transversal presentation can use n sets: every rank-r transversal matroid
has a presentation by r sets, and empty sets can be appended
(Bonin, An Introduction to Transversal Matroids, p. 5).
-/
namespace OMA.S_mo_446097

def Representable (K : Type) [Field K] {n : ℕ} (M : Matroid (Fin n)) : Prop :=
  M.E = Set.univ ∧ ∃ (D : Type) (_ : Finite D) (v : Fin n → D → K),
    ∀ I, M.Indep I ↔ LinearIndepOn K v I

def Presented {n : ℕ} (A : Fin n → Fin n → Bool) (I : Set (Fin n)) : Prop :=
  ∃ f : I ↪ Fin n, ∀ x, A (f x) x.val = true

def Transversal {n : ℕ} (M : Matroid (Fin n)) : Prop :=
  M.E = Set.univ ∧ ∃ A : Fin n → Fin n → Bool, ∀ I, M.Indep I ↔ Presented A I

noncomputable def realCount (n : ℕ) : ℕ :=
  Nat.card {M : Matroid (Fin n) // Representable ℝ M}

noncomputable def bothCount (n : ℕ) : ℕ :=
  Nat.card {M : Matroid (Fin n) // Representable ℝ M ∧ Transversal M}

theorem main : Filter.Tendsto (fun n : ℕ => (bothCount n : ℝ) / (realCount n : ℝ))
    Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mo_446097
