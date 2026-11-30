import Mathlib

/-! The final fixed-constant inequality proposed in https://mathoverflow.net/questions/273408.
The source also asks for a general explicit formula. Credit: @Venkat-RJ. -/

namespace OMA.S_mo_273408

/-! Bipartite maps, using a left-to-right edge as a dart every other
step around a face. Thus face size in this representation is half the
ordinary boundary length, including for bridges. -/

namespace MatchingGenus

abbrev Edges {t : ℕ} (a : Fin t → Fin t → Bool) := {v : Fin t × Fin t // a v.1 v.2}

structure Ribbon {t : ℕ} (a : Fin t → Fin t → Bool) (g : ℕ) where
  left : Equiv.Perm (Edges a)
  right : Equiv.Perm (Edges a)
  left_cycle : ∀ x y, left.SameCycle x y ↔ x.1.1 = y.1.1
  right_cycle : ∀ x y, right.SameCycle x y ↔ x.1.2 = y.1.2
  faces : ℕ
  components : ℕ
  face : Edges a → Fin faces
  face_surj : Function.Surjective face
  face_cycle : ∀ x y, face x = face y ↔ (left * right).SameCycle x y
  component : Edges a → Fin components
  component_surj : Function.Surjective component
  component_rel : ∀ x y, component x = component y ↔
    Relation.EqvGen (fun u v : Edges a => left u = v ∨ right u = v) x y
  euler : 2*t + faces + 2*g = Fintype.card (Edges a) + 2*components

end MatchingGenus
namespace MatchingGenus

abbrev Neighbors {t : ℕ} (a : Fin t → Fin t → Bool) (i : Fin t) := {j // a i j}

abbrev Matchings {t : ℕ} (a : Fin t → Fin t → Bool) :=
  {σ : Equiv.Perm (Fin t) // ∀ i, a i (σ i)}

end MatchingGenus
namespace MatchingGenus

/-- The least orientable genus among cellular rotation systems.
Graphs with a perfect matching have no isolated vertices. -/
def ExactGenus {t : ℕ} (a : Fin t → Fin t → Bool) (g : ℕ) : Prop :=
  Nonempty (Ribbon a g) ∧ ∀ h < g, ¬ Nonempty (Ribbon a h)

def Represents (n g t : ℕ) : Prop :=
  0 < t ∧ ∃ a : Fin t → Fin t → Bool,
    ExactGenus a g ∧ Fintype.card (Matchings a) = 2^n

def Minimum (n g t : ℕ) : Prop :=
  Represents n g t ∧ ∀ s, Represents n g s → t ≤ s

/-- The proposed fixed-constant two-sided estimate, for nonzero
exponents and genera where the logarithmic denominator is positive. -/
def ProposedEstimate : Prop :=
  ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ g : ℕ, 2 ≤ g → ∀ n : ℕ, 0 < n →
    ∃ t : ℕ, Minimum n g t ∧ (n : ℝ)/(c*Real.log g) < t ∧ (t : ℝ) < n/(d*Real.log g)

end MatchingGenus

theorem main : MatchingGenus.ProposedEstimate := by
  sorry

end OMA.S_mo_273408
