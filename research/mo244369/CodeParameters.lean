import Mathlib

open Filter Finset
open scoped Topology

namespace LargeCode

abbrev Word (F : Type) (n : ℕ) := Fin n → F
abbrev Code (F : Type) [Field F] (n : ℕ) := Submodule F (Word F n)

noncomputable def support {F : Type} [Field F] {ι : Type} [Fintype ι] (w : ι → F) : Finset ι := by
  classical
  exact univ.filter fun i => w i ≠ 0

noncomputable def weight {F : Type} [Field F] {ι : Type} [Fintype ι] (w : ι → F) : ℕ := (support w).card

def minimum {F : Type} [Field F] {n : ℕ} (C : Code F n) (d : ℕ) : Prop :=
  (∃ w ∈ C, w ≠ 0 ∧ weight w = d) ∧ ∀ w ∈ C, w ≠ 0 → d ≤ weight w

noncomputable def multiplicity {F : Type} [Field F] {n : ℕ} (C : Code F n) (d : ℕ) : ℕ :=
  {w : Word F n | w ∈ C ∧ weight w = d}.ncard

noncomputable def symmetries {F : Type} [Field F] {n : ℕ} (C : Code F n) : ℕ :=
  {σ : Equiv.Perm (Fin n) | ∀ w : Word F n, w ∈ C ↔ w ∘ σ ∈ C}.ncard

/-- Bounds hold from some length onward, with constants independent of the length. -/
def admissible {F : Type} [Field F] (length : ℕ → ℕ) (C : ∀ t, Code F (length t))
    (d : ℕ → ℕ) (α β : ℝ) : Prop :=
  Tendsto length atTop atTop ∧ ∃ R U V L : ℝ, 0 < R ∧ R ≤ 1 ∧ 0 < U ∧ 0 < V ∧ 0 < L ∧
    ∀ᶠ t : ℕ in atTop,
      let n := length t
      (Module.finrank F (C t) : ℝ) = R * n ∧ minimum (C t) (d t) ∧
      (d t : ℝ) ≤ U * (n : ℝ)^α ∧
      (multiplicity (C t) (d t) : ℝ) ≤ V * (2 : ℝ)^((n : ℝ)^β) ∧
      L * ((n - ⌈(n : ℝ)^β⌉₊).factorial : ℝ) ≤ (symmetries (C t) : ℝ)

end LargeCode
