import Mathlib

/-!
# Balanced independent sets in even rectangular grids

Source: https://mathoverflow.net/questions/141686
Credit: @Venkat-RJ

Question 2 asks for the balanced independence number of an even rectangular grid
or an even toric grid. This theorem gives the exact answer for every ordinary
rectangular grid with open boundaries. Each vertex is a pair of integer grid
coordinates. Two vertices are adjacent exactly when they differ by one step
in one coordinate. Balance refers to the usual two checkerboard color classes.
The size counts all vertices of the selected set.

Boris Bukh's comment on the original question describes the asymptotic
construction using opposite checkerboard phases on two rectangular regions.
The sharp bound is 2mn minus twice the ceiling of min(m,n)/2.
-/

namespace OMA.S_mo_141686

abbrev Grid (m n : ℕ) := Fin (2*m) × Fin (2*n)

def adjacent {m n : ℕ} (x y : Grid m n) : Prop :=
  (x.1.val - y.1.val + (y.1.val - x.1.val)) + (x.2.val - y.2.val + (y.2.val - x.2.val)) = 1

def independent {m n : ℕ} (s : Finset (Grid m n)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, ¬ adjacent x y

def parity {m n : ℕ} (x : Grid m n) : Bool := decide (x.1.val % 2 = x.2.val % 2)

def countColor {m n : ℕ} (s : Finset (Grid m n)) (b : Bool) : ℕ :=
  (s.filter (fun x => parity x = b)).card

def balanced {m n : ℕ} (s : Finset (Grid m n)) := countColor s true = countColor s false

def attainable (m n : ℕ) : Set ℕ :=
  {k | ∃ s : Finset (Grid m n), independent s ∧ balanced s ∧ s.card = k}

theorem main : ∀ m n : ℕ, 0 < m → 0 < n →
    IsGreatest (attainable m n) (2*(min m n*(max m n-1)+min m n/2)) := by
  sorry

end OMA.S_mo_141686
