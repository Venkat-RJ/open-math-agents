import Solver
import Flood

open Finset

namespace PolyLattice

abbrev Small {n} (S : Finset (Row n)) (R : ℕ) :=
  {p : Fin n → ℤ // p ∈ box R ∧ isSite S p}

instance smallFintype {n} (S : Finset (Row n)) (R : ℕ) : Fintype (Small S R) :=
  Fintype.subtype ((box R).filter (isSite S)) (by intro p; exact mem_filter)

def includeSmall {n} (S : Finset (Row n)) (R : ℕ) (p : Small S R) : {p // isSite S p} :=
  ⟨p.val,p.property.2⟩

def smallGraph {n} (S : Finset (Row n)) (R : ℕ) : SimpleGraph (Small S R) :=
  (graph S).comap (includeSmall S R)

instance {n} (S : Finset (Row n)) (R : ℕ) : DecidableRel (smallGraph S R).Adj :=
  fun p q => inferInstanceAs (Decidable ((graph S).Adj (includeSmall S R p) (includeSmall S R q)))

/-- A successful cutoff certifies that the finite graph includes every lattice point. -/
def trial {n} (S : Finset (Row n)) (R : ℕ) : Option Bool :=
  if fits S R then some (decide (smallGraph S R).Preconnected) else none

def cutoffIso {n} (S : Finset (Row n)) (R : ℕ) (h : fits S R = true) :
    smallGraph S R ≃g graph S where
  toFun := includeSmall S R
  invFun p := ⟨p.val,Fintype.mem_piFinset.mpr (fun i =>
    (intRange_spec _ _).mpr (fits_bounds S R h p.property i)),p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem trial_correct {n} (S : Finset (Row n)) (hb : rationallyBounded S) :
    (∃ R b, trial S R = some b) ∧ ∀ R b, trial S R = some b →
      (b = true ↔ ∀ p q, (graph S).Reachable p q) := by
  constructor
  · obtain ⟨R,hR⟩ := fits_exists S hb
    exact ⟨R,decide (smallGraph S R).Preconnected,by simp [trial,hR]⟩
  · intro R b h
    by_cases hR : fits S R = true
    · simp only [trial,hR,if_true,Option.some.injEq] at h
      rw [← h,decide_eq_true_eq]
      exact (cutoffIso S R hR).preconnected_iff
    · simp [trial,hR] at h

def fastTrial {n} (S : Finset (Row n)) (R : ℕ) : Option Bool :=
  if fits S R then some (Flood.allConnected (smallGraph S R)) else none

theorem fastTrial_eq {n} (S : Finset (Row n)) (R : ℕ) : fastTrial S R = trial S R := by
  unfold fastTrial trial
  by_cases h : fits S R = true
  · simp only [h,if_true,Option.some.injEq]
    apply Bool.eq_iff_iff.mpr
    rw [Flood.allConnected_iff,decide_eq_true_eq]
  · simp [h]

#print axioms trial_correct
#print axioms fastTrial_eq

end PolyLattice
